use std::sync::Arc;
use std::sync::Mutex;
use std::sync::Weak;
use std::sync::atomic::Ordering;

use sylvan_sys as ffi;

use crate::Ldd;
use crate::Value;
use crate::lace::RUNNING;
use crate::lace::lock_submit;
use crate::lace::run;
use crate::lace::run_value;
use crate::lace::try_lock_submit;

/// The meta value that ends a projection and quantifies the remaining positions.
const PROJECT_END: Value = u32::MAX - 1;

/// Settings for [`Sylvan::initialise`].
#[derive(Clone, Debug)]
pub struct SylvanConfig {
    /// The number of Lace workers, or zero to use one per available core.
    pub workers: u32,
    /// The maximum amount of memory in bytes that the node table and operation cache may use.
    pub memory_cap: usize,
    /// The ratio between the sizes of the node table and the operation cache, see `sylvan_set_limits`.
    pub table_ratio: i32,
    /// The initial size of the tables relative to the maximum, as a power of two, see `sylvan_set_limits`.
    pub initial_ratio: i32,
}

impl Default for SylvanConfig {
    fn default() -> Self {
        Self {
            workers: 0,
            memory_cap: 1 << 30,
            table_ratio: 0,
            initial_ratio: 3,
        }
    }
}

/// The state of the Sylvan instance. Sylvan is only started and stopped while this lock is held.
static STATE: Mutex<State> = Mutex::new(State {
    shared_instance: Weak::new(),
    config: None,
});

struct State {
    /// The instance that the [`Sylvan`] handles share, when there are any.
    shared_instance: Weak<Instance>,
    /// The configuration that Sylvan was started with, while it runs.
    config: Option<SylvanConfig>,
}

/// Shared by all [`Sylvan`] handles; dropping the last one tries to stop Sylvan.
#[derive(Debug)]
struct Instance {
    config: SylvanConfig,
}

impl Drop for Instance {
    fn drop(&mut self) {
        stop_if_unused();
    }
}

/// Stops Sylvan and Lace, joining the Lace workers, unless a handle, an [`Ldd`] or a [`Bdd`](crate::Bdd) is still
/// alive.
fn stop_if_unused() {
    let mut state = STATE.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    if state.shared_instance.strong_count() > 0 || !RUNNING.load(Ordering::Acquire) {
        // A new handle was created in the meantime, or Sylvan was already stopped.
        return;
    }

    // SAFETY: Only reads a thread local of Lace.
    if unsafe { ffi::lace_is_worker() } != 0 {
        // A worker cannot join itself. Sylvan keeps running, and the next handle reuses it.
        log::warn!("the last Sylvan handle was dropped on a Lace worker, so Sylvan keeps running");
        return;
    }

    // Every operation from outside the workers holds this lock, and operations on the workers only run inside
    // those, so no operation is in progress or can start while it is held.
    //
    // It is only tried, since waiting for it while holding `STATE` deadlocks: the operation that holds it can run a
    // callback on a worker, of saturation for example, that calls `Sylvan::initialise`. A running operation means that
    // Sylvan is still in use anyway.
    let Some(_submit) = try_lock_submit() else {
        log::warn!("an operation runs while the last Sylvan handle is dropped, so Sylvan keeps running");
        return;
    };

    // SAFETY: Reading the reference tables is allowed while no operation runs, see above.
    //
    // The protected pointers are counted as well.
    let references = unsafe {
        ffi::lddmc_count_refs() + ffi::mtbdd_count_refs() + ffi::lddmc_count_protected() + ffi::mtbdd_count_protected()
    };
    if references > 0 {
        // Without operations, an existing set is the only way to obtain another one.
        log::warn!("{references} Sylvan set(s) outlive the last Sylvan handle, so Sylvan keeps running");
        return;
    }

    // SAFETY: Sylvan is running, nothing refers to its nodes and no operation can start, see above.
    unsafe {
        ffi::sylvan_quit();
        ffi::lace_stop();
    }
    RUNNING.store(false, Ordering::Release);
    crate::bdd::reset_bdd_vars();
    state.config = None;
}

/// A handle to the running Sylvan instance, which is required to create an [`Ldd`] or a [`Bdd`](crate::Bdd).
///
/// Sylvan keeps its state in global variables, so all handles in a process share one instance. It is started by
/// the first handle and stopped, joining the Lace worker threads, when the last handle is dropped and no set is
/// alive anymore. Stopping matters for libraries that keep thread-local state on the workers and clean it up when
/// the process exits, such as the term pool of mCRL2 when the workers run its rewriter.
#[derive(Clone, Debug)]
pub struct Sylvan {
    instance: Arc<Instance>,
}

impl Sylvan {
    /// Returns a handle to Sylvan, and starts Lace and Sylvan with `config` if they are not running.
    ///
    /// When Sylvan is already running `config` is ignored. Use [`Sylvan::config`] to inspect the configuration
    /// that is in effect.
    pub fn initialise(config: &SylvanConfig) -> Sylvan {
        let mut state = STATE.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        if let Some(instance) = state.shared_instance.upgrade() {
            return Sylvan { instance };
        }

        if !RUNNING.load(Ordering::Acquire) {
            let _submit = lock_submit();
            // SAFETY: Sylvan is not running, and `STATE` ensures that only this thread starts it, in the order that
            // Sylvan requires.
            unsafe {
                ffi::lace_start(config.workers, 0);
                ffi::sylvan_set_limits(config.memory_cap, config.table_ratio, config.initial_ratio);
                ffi::sylvan_init_package();
                ffi::sylvan_init_ldd();
                ffi::sylvan_init_mtbdd();
            }
            RUNNING.store(true, Ordering::Release);
            state.config = Some(config.clone());
        }

        // Sylvan may still run because an earlier stop was skipped; then its configuration applies.
        let instance = Arc::new(Instance {
            config: state.config.clone().expect("Sylvan is running"),
        });
        state.shared_instance = Arc::downgrade(&instance);
        Sylvan { instance }
    }

    /// Returns the configuration that was used to start Sylvan.
    pub fn config(&self) -> &SylvanConfig {
        &self.instance.config
    }

    /// Returns the number of Lace workers.
    pub fn workers(&self) -> usize {
        // SAFETY: Only reads the number of workers that Lace has started.
        unsafe { ffi::lace_workers() as usize }
    }

    /// Runs `f` on a Lace worker. Every operation inside `f` is then a direct call, whereas an operation from
    /// another thread is submitted as a task of its own, behind a lock that all outside threads share. Algorithms
    /// that apply many operations should therefore run inside one call of `enter`.
    ///
    /// `f` runs on another thread, which can be a different worker for every call, and a panic in it is
    /// propagated to the caller. While `f` runs, operations from other threads outside Lace wait for it, so `f`
    /// must not wait for such a thread either, for example one that it spawned, if that thread uses Sylvan.
    ///
    /// While a worker waits inside a Sylvan operation it runs other Lace tasks, such as the other half of a
    /// [`Sylvan::join`] or a callback of saturation, on the same thread. So `f` must not hold a lock or a
    /// [`RefCell`](std::cell::RefCell) borrow across a Sylvan operation that such a task also takes: a lock would
    /// deadlock and a borrow would panic.
    pub fn enter<R: Send, F: FnOnce() -> R + Send>(&self, f: F) -> R {
        run_value(f)
    }

    /// Runs `a` and `b`, potentially in parallel on two Lace workers, and returns both results: the `join` of a
    /// fork-join pool. `b` is spawned as a task that an idle worker can steal, and `a` runs on the calling worker,
    /// which runs `b` itself when nobody stole it. While it waits for a stolen `b` it can run other tasks.
    ///
    /// From outside Lace this first enters it, see [`Sylvan::enter`], whose restrictions apply to both halves. A
    /// panic in either half is propagated after both have finished.
    pub fn join<RA, RB, A, B>(&self, a: A, b: B) -> (RA, RB)
    where
        RA: Send,
        RB: Send,
        A: FnOnce() -> RA + Send,
        B: FnOnce() -> RB + Send,
    {
        crate::lace::join(a, b)
    }

    /// Runs `f` once on every Lace worker, all at the same time, for example to drop values that belong to a worker
    /// thread. A panic in `f` is propagated after every worker has run it.
    pub fn on_each_worker(&self, f: &(dyn Fn() + Sync)) {
        crate::lace::on_each_worker(f)
    }

    /// The empty set `∅`, which contains no vectors.
    pub fn empty_set(&self) -> Ldd {
        Ldd::new(ffi::lddmc_false)
    }

    /// The set `{ ⟨⟩ }` that contains only the empty vector.
    pub fn empty_vector(&self) -> Ldd {
        Ldd::new(ffi::lddmc_true)
    }

    /// Returns the set with the node `(value, down, right)` as its root: the vectors `value · d` for
    /// every `d` in `down`, and the vectors of `right`. When `down` is empty this is `right`.
    ///
    /// # Panics
    ///
    /// Panics when `right` is the empty vector, or when the value of its root is not larger than `value`.
    pub fn make_node(&self, value: Value, down: &Ldd, right: &Ldd) -> Ldd {
        assert!(
            right.id != ffi::lddmc_true,
            "the right sibling of a node cannot be the empty vector"
        );
        if let Some((right_value, _, _)) = right.node() {
            assert!(
                value < right_value,
                "the right sibling must start with a larger value than {value}, but starts with {right_value}"
            );
        }
        let (down, right) = (down.id, right.id);
        // SAFETY: Both children are protected by `down` and `right`, and the checks above are the
        // preconditions of `lddmc_makenode`.
        run(move || unsafe { ffi::lddmc_makenode(value, down, right) })
    }

    /// Returns the set `{ vector }`.
    pub fn singleton(&self, vector: &[Value]) -> Ldd {
        let mut values = vector.to_vec();
        // SAFETY: `values` is a valid buffer of `values.len()` elements for the duration of the call.
        run(|| unsafe { ffi::lddmc_cube(values.as_mut_ptr(), values.len()) })
    }

    /// Returns a copy node, which only occurs in relations: at a read position it matches every value, and at a
    /// write position it writes the value that was read. `down` is the rest of the relation for those vectors, and
    /// `right` the other values at this position, which must not start with a copy node itself.
    ///
    /// A relation with copy nodes is not a set of vectors: only the relational products interpret it, see
    /// [`Ldd::relational_successors`] and [`Ldd::relational_predecessors`].
    pub fn make_copy_node(&self, down: &Ldd, right: &Ldd) -> Ldd {
        assert!(
            !right.is_copy(),
            "the right sibling of a copy node cannot be a copy node"
        );
        let (down, right) = (down.id, right.id);
        // SAFETY: Both children are protected by `down` and `right`, and the check above is the precondition of
        // `lddmc_make_copynode`.
        run(|| unsafe { ffi::lddmc_make_copynode(down, right) })
    }

    /// Returns the meta LDD for [`Ldd::project`] that keeps exactly the positions in `keep`.
    pub fn projection_meta(&self, keep: &[usize]) -> Ldd {
        let length = keep.iter().max().map_or(0, |max| max + 1);
        let mut meta: Vec<Value> = (0..length).map(|i| Value::from(keep.contains(&i))).collect();
        meta.push(PROJECT_END);
        self.singleton(&meta)
    }

    /// Returns the meta LDD for [`Ldd::relational_successors`] and [`Ldd::relational_predecessors`].
    ///
    /// Positions in both `read` and `write` occupy two levels of the relation, `[read, write]`,
    /// positions in only one of them a single level, and other positions none.
    ///
    /// Returns the meta and the levels in the relation of the read and written positions.
    pub fn relation_meta(&self, read: &[usize], write: &[usize]) -> (Ldd, Vec<usize>, Vec<usize>) {
        self.relation_meta_with(read, write, false)
    }

    /// Like [`Sylvan::relation_meta`], for relations whose vectors end with one more value, an action label,
    /// which is not part of the states. Without this the relation has a level beyond its meta, which
    /// Sylvan's relational product treats as no match.
    pub fn labeled_relation_meta(&self, read: &[usize], write: &[usize]) -> (Ldd, Vec<usize>, Vec<usize>) {
        self.relation_meta_with(read, write, true)
    }

    fn relation_meta_with(&self, read: &[usize], write: &[usize], label: bool) -> (Ldd, Vec<usize>, Vec<usize>) {
        let length = read.iter().chain(write).max().map_or(0, |max| max + 1);

        let mut meta = Vec::new();
        let mut read_levels = Vec::new();
        let mut write_levels = Vec::new();
        // The number of levels of a vector of the relation so far; skipped positions are not in it.
        let mut level = 0;
        for i in 0..length {
            match (read.contains(&i), write.contains(&i)) {
                (true, true) => {
                    read_levels.push(level);
                    write_levels.push(level + 1);
                    level += 2;
                    meta.extend([ffi::LDDMC_META_READ, ffi::LDDMC_META_WRITE]);
                }
                (true, false) => {
                    read_levels.push(level);
                    level += 1;
                    meta.push(ffi::LDDMC_META_ONLY_READ);
                }
                (false, true) => {
                    write_levels.push(level);
                    level += 1;
                    meta.push(ffi::LDDMC_META_ONLY_WRITE);
                }
                (false, false) => meta.push(ffi::LDDMC_META_SKIP),
            }
        }

        if label {
            meta.push(ffi::LDDMC_META_ACTION_LABEL);
        }
        meta.push(ffi::LDDMC_META_END);
        (self.singleton(&meta), read_levels, write_levels)
    }
}
