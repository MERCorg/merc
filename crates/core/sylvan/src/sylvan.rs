use std::sync::OnceLock;

use sylvan_sys as ffi;

use crate::Ldd;
use crate::Value;
use crate::lace::run;
use crate::lace::run_value;
use crate::ldd::LDD_FALSE;
use crate::ldd::LDD_TRUE;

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

static INITIALISED: OnceLock<SylvanConfig> = OnceLock::new();

/// A token that proves that Sylvan has been started, which is required to create an [`Ldd`] or a [`Bdd`](crate::Bdd).
#[derive(Clone, Copy, Debug)]
pub struct Sylvan {
    _private: (),
}

impl Sylvan {
    /// Starts Lace and Sylvan, if that has not happened yet in this process.
    ///
    /// Sylvan cannot be restarted, so when it is already running `config` is ignored. Use
    /// [`Sylvan::config`] to inspect the configuration that is in effect.
    pub fn initialise(config: &SylvanConfig) -> Sylvan {
        INITIALISED.get_or_init(|| {
            // SAFETY: Called once, guarded by the `OnceLock`, and in the order that Sylvan requires.
            unsafe {
                ffi::lace_start(config.workers, 0);
                ffi::sylvan_set_limits(config.memory_cap, config.table_ratio, config.initial_ratio);
                ffi::sylvan_init_package();
                ffi::sylvan_init_ldd();
                ffi::sylvan_init_mtbdd();
            }
            config.clone()
        });

        Sylvan { _private: () }
    }

    /// Returns the configuration that was used to start Sylvan.
    pub fn config(&self) -> &'static SylvanConfig {
        INITIALISED.get().expect("a Sylvan token implies initialisation")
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
    /// propagated to the caller. While `f` runs, operations from other threads outside Lace wait for it.
    pub fn enter<R: Send, F: FnOnce() -> R + Send>(&self, f: F) -> R {
        run_value(f)
    }

    /// Runs `a` and `b`, potentially in parallel on two Lace workers, and returns both results: the `join` of a
    /// fork-join pool. `b` is spawned as a task that an idle worker can steal, and `a` runs on the calling worker,
    /// which runs `b` itself when nobody stole it. While it waits for a stolen `b` it can run other tasks.
    ///
    /// From outside Lace this first enters it, see [`Sylvan::enter`]. A panic in either half is propagated after
    /// both have finished.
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
        Ldd::new(LDD_FALSE)
    }

    /// The set `{ ⟨⟩ }` that contains only the empty vector.
    pub fn empty_vector(&self) -> Ldd {
        Ldd::new(LDD_TRUE)
    }

    /// Returns the set with the node `(value, down, right)` as its root: the vectors `value · d` for
    /// every `d` in `down`, and the vectors of `right`. When `down` is empty this is `right`.
    ///
    /// # Panics
    ///
    /// Panics when `right` is the empty vector, or when the value of its root is not larger than `value`.
    pub fn make_node(&self, value: Value, down: &Ldd, right: &Ldd) -> Ldd {
        assert!(
            right.id != LDD_TRUE,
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
                    meta.extend([META_READ, META_WRITE]);
                }
                (true, false) => {
                    read_levels.push(level);
                    level += 1;
                    meta.push(META_ONLY_READ);
                }
                (false, true) => {
                    write_levels.push(level);
                    level += 1;
                    meta.push(META_ONLY_WRITE);
                }
                (false, false) => meta.push(META_SKIP),
            }
        }

        if label {
            meta.push(META_LABEL);
        }
        meta.push(META_END);
        (self.singleton(&meta), read_levels, write_levels)
    }
}

const META_SKIP: Value = 0;
const META_READ: Value = 1;
const META_WRITE: Value = 2;
const META_ONLY_READ: Value = 3;
const META_ONLY_WRITE: Value = 4;
/// The action label that ends the vectors of a relation.
const META_LABEL: Value = 5;
/// Ends a relation meta: the remaining positions are not in the relation. `lddmc_relprev` requires it.
const META_END: Value = u32::MAX;
