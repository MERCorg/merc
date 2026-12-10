use std::ffi::c_void;
use std::panic::AssertUnwindSafe;
use std::panic::catch_unwind;
use std::panic::resume_unwind;
use std::sync::Mutex;
use std::sync::MutexGuard;
use std::sync::TryLockError;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::Ordering;

use sylvan_sys as ffi;

use crate::Ldd;

/// Threads outside Lace take turns to submit work: the parallelism of an operation is in the workers, not in the
/// callers.
///
/// This lock is required for safety, regardless of how many external threads Lace supports: all Lace work, and so
/// every garbage collection of Sylvan, runs on behalf of the thread that holds it, which is how threads outside
/// Lace change the reference table without racing a garbage collection, see [`with_references`].
static SUBMIT: Mutex<()> = Mutex::new(());

/// Whether Lace and Sylvan are running. Only changes while [`SUBMIT`] is held, and [`run_value`] checks it before it
/// submits a task.
pub(crate) static RUNNING: AtomicBool = AtomicBool::new(false);

/// Takes [`SUBMIT`]: a panic in another thread cannot leave the (empty) guarded state inconsistent.
pub(crate) fn lock_submit() -> MutexGuard<'static, ()> {
    SUBMIT.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// Takes [`SUBMIT`] if it is free, see [`lock_submit`].
pub(crate) fn try_lock_submit() -> Option<MutexGuard<'static, ()>> {
    match SUBMIT.try_lock() {
        Ok(guard) => Some(guard),
        Err(TryLockError::Poisoned(poisoned)) => Some(poisoned.into_inner()),
        Err(TryLockError::WouldBlock) => None,
    }
}

/// Runs `f`, which changes Sylvan's reference table, such that no garbage collection runs at the same time.
///
/// Garbage collection marks the nodes in the reference table without synchronising with threads that change it:
/// it can read an entry that is being removed, and then marks the tombstone as a node. On a worker there is no
/// collection in progress, since all workers take part in one. From any other thread this takes [`SUBMIT`], without
/// which no Lace work runs.
pub(crate) fn with_references<R, F: FnOnce() -> R>(f: F) -> R {
    // SAFETY: Only reads a thread local of Lace.
    if unsafe { ffi::lace_is_worker() } != 0 {
        return f();
    }
    let _submit = lock_submit();
    f()
}

/// Runs `f` on a Lace worker, and returns its result as a protected [`Ldd`].
pub(crate) fn run<F: FnOnce() -> ffi::MDD + Send>(f: F) -> Ldd {
    run_value(|| Ldd::new(f()))
}

/// Runs `f` on a Lace worker, and returns its result. Panics in `f` are propagated.
///
/// On a worker (inside [`Sylvan::enter`](crate::Sylvan::enter), or inside a callback of Sylvan) this is a plain
/// call: no lock and no task submission. From any other thread it submits one task, which costs a lock and waking
/// up a worker, so algorithms should [`Sylvan::enter`](crate::Sylvan::enter) once instead of paying that for every
/// operation.
pub(crate) fn run_value<R: Send, F: FnOnce() -> R + Send>(f: F) -> R {
    // SAFETY: Only reads a thread local of Lace.
    if unsafe { ffi::lace_is_worker() } != 0 {
        return f();
    }

    let mut task = Task::new(f);
    let _submit = lock_submit();
    // Without a handle an operation is still possible on the constant sets, which own no reference.
    assert!(
        RUNNING.load(Ordering::Acquire),
        "Sylvan has been stopped, because no Sylvan handle exists"
    );
    // SAFETY: `lace_run_callback` blocks until the callback has finished, so `task` outlives it.
    unsafe {
        ffi::lace_run_callback(Some(Task::<F, R>::trampoline), task.as_context());
    }
    match task.result.expect("the callback has run") {
        Ok(result) => result,
        Err(payload) => resume_unwind(payload),
    }
}

/// A closure that a Lace worker runs, and its result once it ran.
///
/// The closure is `None` only after [`Task::trampoline`] has taken it out: the `Option` is how it moves out through
/// the pointer that the C callback gets.
struct Task<F, R> {
    f: Option<F>,
    result: Option<std::thread::Result<R>>,
}

impl<F: FnOnce() -> R, R> Task<F, R> {
    fn new(f: F) -> Self {
        Task {
            f: Some(f),
            result: None,
        }
    }

    /// The `context` for [`Task::trampoline`].
    fn as_context(&mut self) -> *mut c_void {
        self as *mut Self as *mut c_void
    }

    /// Runs the closure of the `Task` at `context`.
    ///
    /// # Safety
    ///
    /// `context` comes from [`Task::as_context`], and the task stays alive and is not accessed otherwise until
    /// this call has returned.
    unsafe extern "C" fn trampoline(context: *mut c_void) {
        // SAFETY: The caller guarantees exclusive access to a live task, see above.
        let task = unsafe { &mut *(context as *mut Self) };
        let f = task.f.take().expect("a task runs once");
        // A panic must not unwind into C.
        task.result = Some(catch_unwind(AssertUnwindSafe(f)));
    }
}

/// Runs `a` and `b`, potentially in parallel, and returns both results, see [`Sylvan::join`](crate::Sylvan::join).
pub(crate) fn join<RA, RB, A, B>(a: A, b: B) -> (RA, RB)
where
    RA: Send,
    RB: Send,
    A: FnOnce() -> RA + Send,
    B: FnOnce() -> RB + Send,
{
    let mut a = Task::new(a);
    let mut b = Task::new(b);
    // A raw pointer is not `Send`, its address is.
    let context_a = a.as_context() as usize;
    let context_b = b.as_context() as usize;
    // SAFETY: `sylvan_sys_join` must run on a worker, which `run_value` ensures. Each callback gets its own task, so
    // no task is accessed by two threads at once. `sylvan_sys_join` returns only after both callbacks returned, and
    // Lace's SYNC orders the writes of the spawned callback before that, so both tasks outlive every use of their
    // context, and are only read here afterwards.
    run_value(|| unsafe {
        ffi::sylvan_sys_join(
            Some(Task::<A, RA>::trampoline),
            context_a as *mut c_void,
            Some(Task::<B, RB>::trampoline),
            context_b as *mut c_void,
        )
    });

    let a = a.result.expect("Lace has run `a`");
    let b = b.result.expect("Lace has run `b`");
    match (a, b) {
        (Ok(a), Ok(b)) => (a, b),
        (Err(payload), _) | (_, Err(payload)) => resume_unwind(payload),
    }
}

/// Runs `f` once on every Lace worker, see [`Sylvan::on_each_worker`](crate::Sylvan::on_each_worker).
pub(crate) fn on_each_worker(f: &(dyn Fn() + Sync)) {
    struct Context<'a> {
        f: &'a (dyn Fn() + Sync),
        panic: Mutex<Option<Box<dyn std::any::Any + Send>>>,
    }

    unsafe extern "C" fn callback(context: *mut c_void) {
        // SAFETY: `context` points to the `Context` that `on_each_worker` keeps alive until all workers ran it.
        let context = unsafe { &*(context as *const Context) };
        if let Err(payload) = catch_unwind(AssertUnwindSafe(|| (context.f)())) {
            context
                .panic
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .get_or_insert(payload);
        }
    }

    let context = Context {
        f,
        panic: Mutex::new(None),
    };
    let pointer = &context as *const Context as usize;
    // SAFETY: Lace's TOGETHER returns once every worker has run the callback, so `context` outlives it.
    run_value(|| unsafe { ffi::sylvan_sys_on_each_worker(Some(callback), pointer as *mut c_void) });
    if let Some(payload) = context.panic.into_inner().unwrap_or_else(|e| e.into_inner()) {
        resume_unwind(payload);
    }
}
