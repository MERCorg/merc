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

    struct Task<F, R> {
        f: Option<F>,
        result: Option<std::thread::Result<R>>,
    }

    unsafe extern "C" fn trampoline<F: FnOnce() -> R, R>(context: *mut c_void) {
        // SAFETY: `context` points to the `Task` that `run_value` keeps alive until we return.
        let task = unsafe { &mut *(context as *mut Task<F, R>) };
        let f = task.f.take().expect("the task runs once");
        // A panic must not unwind into C.
        task.result = Some(catch_unwind(AssertUnwindSafe(f)));
    }

    let mut task = Task {
        f: Some(f),
        result: None,
    };
    let _submit = lock_submit();
    // Without a handle an operation is still possible on the constant sets, which own no reference.
    assert!(
        RUNNING.load(Ordering::Acquire),
        "Sylvan has been stopped, because no Sylvan handle exists"
    );
    // SAFETY: `lace_run_callback` blocks until the callback has finished, so `task` outlives it.
    unsafe {
        ffi::lace_run_callback(Some(trampoline::<F, R>), &mut task as *mut Task<F, R> as *mut c_void);
    }

    match task.result.expect("the callback has run") {
        Ok(result) => result,
        Err(payload) => resume_unwind(payload),
    }
}

/// One half of a [`join`]: the closure, and its result once it ran. Each half is only touched by the
/// worker that runs it, and Lace's `SYNC` orders that before the caller reads the result.
struct Half<F, R> {
    f: Option<F>,
    result: Option<std::thread::Result<R>>,
}

impl<F: FnOnce() -> R, R> Half<F, R> {
    fn run(&mut self) {
        let f = self.f.take().expect("a half runs once");
        // A panic must not unwind into C.
        self.result = Some(catch_unwind(AssertUnwindSafe(f)));
    }

    fn into_result(self) -> std::thread::Result<R> {
        self.result.expect("Lace has run both halves")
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
    struct Halves<A, B, RA, RB> {
        a: Mutex<Half<A, RA>>,
        b: Mutex<Half<B, RB>>,
    }

    unsafe extern "C" fn callback<A: FnOnce() -> RA, B: FnOnce() -> RB, RA, RB>(context: *mut c_void, index: usize) {
        // SAFETY: `context` points to the `Halves` that `join` keeps alive until `sylvan_sys_join` returns.
        let halves = unsafe { &*(context as *const Halves<A, B, RA, RB>) };
        // Uncontended: every half is run by exactly one worker.
        match index {
            0 => halves.a.lock().unwrap_or_else(|e| e.into_inner()).run(),
            _ => halves.b.lock().unwrap_or_else(|e| e.into_inner()).run(),
        }
    }

    let halves = Halves {
        a: Mutex::new(Half {
            f: Some(a),
            result: None,
        }),
        b: Mutex::new(Half {
            f: Some(b),
            result: None,
        }),
    };
    // A raw pointer is not `Send`, its address is.
    let context = &halves as *const Halves<A, B, RA, RB> as usize;
    // SAFETY: `sylvan_sys_join` must run on a worker, which `run_value` ensures, and it returns only after both
    // halves ran, so `halves` outlives every use of `context`.
    run_value(|| unsafe { ffi::sylvan_sys_join(Some(callback::<A, B, RA, RB>), context as *mut c_void) });

    let a = halves.a.into_inner().unwrap_or_else(|e| e.into_inner()).into_result();
    let b = halves.b.into_inner().unwrap_or_else(|e| e.into_inner()).into_result();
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
