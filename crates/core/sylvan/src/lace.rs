use std::ffi::c_void;
use std::panic::AssertUnwindSafe;
use std::panic::catch_unwind;
use std::panic::resume_unwind;
use std::sync::Mutex;

use sylvan_sys as ffi;

use crate::Ldd;

/// Lace only supports one external thread that submits work at a time (several crash it), so
/// threads take turns. The parallelism of an operation is in the workers, not in the callers.
static SUBMIT: Mutex<()> = Mutex::new(());

/// Runs `f` on a Lace worker, and returns its result as a protected [`Ldd`].
pub(crate) fn run<F: FnOnce() -> ffi::MDD>(f: F) -> Ldd {
    run_value(|| Ldd::new(f()))
}

/// Runs `f` on a Lace worker, and returns its result. Panics in `f` are propagated.
pub(crate) fn run_value<R, F: FnOnce() -> R>(f: F) -> R {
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
    // A panic in another thread cannot leave the (empty) guarded state inconsistent.
    let _submit = SUBMIT.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    // SAFETY: `lace_run_callback` blocks until the callback has finished, so `task` outlives it.
    unsafe {
        ffi::lace_run_callback(Some(trampoline::<F, R>), &mut task as *mut Task<F, R> as *mut c_void);
    }

    match task.result.expect("the callback has run") {
        Ok(result) => result,
        Err(payload) => resume_unwind(payload),
    }
}
