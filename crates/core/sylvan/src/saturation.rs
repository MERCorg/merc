use std::any::Any;
use std::ffi::c_void;
use std::mem::ManuallyDrop;
use std::panic::AssertUnwindSafe;
use std::panic::catch_unwind;
use std::panic::resume_unwind;
use std::sync::Mutex;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::Ordering;

use sylvan_sys as ffi;

use crate::Ldd;
use crate::lace::run;

/// A saturation event: a group of transitions that saturation fires on the sets at its `top` position, see
/// [`Ldd::saturate`].
pub struct SaturationEvent<'a> {
    /// The relation meta of the group from position 0, see [`Sylvan::relation_meta`](crate::Sylvan::relation_meta).
    pub meta: &'a Ldd,

    /// The first position that the group reads or writes.
    pub top: usize,
}

/// A predecessor saturation event with a fixed transition relation, see [`Ldd::saturate_predecessors`].
pub struct PredecessorEvent<'a> {
    /// The relation meta of the group from position 0, see [`Sylvan::relation_meta`](crate::Sylvan::relation_meta).
    pub meta: &'a Ldd,

    /// The transition relation of the group.
    pub relation: &'a Ldd,

    /// The first position that the group reads or writes.
    pub top: usize,
}

/// The state that the C callbacks of [`Ldd::saturate`] share.
struct Context<'a, E, R: ?Sized, P: ?Sized> {
    relation: &'a R,
    progress: Option<&'a P>,

    /// Set by the first error or panic, after which the callbacks do nothing.
    failed: AtomicBool,
    error: Mutex<Option<E>>,
    panic: Mutex<Option<Box<dyn Any + Send>>>,
}

impl<E, R: ?Sized, P: ?Sized> Context<'_, E, R, P> {
    fn fail(&self, error: Option<E>, panic: Option<Box<dyn Any + Send>>) {
        if let Some(error) = error {
            self.error
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .get_or_insert(error);
        }
        if let Some(payload) = panic {
            self.panic
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .get_or_insert(payload);
        }
        self.failed.store(true, Ordering::Relaxed);
    }
}

unsafe extern "C" fn relation_callback<E, R, P>(context: *mut c_void, index: usize, set: ffi::MDD) -> ffi::MDD
where
    R: Fn(usize, &Ldd) -> Result<Ldd, E> + ?Sized,
    P: ?Sized,
{
    // SAFETY: `context` points to the `Context` that `saturate` keeps alive during the call.
    let context = unsafe { &*(context as *const Context<E, R, P>) };
    if context.failed.load(Ordering::Relaxed) {
        return ffi::lddmc_false;
    }
    // Saturation protects `set`, so borrowing it needs no reference of its own.
    let set = ManuallyDrop::new(Ldd { id: set });
    match catch_unwind(AssertUnwindSafe(|| (context.relation)(index, &set))) {
        // Hand the reference of the relation over to saturation, which pushes the relation on the stack of the worker
        // and then releases this reference with `lddmc_deref`, see `sylvan_sys_saturate_task` in the wrapper.
        Ok(Ok(relation)) => ManuallyDrop::new(relation).id,
        Ok(Err(error)) => {
            context.fail(Some(error), None);
            ffi::lddmc_false
        }
        Err(payload) => {
            context.fail(None, Some(payload));
            ffi::lddmc_false
        }
    }
}

unsafe extern "C" fn progress_callback<E, R, P>(context: *mut c_void, set: ffi::MDD)
where
    R: ?Sized,
    P: Fn(&Ldd) + ?Sized,
{
    // SAFETY: As in `relation_callback`.
    let context = unsafe { &*(context as *const Context<E, R, P>) };
    let Some(progress) = context.progress else {
        return;
    };
    if context.failed.load(Ordering::Relaxed) {
        return;
    }
    let set = ManuallyDrop::new(Ldd { id: set });
    if let Err(payload) = catch_unwind(AssertUnwindSafe(|| progress(&set))) {
        context.fail(None, Some(payload));
    }
}

impl Ldd {
    /// Saturation (van Dijk, Meijer, van de Pol, *Multi-core on-the-fly saturation*, TACAS 2019): returns the
    /// smallest superset of `self` that is closed under every event, computed bottom-up.
    ///
    /// Before event `i` fires on a set at its top position, `relation(i, set)` is asked for the relation to
    /// fire, so relations can be learned on the fly. Results are memoized within one call only, so a sub-result
    /// can miss the transitions that a relation gained after it was computed: a caller that learns repeats the
    /// call until nothing changes. `progress` is called with the growing set of states at position 0.
    ///
    /// With `parallel` the children of a node are saturated in parallel on the Lace workers, so the callbacks are
    /// called concurrently. They must not block on a lock while they apply a Sylvan operation: the operation can
    /// wait for every worker (garbage collection) or run other saturation work, including the callbacks, on the
    /// same thread.
    ///
    /// When called from outside Lace, operations, clones and drops of sets on other outside threads wait until
    /// saturation has finished, so the callbacks must not wait for such a thread, see [`Ldd`#blocking](Ldd#blocking).
    ///
    /// The first error of `relation` stops saturation (the remaining firings do nothing) and is returned; a panic
    /// in a callback is propagated.
    pub fn saturate<E, R, P>(
        &self,
        events: &[SaturationEvent<'_>],
        relation: &R,
        progress: Option<&P>,
        parallel: bool,
    ) -> Result<Ldd, E>
    where
        E: Send,
        R: Fn(usize, &Ldd) -> Result<Ldd, E> + Sync + ?Sized,
        P: Fn(&Ldd) + Sync + ?Sized,
    {
        // The metas from the top position on, kept alive for the call, and sorted on the top position.
        let mut order: Vec<usize> = (0..events.len()).collect();
        order.sort_by_key(|&i| events[i].top);
        let metas: Vec<Ldd> = order
            .iter()
            .map(|&i| {
                let mut meta = events[i].meta.clone();
                for _ in 0..events[i].top {
                    let (_, down, _) = meta
                        .node()
                        .expect("a relation meta covers every position up to its last one");
                    meta = down;
                }
                meta
            })
            .collect();
        let ffi_events: Vec<ffi::sylvan_sys_saturation_event> = order
            .iter()
            .zip(&metas)
            .map(|(&index, meta)| ffi::sylvan_sys_saturation_event {
                top: events[index].top,
                meta: meta.id,
                index,
            })
            .collect();

        let context = Context {
            relation,
            progress,
            failed: AtomicBool::new(false),
            error: Mutex::new(None),
            panic: Mutex::new(None),
        };
        let saturation = ffi::sylvan_sys_saturation {
            events: ffi_events.as_ptr(),
            count: ffi_events.len(),
            parallel: i32::from(parallel),
            relation: Some(relation_callback::<E, R, P>),
            progress: Some(progress_callback::<E, R, P>),
            context: &context as *const Context<E, R, P> as *mut c_void,
        };
        // Raw pointers are not `Send`, their addresses are.
        let pointer = &saturation as *const ffi::sylvan_sys_saturation as usize;
        let set = self.id;
        // SAFETY: `saturation` and everything it points to (the events, the metas that `metas` protects, and
        // `context`) outlive the call, and `self` protects the input. The result is protected by `run`.
        let result =
            run(move || unsafe { ffi::sylvan_sys_lddmc_saturate(pointer as *const ffi::sylvan_sys_saturation, set) });
        drop(metas);

        if let Some(payload) = context.panic.into_inner().unwrap_or_else(|e| e.into_inner()) {
            resume_unwind(payload);
        }
        match context.error.into_inner().unwrap_or_else(|e| e.into_inner()) {
            Some(error) => Err(error),
            None => Ok(result),
        }
    }

    /// Constrained predecessor saturation (Zhao and Ciardo, *Symbolic CTL model checking of asynchronous
    /// systems using constrained saturation*, ATVA 2009): returns `μX. self ∪ (constraint ∩ pre(X))`, the
    /// vectors of `self` and those of `constraint` that reach `self` through vectors of `constraint` only,
    /// where `pre` takes one step back along any event in `events`.
    ///
    /// Results are memoized in Sylvan's operation cache under `(node, constraint, depth, epoch)`. Calls
    /// with the same `epoch` share cached entries, so callers must pass a distinct `epoch` whenever
    /// `events` change.
    ///
    /// With `parallel`, independent branches of a node are saturated in parallel on the Lace workers.
    pub fn saturate_predecessors(
        &self,
        constraint: &Ldd,
        events: &[PredecessorEvent<'_>],
        epoch: u64,
        parallel: bool,
    ) -> Ldd {
        let mut order: Vec<usize> = (0..events.len()).collect();
        order.sort_by_key(|&i| events[i].top);
        let metas: Vec<Ldd> = order
            .iter()
            .map(|&i| {
                let mut meta = events[i].meta.clone();
                for _ in 0..events[i].top {
                    let (_, down, _) = meta
                        .node()
                        .expect("a relation meta covers every position up to its last one");
                    meta = down;
                }
                meta
            })
            .collect();
        let ffi_events: Vec<ffi::sylvan_sys_predecessor_event> = order
            .iter()
            .zip(&metas)
            .map(|(&index, meta)| ffi::sylvan_sys_predecessor_event {
                top: events[index].top,
                meta: meta.id,
                relation: events[index].relation.id,
            })
            .collect();

        let saturation = ffi::sylvan_sys_predecessor_saturation {
            events: ffi_events.as_ptr(),
            count: ffi_events.len(),
            parallel: i32::from(parallel),
            epoch,
        };
        // Raw pointers are not `Send`, their addresses are.
        let pointer = &saturation as *const ffi::sylvan_sys_predecessor_saturation as usize;
        let set = self.id;
        let constraint_id = constraint.id;
        // SAFETY: `saturation` and everything it points to (`ffi_events`, the descended `metas` kept alive
        // by `metas`, and the event relations kept alive by `events`), as well as `self` and `constraint`,
        // outlive the call. `run` executes on a Lace worker and protects the returned node.
        let result = run(move || unsafe {
            ffi::sylvan_sys_lddmc_saturate_predecessors(
                pointer as *const ffi::sylvan_sys_predecessor_saturation,
                set,
                constraint_id,
            )
        });
        drop(metas);
        result
    }
}
