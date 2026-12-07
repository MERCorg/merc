//! A fork-join pool interface over the worker threads of a decision diagram library, and a parallel
//! map-reduce over index ranges as a balanced tree of `join`s on it.

use std::ops::Range;

use oxidd::WorkerPool;

/// The worker threads of a decision diagram library, as a fork-join pool: OxiDD's rayon pool, or the
/// Lace workers of Sylvan.
///
/// Decision diagram operations are cheapest on the workers of their own library, so parallel algorithms
/// fork with this pool rather than another one.
pub trait ForkJoinPool: Sync {
    /// The number of worker threads, at least one.
    fn num_threads(&self) -> usize;

    /// Runs `f` on a worker of the pool, so that [`ForkJoinPool::join`]s inside it are cheap.
    fn install<R: Send, F: FnOnce() -> R + Send>(&self, f: F) -> R;

    /// Runs `a` and `b`, potentially in parallel, and returns both results.
    fn join<RA, RB, A, B>(&self, a: A, b: B) -> (RA, RB)
    where
        RA: Send,
        RB: Send,
        A: FnOnce() -> RA + Send,
        B: FnOnce() -> RB + Send;

    /// Runs `f` once on every worker, for example to drop thread-affine state.
    fn broadcast(&self, f: &(dyn Fn() + Sync));
}

impl ForkJoinPool for oxidd_core::util::Workers {
    fn num_threads(&self) -> usize {
        self.current_num_threads()
    }

    fn install<R: Send, F: FnOnce() -> R + Send>(&self, f: F) -> R {
        WorkerPool::install(self, f)
    }

    fn join<RA, RB, A, B>(&self, a: A, b: B) -> (RA, RB)
    where
        RA: Send,
        RB: Send,
        A: FnOnce() -> RA + Send,
        B: FnOnce() -> RB + Send,
    {
        WorkerPool::join(self, a, b)
    }

    fn broadcast(&self, f: &(dyn Fn() + Sync)) {
        WorkerPool::broadcast(self, |_| f());
    }
}

/// Computes `map(i)` for every `i` in `range` and combines the results with `reduce`, which must be
/// associative, as a balanced tree of `join`s on `workers`. Every `map(i)` is evaluated, unless one of
/// them fails. The range must not be empty.
pub fn parallel_map_reduce<W, T, E, M, R>(workers: &W, range: Range<usize>, map: &M, reduce: &R) -> Result<T, E>
where
    W: ForkJoinPool + ?Sized,
    T: Send,
    E: Send,
    M: Fn(usize) -> Result<T, E> + Sync,
    R: Fn(T, T) -> Result<T, E> + Sync,
{
    fn split<W, T, E, M, R>(workers: &W, range: Range<usize>, map: &M, reduce: &R) -> Result<T, E>
    where
        W: ForkJoinPool + ?Sized,
        T: Send,
        E: Send,
        M: Fn(usize) -> Result<T, E> + Sync,
        R: Fn(T, T) -> Result<T, E> + Sync,
    {
        if range.len() == 1 {
            return map(range.start);
        }
        let middle = range.start + range.len() / 2;
        let (a, b) = workers.join(
            || split(workers, range.start..middle, map, reduce),
            || split(workers, middle..range.end, map, reduce),
        );
        reduce(a?, b?)
    }

    assert!(!range.is_empty(), "the range must not be empty");
    workers.install(|| split(workers, range, map, reduce))
}
