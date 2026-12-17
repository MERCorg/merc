use merc_utilities::MercError;
use rustc_hash::FxHashSet;
use sylvan_rs::Ldd;
use sylvan_rs::Sylvan;
use sylvan_rs::SylvanConfig;

use crate::ForkJoinPool;
use crate::SatCount;

use super::BackendRelationMeta;
use super::LddBackend;
use super::LddOps;
use super::Level;
use super::PredecessorEvent;
use super::ProgressCallback;
use super::RelationCallback;
use super::SaturationEpoch;
use super::SaturationEvent;
use super::Value;

/// The [`LddBackend`] that uses the multi-core library Sylvan, through the safe interface of `sylvan_rs`.
///
/// Sylvan keeps one global node table, so every [`SylvanBackend`] in a process shares the sets.
///
/// It is also a [`BddBackend`](crate::BddBackend), whose BDDs live in the same Sylvan instance. The BDD variables
/// are numbered process wide, see [`Sylvan::add_bdd_vars`], so a BDD means the same in every backend, and the
/// variables of a backend are the ranges that [`BddBackend::add_vars`](crate::BddBackend::add_vars) returned, not
/// `0..num_vars()`.
#[derive(Clone, Debug)]
pub struct SylvanBackend {
    pub(crate) sylvan: Sylvan,
}

impl SylvanBackend {
    /// Starts Sylvan with the given configuration, unless it is already running, in which case the
    /// configuration is ignored.
    pub fn new(config: &SylvanConfig) -> Self {
        Self {
            sylvan: Sylvan::initialise(config),
        }
    }
}

impl LddOps for SylvanBackend {
    type Ldd = Ldd;

    fn empty_set(&self) -> Ldd {
        self.sylvan.empty_set()
    }

    fn empty_vector(&self) -> Ldd {
        self.sylvan.empty_vector()
    }

    fn singleton(&self, vector: &[Value]) -> Result<Ldd, MercError> {
        Ok(self.sylvan.singleton(vector))
    }

    fn union_cube(&self, set: &Ldd, cube: &[Value]) -> Result<Ldd, MercError> {
        Ok(set.union_cubes(cube, cube.len()))
    }

    fn union_cubes(&self, set: &Ldd, vectors: &[Value], length: usize) -> Result<Ldd, MercError> {
        Ok(set.union_cubes(vectors, length))
    }

    fn union(&self, a: &Ldd, b: &Ldd) -> Result<Ldd, MercError> {
        Ok(a.union(b))
    }

    fn intersection(&self, a: &Ldd, b: &Ldd) -> Result<Ldd, MercError> {
        Ok(a.intersection(b))
    }

    fn difference(&self, a: &Ldd, b: &Ldd) -> Result<Ldd, MercError> {
        Ok(a.difference(b))
    }

    fn projection_meta(&self, keep: &[Level]) -> Result<Ldd, MercError> {
        Ok(self.sylvan.projection_meta(keep))
    }

    fn project(&self, set: &Ldd, meta: &Ldd) -> Result<Ldd, MercError> {
        Ok(set.project(meta))
    }

    fn relation_meta(&self, read: &[Level], write: &[Level]) -> Result<BackendRelationMeta<Ldd>, MercError> {
        let (meta, read_positions, write_positions) = self.sylvan.relation_meta(read, write);
        Ok(BackendRelationMeta::new(meta, read_positions, write_positions))
    }

    fn labeled_relation_meta(&self, read: &[Level], write: &[Level]) -> Result<BackendRelationMeta<Ldd>, MercError> {
        let (meta, read_positions, write_positions) = self.sylvan.labeled_relation_meta(read, write);
        Ok(BackendRelationMeta::new(meta, read_positions, write_positions))
    }

    fn relational_successors(&self, set: &Ldd, relation: &Ldd, meta: &Ldd) -> Result<Ldd, MercError> {
        Ok(set.relational_successors(relation, meta))
    }

    fn relational_predecessors(&self, set: &Ldd, relation: &Ldd, meta: &Ldd, universe: &Ldd) -> Result<Ldd, MercError> {
        Ok(set.relational_predecessors(relation, meta, universe))
    }

    fn is_empty(&self, set: &Ldd) -> bool {
        set.is_empty()
    }

    fn len(&self, set: &Ldd) -> f64 {
        set.len()
    }

    fn node(&self, set: &Ldd) -> Option<(Value, Ldd, Ldd)> {
        set.node()
    }

    fn node_count(&self, set: &Ldd) -> usize {
        // Sylvan only counts the inner nodes, and every inner node reaches both terminals.
        match set.node() {
            None => 1,
            Some(_) => set.node_count() + 2,
        }
    }

    fn make_node(&self, _level: Level, value: Value, down: &Ldd, right: &Ldd) -> Result<Ldd, MercError> {
        Ok(self.sylvan.make_node(value, down, right))
    }

    fn supports_copy_nodes(&self) -> bool {
        true
    }

    fn make_copy_node(&self, down: &Ldd, right: &Ldd) -> Result<Ldd, MercError> {
        if right.is_copy() {
            return Err("the right sibling of a copy node cannot be a copy node".into());
        }
        Ok(self.sylvan.make_copy_node(down, right))
    }

    fn contains_copy_nodes(&self, set: &Ldd) -> bool {
        // Visits every node once, since the nodes are shared.
        let mut visited = FxHashSet::default();
        let mut stack = vec![set.clone()];
        while let Some(set) = stack.pop() {
            if set.is_copy() {
                return true;
            }
            if let Some((_, down, right)) = set.node()
                && visited.insert(set)
            {
                stack.push(down);
                stack.push(right);
            }
        }
        false
    }

    fn supports_saturation(&self) -> bool {
        true
    }

    fn saturate(
        &self,
        set: &Ldd,
        events: &[SaturationEvent<Ldd>],
        relation: &RelationCallback<'_, Ldd>,
        progress: Option<&ProgressCallback<'_, Ldd>>,
    ) -> Result<Ldd, MercError> {
        let events: Vec<_> = events
            .iter()
            .map(|event| sylvan_rs::SaturationEvent {
                meta: &event.meta,
                top: event.top,
            })
            .collect();
        // The children of a node are saturated in parallel on the Lace workers; the callbacks are `Sync`.
        set.saturate(&events, relation, progress, self.sylvan.workers() > 1)
    }

    fn saturate_predecessors(
        &self,
        set: &Ldd,
        constraint: &Ldd,
        events: &[PredecessorEvent<Ldd>],
        epoch: SaturationEpoch,
        progress: Option<&ProgressCallback<'_, Ldd>>,
    ) -> Result<Ldd, MercError> {
        let events: Vec<_> = events
            .iter()
            .map(|event| sylvan_rs::PredecessorEvent {
                meta: &event.meta,
                relation: &event.relation,
                top: event.top,
            })
            .collect();
        Ok(set.saturate_predecessors(
            constraint,
            &events,
            u64::from(epoch.as_u32()),
            self.sylvan.workers() > 1,
            progress,
        ))
    }

    fn for_each_vector(&self, set: &Ldd, callback: &mut dyn FnMut(&[Value])) {
        // Sylvan can enumerate directly, which avoids referencing every node on the way.
        set.for_each_vector(callback);
    }
}

impl LddBackend for SylvanBackend {
    type LenCache = ();
    type Pool = Sylvan;

    fn pool(&self) -> &Sylvan {
        &self.sylvan
    }

    fn with_ops<R: Send, F: FnOnce(&dyn LddOps<Ldd = Ldd>) -> R + Send>(&self, f: F) -> R {
        // One entry into Lace for all the operations of `f`, which are then direct calls on a worker.
        self.sylvan.enter(|| f(self))
    }

    fn len_cached(&self, set: &Ldd, _cache: &mut ()) -> SatCount {
        // Sylvan counts in a double, which is exact up to 2^53.
        let count = set.len();
        if count < (1u64 << 53) as f64 {
            SatCount::Exact(count as u128)
        } else {
            SatCount::Approximate(count)
        }
    }
}

/// The Lace workers of Sylvan: a `join` spawns a Lace task, and inside [`ForkJoinPool::install`] every operation is a
/// direct call on a worker.
impl ForkJoinPool for Sylvan {
    fn num_threads(&self) -> usize {
        self.workers().max(1)
    }

    fn install<R: Send, F: FnOnce() -> R + Send>(&self, f: F) -> R {
        self.enter(f)
    }

    fn join<RA, RB, A, B>(&self, a: A, b: B) -> (RA, RB)
    where
        RA: Send,
        RB: Send,
        A: FnOnce() -> RA + Send,
        B: FnOnce() -> RB + Send,
    {
        Sylvan::join(self, a, b)
    }

    fn broadcast(&self, f: &(dyn Fn() + Sync)) {
        self.on_each_worker(f)
    }
}
