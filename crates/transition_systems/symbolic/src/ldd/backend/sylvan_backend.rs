use std::sync::Arc;
use std::sync::atomic::AtomicU32;

use merc_sylvan::Ldd;
use merc_sylvan::Sylvan;
use merc_sylvan::SylvanConfig;
use merc_utilities::MercError;

use crate::ForkJoinPool;
use crate::SatCount;

use super::BackendRelationMeta;
use super::LddBackend;
use super::LddOps;
use super::ProgressCallback;
use super::RelationCallback;
use super::SaturationEvent;
use super::Value;

/// The [`LddBackend`] that uses the multi-core library Sylvan, through the safe interface of `merc_sylvan`.
///
/// Sylvan keeps one global node table, so every [`SylvanBackend`] in a process shares the sets.
///
/// It is also a [`BddBackend`](crate::BddBackend), whose BDDs live in the same Sylvan instance. Sylvan has no
/// variable objects, so every backend (and its clones) numbers the BDD variables it adds on its own.
#[derive(Clone, Debug)]
pub struct SylvanBackend {
    pub(crate) sylvan: Sylvan,

    /// The number of BDD variables that were added.
    pub(crate) bdd_vars: Arc<AtomicU32>,
}

impl SylvanBackend {
    /// Starts Sylvan with the given configuration, unless it is already running, in which case the
    /// configuration is ignored.
    pub fn new(config: &SylvanConfig) -> Self {
        Self {
            sylvan: Sylvan::initialise(config),
            bdd_vars: Arc::new(AtomicU32::new(0)),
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

    fn union(&self, a: &Ldd, b: &Ldd) -> Result<Ldd, MercError> {
        Ok(a.union(b))
    }

    fn intersection(&self, a: &Ldd, b: &Ldd) -> Result<Ldd, MercError> {
        Ok(a.intersection(b))
    }

    fn difference(&self, a: &Ldd, b: &Ldd) -> Result<Ldd, MercError> {
        Ok(a.difference(b))
    }

    fn projection_meta(&self, keep: &[usize]) -> Result<Ldd, MercError> {
        Ok(self.sylvan.projection_meta(keep))
    }

    fn project(&self, set: &Ldd, meta: &Ldd) -> Result<Ldd, MercError> {
        Ok(set.project(meta))
    }

    fn relation_meta(&self, read: &[usize], write: &[usize]) -> Result<BackendRelationMeta<Ldd>, MercError> {
        let (meta, read_positions, write_positions) = self.sylvan.relation_meta(read, write);
        Ok(BackendRelationMeta {
            meta,
            read_positions,
            write_positions,
        })
    }

    fn labeled_relation_meta(&self, read: &[usize], write: &[usize]) -> Result<BackendRelationMeta<Ldd>, MercError> {
        let (meta, read_positions, write_positions) = self.sylvan.labeled_relation_meta(read, write);
        Ok(BackendRelationMeta {
            meta,
            read_positions,
            write_positions,
        })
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

    fn make_node(&self, _level: usize, value: Value, down: &Ldd, right: &Ldd) -> Result<Ldd, MercError> {
        Ok(self.sylvan.make_node(value, down, right))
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
            .map(|event| merc_sylvan::SaturationEvent {
                meta: &event.meta,
                top: event.top,
            })
            .collect();
        // The children of a node are saturated in parallel on the Lace workers; the callbacks are `Sync`.
        set.saturate(&events, relation, progress, self.sylvan.workers() > 1)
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
