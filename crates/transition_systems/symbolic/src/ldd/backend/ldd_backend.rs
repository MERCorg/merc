use std::hash::Hash;
use std::sync::atomic::AtomicU32;
use std::sync::atomic::Ordering;

use merc_utilities::MercError;

use crate::ForkJoinPool;
use crate::SatCount;

/// Process-wide counter backing [`SaturationEpoch::fresh`].
static NEXT_SATURATION_EPOCH: AtomicU32 = AtomicU32::new(1);

/// Identifies a fixed set of transition events in a backend's saturation cache.
///
/// Calls to [`LddOps::saturate_predecessors`] with the same epoch may reuse cached sub-results, so an
/// epoch must only be reused when the events (their relations, metas, and `top` positions) are unchanged.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SaturationEpoch(u32);

impl SaturationEpoch {
    /// Returns a fresh epoch distinct from all previously allocated epochs.
    pub fn fresh() -> Self {
        Self(NEXT_SATURATION_EPOCH.fetch_add(1, Ordering::Relaxed))
    }

    pub(crate) fn as_u32(self) -> u32 {
        self.0
    }
}

/// The OxiDD backend is its manager handle, so existing code that passes a `&LDDManagerRef` is a backend user.
pub type OxiddBackend = oxidd::ldd::LDDManagerRef;

/// The type of the LDDs of the backend `B`.
pub type LddOf<B> = <B as LddOps>::Ldd;

/// The value stored at a single position of an LDD vector.
pub type Value = u32;

/// A position in the vectors of an LDD, which is also the depth of the nodes that hold the values at that position.
pub type Level = usize;

/// The result of [`LddOps::relation_meta`].
pub struct BackendRelationMeta<L> {
    /// The meta LDD to pass to [`LddOps::relational_successors`] and [`LddOps::relational_predecessors`].
    pub meta: L,

    /// For every read parameter, in increasing order, its position in a vector of the relation.
    pub read_positions: Vec<Level>,

    /// For every written parameter, in increasing order, its position in a vector of the relation.
    pub write_positions: Vec<Level>,
}

impl<L> BackendRelationMeta<L> {
    pub fn new(meta: L, read_positions: Vec<Level>, write_positions: Vec<Level>) -> Self {
        Self {
            meta,
            read_positions,
            write_positions,
        }
    }
}

/// Provides the relation of a saturation event for a node, see [`LddOps::saturate`].
pub type RelationCallback<'a, L> = dyn Fn(usize, &L) -> Result<L, MercError> + Sync + 'a;

/// Reports the states that saturation found so far, see [`LddOps::saturate`].
pub type ProgressCallback<'a, L> = dyn Fn(&L) + Sync + 'a;

/// A saturation event: a group of transitions that saturation fires on nodes at its `top` position.
///
/// See [`LddOps::saturate`].
pub struct SaturationEvent<L> {
    /// The relation meta of the group, see [`LddOps::relation_meta`], from position 0.
    pub meta: L,

    /// The first position that the group reads or writes. The relation is fired on nodes at this position.
    pub top: Level,
}

impl<L> SaturationEvent<L> {
    pub fn new(meta: L, top: Level) -> Self {
        Self { meta, top }
    }
}

/// A transition relation for [`LddOps::saturate_predecessors`], with the meta of
/// [`LddOps::relation_meta`] from position 0 and `top` the first position it reads or writes.
pub struct PredecessorEvent<L> {
    pub relation: L,
    pub meta: L,
    pub top: Level,
}

/// The operations on LDDs that the symbolic algorithms use, see [`LddBackend`].
///
/// Implemented by the backend itself, where every operation acquires what it needs, and by the context
/// that [`LddBackend::with_ops`] provides, where that was done once.
pub trait LddOps: Sync {
    /// A set of vectors, or a meta description. Cloning is cheap and equal sets are equal values.
    type Ldd: Clone + Eq + Hash + Send + Sync;

    /// The empty set `∅`.
    fn empty_set(&self) -> Self::Ldd;

    /// The set `{ ⟨⟩ }` that only contains the empty vector.
    fn empty_vector(&self) -> Self::Ldd;

    /// Returns the set `{ vector }`.
    ///
    /// Fails in a [`LddBackend::with_ops`] context if the levels of the vector were not reserved.
    fn singleton(&self, vector: &[Value]) -> Result<Self::Ldd, MercError>;

    /// Returns `a ∪ b`.
    fn union(&self, a: &Self::Ldd, b: &Self::Ldd) -> Result<Self::Ldd, MercError>;

    /// Returns `a ∩ b`.
    fn intersection(&self, a: &Self::Ldd, b: &Self::Ldd) -> Result<Self::Ldd, MercError>;

    /// Returns `a ∖ b`.
    fn difference(&self, a: &Self::Ldd, b: &Self::Ldd) -> Result<Self::Ldd, MercError>;

    /// Returns `set ∪ { cube }`, which is cheaper than building the singleton for backends that can add a vector
    /// directly.
    fn union_cube(&self, set: &Self::Ldd, cube: &[Value]) -> Result<Self::Ldd, MercError> {
        self.union(set, &self.singleton(cube)?)
    }

    /// Returns the union of `set` and the vectors in `vectors`, which holds vectors of `length` values one after the
    /// other, see [`LddOps::union_cube`]. Backends whose intermediate results are expensive to protect add them in
    /// one operation.
    fn union_cubes(&self, set: &Self::Ldd, vectors: &[Value], length: usize) -> Result<Self::Ldd, MercError> {
        let mut result = set.clone();
        for vector in vectors.chunks_exact(length.max(1)) {
            result = self.union_cube(&result, vector)?;
        }
        Ok(result)
    }

    /// Returns the meta LDD that [`LddOps::project`] uses to keep exactly the positions `keep`.
    fn projection_meta(&self, keep: &[Level]) -> Result<Self::Ldd, MercError>;

    /// Projects the vectors of `set` onto the positions encoded in `meta`.
    fn project(&self, set: &Self::Ldd, meta: &Self::Ldd) -> Result<Self::Ldd, MercError>;

    /// Returns the meta LDD of a relation that reads the positions `read` and writes the positions `write`.
    ///
    /// A position in both occupies two consecutive positions `[read, write]` of the vectors of the relation, and
    /// a position in only one of them a single one.
    fn relation_meta(&self, read: &[Level], write: &[Level]) -> Result<BackendRelationMeta<Self::Ldd>, MercError>;

    /// Like [`LddOps::relation_meta`], for relations whose vectors end with one more value, an action label, that
    /// is not part of the states. Backends that ignore the levels beyond the meta can use the default.
    fn labeled_relation_meta(
        &self,
        read: &[Level],
        write: &[Level],
    ) -> Result<BackendRelationMeta<Self::Ldd>, MercError> {
        self.relation_meta(read, write)
    }

    /// The relational product: all vectors reachable in one step from `set` through `relation`.
    fn relational_successors(
        &self,
        set: &Self::Ldd,
        relation: &Self::Ldd,
        meta: &Self::Ldd,
    ) -> Result<Self::Ldd, MercError>;

    /// The inverse of [`LddOps::relational_successors`]: the vectors of `universe` from which a vector of `set`
    /// is reachable in one step.
    fn relational_predecessors(
        &self,
        set: &Self::Ldd,
        relation: &Self::Ldd,
        meta: &Self::Ldd,
        universe: &Self::Ldd,
    ) -> Result<Self::Ldd, MercError>;

    /// Returns true iff `set` is the empty set.
    fn is_empty(&self, set: &Self::Ldd) -> bool;

    /// Returns the number of vectors in `set`, as an approximation for large sets.
    fn len(&self, set: &Self::Ldd) -> f64;

    /// Returns the number of nodes of the diagram of `set`: its inner nodes and the terminals that it reaches, each
    /// shared node counted once.
    fn node_count(&self, set: &Self::Ldd) -> usize {
        let mut visited = std::collections::HashSet::new();
        let mut stack = vec![set.clone()];
        while let Some(current) = stack.pop() {
            if let Some((_, down, right)) = self.node(&current)
                && !visited.contains(&current)
            {
                stack.push(down);
                stack.push(right);
            }
            visited.insert(current);
        }
        visited.len()
    }

    /// Returns `(value, down, right)` of the root node of `set`, or `None` for the empty set and the empty
    /// vector.
    ///
    /// The `down` set holds the suffixes of vectors that start with `value`, and `right` the vectors that start
    /// with a larger value. Together this is enough to traverse a set, see [`LddOps::for_each_vector`].
    fn node(&self, set: &Self::Ldd) -> Option<(Value, Self::Ldd, Self::Ldd)>;

    /// Returns the set whose root is the node `(value, down, right)`: the vectors `value · d` for every `d` in
    /// `down`, and the vectors of `right`, which must all start with a larger value. When `down` is empty this is
    /// `right`, so the result is always reduced.
    ///
    /// `level` is the position of the node in the vectors. OxiDD stores the nodes per level, so there `down` must
    /// reside at `level + 1` and `right` at `level`, see [`LddOps::relevel`]; Sylvan ignores it. Fails in a
    /// [`LddBackend::with_ops`] context if the level was not reserved.
    fn make_node(
        &self,
        level: Level,
        value: Value,
        down: &Self::Ldd,
        right: &Self::Ldd,
    ) -> Result<Self::Ldd, MercError>;

    /// Whether the backend supports copy nodes, see [`LddOps::make_copy_node`].
    fn supports_copy_nodes(&self) -> bool {
        false
    }

    /// Returns a copy node, which only occurs in relations: at a read position it matches every value, and at a
    /// write position it writes the value that was read. `down` is the rest of the relation for those vectors,
    /// and `right` the other values at this position, which must not start with a copy node.
    ///
    /// A relation with copy nodes is not a set of vectors: only [`LddOps::relational_successors`],
    /// [`LddOps::relational_predecessors`] and [`LddOps::saturate`] interpret it, and operations that enumerate
    /// vectors reject it, see [`LddOps::contains_copy_nodes`]. Fails unless [`LddOps::supports_copy_nodes`].
    fn make_copy_node(&self, _down: &Self::Ldd, _right: &Self::Ldd) -> Result<Self::Ldd, MercError> {
        Err("this backend does not support copy nodes".into())
    }

    /// Whether `set` contains a copy node, see [`LddOps::make_copy_node`].
    fn contains_copy_nodes(&self, _set: &Self::Ldd) -> bool {
        false
    }

    /// Returns `set` such that its root resides at position `level`, for [`LddOps::make_node`]. The sets that the
    /// operations return reside at position 0, and the children of a node at position `l` reside at `l + 1` (down)
    /// and `l` (right). The default returns `set`, which is right for backends whose nodes do not depend on their
    /// position.
    fn relevel(&self, set: &Self::Ldd, _level: Level) -> Result<Self::Ldd, MercError> {
        Ok(set.clone())
    }

    /// Returns the length of the vectors in `set`, or 0 for the empty set.
    fn height(&self, set: &Self::Ldd) -> usize {
        // All right siblings have the same height, so only the down chain counts.
        let mut height = 0;
        let mut current = set.clone();
        while let Some((_, down, _)) = self.node(&current) {
            height += 1;
            current = down;
        }
        height
    }

    /// Returns true iff `set` contains `vector`.
    fn contains(&self, set: &Self::Ldd, vector: &[Value]) -> bool {
        let mut current = set.clone();
        let mut rest = vector;
        loop {
            match (self.node(&current), rest.split_first()) {
                // A terminal: the empty vector is in it iff it is not the empty set.
                (None, None) => return !self.is_empty(&current),
                (None, Some(_)) | (Some(_), None) => return false,
                (Some((value, down, right)), Some((&first, tail))) => match value.cmp(&first) {
                    std::cmp::Ordering::Less => current = right,
                    std::cmp::Ordering::Equal => {
                        current = down;
                        rest = tail;
                    }
                    std::cmp::Ordering::Greater => return false,
                },
            }
        }
    }

    /// Calls `callback` for every vector in `set`, in lexicographic order.
    fn for_each_vector(&self, set: &Self::Ldd, callback: &mut dyn FnMut(&[Value])) {
        fn visit<O: LddOps + ?Sized>(
            ops: &O,
            set: &O::Ldd,
            prefix: &mut Vec<Value>,
            callback: &mut dyn FnMut(&[Value]),
        ) {
            let mut current = set.clone();
            while let Some((value, down, right)) = ops.node(&current) {
                prefix.push(value);
                visit(ops, &down, prefix, callback);
                prefix.pop();
                current = right;
            }

            if !ops.is_empty(&current) {
                callback(prefix);
            }
        }

        visit(self, set, &mut Vec::new(), callback);
    }

    /// Collects the vectors of `set`, see [`LddOps::for_each_vector`].
    fn vectors(&self, set: &Self::Ldd) -> Vec<Vec<Value>> {
        let mut result = Vec::new();
        self.for_each_vector(set, &mut |vector| result.push(vector.to_vec()));
        result
    }

    /// Whether [`LddOps::saturate`] is available.
    fn supports_saturation(&self) -> bool {
        false
    }

    /// Saturation (van Dijk, Meijer, van de Pol, *Multi-core on-the-fly saturation*, TACAS 2019): returns the
    /// smallest superset of `set` that is closed under every event, computed bottom-up.
    ///
    /// Before an event fires on a node at its top position, `relation(event, node)` is asked for the
    /// relation to fire, which lets the caller learn the transitions of that node on the fly. It can be
    /// called from any worker of the backend, also concurrently, and an error stops saturation. Results
    /// are memoized, so a relation that grows during a call can leave sub-results that miss its new
    /// transitions: a caller that learned something calls `saturate` again until the result no longer
    /// changes and nothing was learned.
    ///
    /// `progress` is called with the (growing) set of states at position 0, which is a subset of the result.
    ///
    /// Not every backend has it, see [`LddOps::supports_saturation`]; the default returns an error.
    fn saturate(
        &self,
        _set: &Self::Ldd,
        _events: &[SaturationEvent<Self::Ldd>],
        _relation: &RelationCallback<'_, Self::Ldd>,
        _progress: Option<&ProgressCallback<'_, Self::Ldd>>,
    ) -> Result<Self::Ldd, MercError> {
        Err("this LDD backend does not implement saturation".into())
    }

    /// Constrained predecessor saturation (Zhao and Ciardo, *Symbolic CTL model checking of asynchronous
    /// systems using constrained saturation*, ATVA 2009): returns `μX. set ∪ (constraint ∩ pre(X))`, the
    /// vectors of `set` and those of `constraint` that reach `set` through vectors of `constraint` only,
    /// where `pre` takes one step back along any event in `events`.
    ///
    /// Sub-results are memoized in the backend's operation cache under `epoch`, so passing the same
    /// `epoch` across calls reuses cached entries and requires `events` to be unchanged.
    ///
    /// `progress` is called with the (growing) set at position 0 built so far, which is a subset of the
    /// result; it can be called from any worker, and not at all when the result is cached. Backends differ when no
    /// event fires at position 0: oxidd then reports once, with the result, and Sylvan not at all, since neither
    /// has a whole set at position 0 before the saturation of its children returns.
    ///
    /// Not every backend has it, see [`LddOps::supports_saturation`]; the default returns an error.
    fn saturate_predecessors(
        &self,
        _set: &Self::Ldd,
        _constraint: &Self::Ldd,
        _events: &[PredecessorEvent<Self::Ldd>],
        _epoch: SaturationEpoch,
        _progress: Option<&ProgressCallback<'_, Self::Ldd>>,
    ) -> Result<Self::Ldd, MercError> {
        Err("this LDD backend does not implement constrained predecessor saturation".into())
    }
}

/// An LDD implementation.
///
/// This trait contains the operations that the symbolic algorithms need, and is
/// implemented by
///
/// - [`OxiddBackend`], always available, which is OxiDD's [`LDDManagerRef`](oxidd::ldd::LDDManagerRef), and
/// - `SylvanBackend`, with the `sylvan` feature, which uses the multi-core library Sylvan.
///
/// An LDD set is a set of vectors of equal length, whose positions hold [`Value`]s. A relation
/// over such vectors is also an LDD, and its [meta](LddOps::relation_meta) describes which
/// positions of the state vector it reads and writes, as in LTSmin and `lpsreach`.
///
/// # Locking
///
/// OxiDD operations take the lock of the manager, which is expensive when done for every operation,
/// and must not be taken again inside an operation that holds it, such as saturation. So the
/// operations are in [`LddOps`], which [`LddBackend`] implements for single calls, and algorithms that
/// apply many operations run inside [`LddBackend::with_ops`] on the `&dyn LddOps` they are given.
/// For OxiDD that is one acquisition of the manager and the `_edge` operations. The levels of the
/// vectors must then exist already, see [`LddBackend::reserve_levels`].
///
/// # Design notes
///
/// - The backend value is the *manager*: a cheap, cloneable handle that creates sets and applies
///   operations to them. For OxiDD this is the `LDDManagerRef` itself; Sylvan keeps global state, so
///   there the backend is only a token that proves it has been started. Sets are the associated
///   [`LddOps::Ldd`] type, an owned and reference counted handle.
/// - Operations return a `Result` because OxiDD reports an exhausted node table as an error.
///   Sylvan aborts instead, so for it they are always `Ok`.
/// - Algorithms that build nodes (the file formats, [`merge`](crate::merge)) use [`LddOps::make_node`]. OxiDD
///   stores the nodes per level, so there they pass the level of the node and move a reused sub-diagram to its new
///   level with [`LddOps::relevel`]; Sylvan ignores both.
pub trait LddBackend: LddOps + Clone + Send {
    /// Remembers the counts of nodes between calls of [`LddBackend::len_cached`].
    type LenCache: Default + Send;

    /// The worker threads of the backend, on which parallel algorithms fork, see [`crate::parallel_map_reduce`].
    type Pool: ForkJoinPool;

    /// Returns the worker threads of the backend. Forking inside [`LddBackend::with_ops`] is allowed: the
    /// operations can be used from every worker.
    fn pool(&self) -> &Self::Pool;

    /// Returns the number of vectors in `set`, exact as long as it comfortably fits in 128 bits. The cache can be
    /// reused for other sets, and makes counting a slightly changed set incremental.
    fn len_cached(&self, set: &Self::Ldd, cache: &mut Self::LenCache) -> SatCount;

    /// Makes sure that vectors of length `levels` can be created inside [`LddBackend::with_ops`]. OxiDD needs a
    /// level for every position, Sylvan nothing. Must not be called inside `with_ops`.
    fn reserve_levels(&self, _levels: usize) {}

    /// Runs `f` with the operations of this backend, acquiring what they need once instead of for every
    /// operation, see [`LddBackend`](#locking). The default passes the backend itself.
    ///
    /// Do not take exclusive access to the backend, or call [`LddBackend::reserve_levels`], inside `f`.
    fn with_ops<R: Send, F: FnOnce(&dyn LddOps<Ldd = Self::Ldd>) -> R + Send>(&self, f: F) -> R {
        f(self)
    }

    /// Logs backend specific statistics at `info` level, such as the number of nodes. Does nothing by default.
    fn log_statistics(&self) {}
}
