use sylvan_sys as ffi;

use crate::lace::run;
use crate::lace::run_value;
use crate::lace::with_references;

/// The value type of a single position of an LDD vector.
pub type Value = u32;

/// A set of vectors of equal length, or a meta description, as a protected node in the Sylvan table.
///
/// Equal sets are equal nodes, so [`PartialEq`] and [`Hash`] are constant time.
///
/// # Blocking
///
/// Cloning or dropping a set that is not a constant changes Sylvan's reference table. On a thread outside Lace that
/// takes the lock that operations from outside Lace share, so it waits until the operation, or the whole
/// [`Sylvan::enter`](crate::Sylvan::enter), [`Sylvan::join`](crate::Sylvan::join) or [`Ldd::saturate`] call, of another
/// thread has finished. Code that runs on a worker, such as the closure of `enter` or a callback of saturation, must
/// therefore not wait for an outside thread that clones or drops a set: the two deadlock.
#[derive(Debug, Hash, PartialEq, Eq)]
pub struct Ldd {
    pub(crate) id: ffi::MDD,
}

impl Ldd {
    /// Protects `id`.
    ///
    /// Must be called on a Lace worker if `id` was just computed, see the safety section of the crate documentation.
    pub(crate) fn new(id: ffi::MDD) -> Ldd {
        // A constant needs no reference, and so not the lock of `with_references`, which waits for the operations of
        // other threads.
        if id > ffi::lddmc_true {
            // SAFETY: `id` is a valid node, and `with_references` excludes garbage collection while the reference
            // table changes.
            with_references(|| unsafe { ffi::lddmc_ref(id) });
        }
        Ldd { id }
    }

    /// Returns the union `self ∪ other`.
    pub fn union(&self, other: &Ldd) -> Ldd {
        // SAFETY: Both operands are protected by `self` and `other`.
        run(|| unsafe { ffi::lddmc_union(self.id, other.id) })
    }

    /// Returns the intersection `self ∩ other`.
    pub fn intersection(&self, other: &Ldd) -> Ldd {
        // SAFETY: See `union`.
        run(|| unsafe { ffi::lddmc_intersect(self.id, other.id) })
    }

    /// Returns the difference `self ∖ other`.
    pub fn difference(&self, other: &Ldd) -> Ldd {
        // SAFETY: See `union`.
        run(|| unsafe { ffi::lddmc_minus(self.id, other.id) })
    }

    /// Returns the union of `self` and the vectors in `vectors`, which holds vectors of `length` values one after the
    /// other.
    ///
    /// The vectors are added in one operation, whose intermediate sets are only protected on the stack of the Lace
    /// worker. Adding them one by one would protect every intermediate set with an [`Ldd`], whose reference is an
    /// entry in Sylvan's reference table that all workers share.
    ///
    /// # Panics
    ///
    /// Panics when the length of `vectors` is not a multiple of `length`.
    pub fn union_cubes(&self, vectors: &[Value], length: usize) -> Ldd {
        assert!(
            if length == 0 {
                vectors.is_empty()
            } else {
                vectors.len().is_multiple_of(length)
            },
            "{} values do not form vectors of length {length}",
            vectors.len()
        );
        let set = self.id;
        run(move || {
            let mut result = set;
            // SAFETY: `result` stays on the stack of this worker until it is popped, so the set it refers to is
            // protected from garbage collection while the vectors are added, and `self` protects `set` before that.
            // `lddmc_union_cube` only reads its values, despite its mutable pointer, and `vectors` holds `length`
            // values from every chunk on.
            unsafe {
                ffi::lddmc_refs_pushptr(&result);
                for vector in vectors.chunks_exact(length.max(1)) {
                    result = ffi::lddmc_union_cube(result, vector.as_ptr().cast_mut(), length);
                }
                ffi::lddmc_refs_popptr(1);
            }
            result
        })
    }

    /// Projects the vectors onto the positions kept by `meta`, see [`Sylvan::projection_meta`](crate::Sylvan::projection_meta).
    pub fn project(&self, meta: &Ldd) -> Ldd {
        // SAFETY: See `union`.
        run(|| unsafe { ffi::lddmc_project(self.id, meta.id) })
    }

    /// Returns the vectors reachable in one step from `self` through the relation `rel`, see
    /// [`Sylvan::relation_meta`](crate::Sylvan::relation_meta).
    pub fn relational_successors(&self, rel: &Ldd, meta: &Ldd) -> Ldd {
        // SAFETY: See `union`.
        run(|| unsafe { ffi::lddmc_relprod(self.id, rel.id, meta.id) })
    }

    /// Returns the vectors in `universe` from which `self` is reachable in one step through `rel`.
    pub fn relational_predecessors(&self, rel: &Ldd, meta: &Ldd, universe: &Ldd) -> Ldd {
        // SAFETY: See `union`.
        run(|| unsafe { ffi::lddmc_relprev(self.id, rel.id, meta.id, universe.id) })
    }

    /// Returns true iff this is the empty set.
    pub fn is_empty(&self) -> bool {
        self.id == ffi::lddmc_false
    }

    /// Returns the number of vectors as a floating point number, which is approximate for large sets.
    pub fn len(&self) -> f64 {
        // SAFETY: Protected by `self`.
        run_value(|| unsafe { ffi::sylvan_sys_lddmc_satcount(self.id) })
    }

    /// Returns the number of nodes of the diagram.
    pub fn node_count(&self) -> usize {
        // A constant owns no reference, so it can outlive Sylvan. `lddmc_nodecount` returns 0 for it, but only after
        // sizing its traversal bitmap from the node table, which no longer exists then.
        if self.id <= ffi::lddmc_true {
            return 0;
        }

        // SAFETY: Protected by `self`, which keeps Sylvan running. Counting creates no nodes, so it starts no garbage
        // collection, and it marks the visited nodes in a bitmap of this thread (`nodes_scratch`) instead of in the
        // nodes, so concurrent lookups in the node table and concurrent counts are unaffected.
        unsafe { ffi::lddmc_nodecount(self.id) }
    }

    /// Returns whether the root is a copy node, see [`Sylvan::make_copy_node`](crate::Sylvan::make_copy_node).
    pub fn is_copy(&self) -> bool {
        // SAFETY: Reads the root of a protected node, which allocates nothing.
        self.id > ffi::lddmc_true && unsafe { ffi::lddmc_iscopy(self.id) } != 0
    }

    /// Returns the value of the root node, and the sets of its `down` and `right` children, or
    /// `None` for the empty set and the empty vector.
    ///
    /// The value of a copy node, see [`Ldd::is_copy`], is meaningless.
    ///
    /// The `down` set holds the suffixes of the vectors that start with the value, and `right` the
    /// vectors that start with another (larger) value.
    pub fn node(&self) -> Option<(Value, Ldd, Ldd)> {
        if self.id <= ffi::lddmc_true {
            return None;
        }

        // SAFETY: The children of a protected node are alive; we reference them before returning.
        unsafe {
            Some((
                ffi::lddmc_getvalue(self.id),
                Ldd::new(ffi::lddmc_getdown(self.id)),
                Ldd::new(ffi::lddmc_getright(self.id)),
            ))
        }
    }

    /// Calls `callback` for every vector in the set, in lexicographic order.
    ///
    /// Runs on the calling thread and not on a Lace worker, so the callback may panic or block.
    pub fn for_each_vector<F: FnMut(&[Value])>(&self, mut callback: F) {
        visit(self.id, &mut Vec::new(), &mut callback);
    }
}

/// Enumerates the vectors of the node `root`, which must be kept alive by the caller.
fn visit<F: FnMut(&[Value])>(root: ffi::MDD, prefix: &mut Vec<Value>, callback: &mut F) {
    let mut current = root;
    // SAFETY: All nodes that are reachable from a protected node are alive, and reading them does
    // not allocate, so no garbage collection can start.
    unsafe {
        while current > ffi::lddmc_true {
            prefix.push(ffi::lddmc_getvalue(current));
            visit(ffi::lddmc_getdown(current), prefix, callback);
            prefix.pop();
            current = ffi::lddmc_getright(current);
        }
    }
    if current == ffi::lddmc_true {
        callback(prefix);
    }
}

impl Clone for Ldd {
    fn clone(&self) -> Ldd {
        Ldd::new(self.id)
    }
}

impl Drop for Ldd {
    fn drop(&mut self) {
        if self.id > ffi::lddmc_true {
            // SAFETY: Every `Ldd` that is not a constant owns exactly one reference, and `with_references` excludes
            // garbage collection while the reference table changes.
            with_references(|| unsafe { ffi::lddmc_deref(self.id) })
        }
    }
}

#[cfg(test)]
mod tests {
    use std::panic::AssertUnwindSafe;

    use crate::Ldd;
    use crate::Sylvan;
    use crate::SylvanConfig;
    use crate::Value;

    /// A small table, such that the tests below trigger garbage collection.
    fn sylvan() -> Sylvan {
        Sylvan::initialise(&SylvanConfig {
            workers: 2,
            memory_cap: 64 << 20,
            ..Default::default()
        })
    }

    fn vectors(set: &Ldd) -> Vec<Vec<Value>> {
        let mut result = Vec::new();
        set.for_each_vector(|vector| result.push(vector.to_vec()));
        result
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_basic_operations() {
        let sylvan = sylvan();
        let a = sylvan.singleton(&[1, 2]);
        let b = sylvan.singleton(&[1, 3]);

        let union = a.union(&b);
        assert_eq!(vectors(&union), vec![vec![1, 2], vec![1, 3]]);
        assert_eq!(union.len(), 2.0);
        assert!(union.difference(&union).is_empty());
        assert!(union.intersection(&a) == a);
        assert!(sylvan.empty_set().is_empty());
        assert_eq!(vectors(&sylvan.empty_vector()), vec![Vec::<Value>::new()]);

        let (value, down, right) = union.node().unwrap();
        assert_eq!(value, 1);
        assert_eq!(vectors(&down), vec![vec![2], vec![3]]);
        assert!(right.is_empty());
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_panic_in_callback_is_propagated() {
        let sylvan = sylvan();
        let set = sylvan.singleton(&[1]);
        let result = std::panic::catch_unwind(AssertUnwindSafe(|| set.for_each_vector(|_| panic!("callback"))));
        assert!(result.is_err());
    }

    /// Builds many sets that are not kept alive, to force the table to collect garbage, and checks
    /// that the sets that are kept survive.
    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_garbage_collection_keeps_referenced_sets() {
        let sylvan = sylvan();
        let kept = (0..200u32).fold(sylvan.empty_set(), |set, i| {
            set.union(&sylvan.singleton(&[i % 7, i % 11, i % 13, i]))
        });
        let expected = vectors(&kept);

        for round in 0..300u32 {
            let mut garbage = sylvan.empty_set();
            for i in 0..300u32 {
                garbage = garbage.union(&sylvan.singleton(&[round, i, i * round, i ^ round]));
            }
            assert!(!garbage.is_empty());
        }

        assert_eq!(vectors(&kept), expected);
    }

    /// Adding vectors in bulk gives the same set as adding them one by one, also when garbage is collected while the
    /// vectors are added.
    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_union_cubes() {
        let sylvan = sylvan();
        let start = sylvan.singleton(&[0, 0, 0]);
        assert!(start.union_cubes(&[], 3) == start);

        for round in 0..10u32 {
            let flat: Vec<Value> = (0..5_000u32).flat_map(|i| [i % 17, i ^ round, i]).collect();
            let bulk = start.union_cubes(&flat, 3);
            // One by one inside `enter`, since every operation from outside Lace is a task of its own.
            let expected = sylvan.enter(|| {
                flat.as_chunks::<3>()
                    .0
                    .iter()
                    .fold(start.clone(), |set, vector| set.union(&sylvan.singleton(vector)))
            });
            assert!(bulk == expected, "round {round} differs");
        }
    }

    /// Operations inside `enter` are direct calls on a worker, also nested and from several outside threads.
    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_enter() {
        let sylvan = &sylvan();
        assert!(sylvan.workers() >= 1);

        let results: Vec<_> = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..4u32)
                .map(|thread| {
                    scope.spawn(move || {
                        sylvan.enter(|| {
                            let mut set = sylvan.empty_set();
                            for i in 0..500u32 {
                                set = set.union(&sylvan.singleton(&[thread, i]));
                            }
                            // A nested `enter` runs on the same worker.
                            sylvan.enter(|| set.len())
                        })
                    })
                })
                .collect();
            handles.into_iter().map(|handle| handle.join().unwrap()).collect()
        });
        assert_eq!(results, vec![500.0; 4]);
    }

    /// A parallel sum over a range with nested joins, from outside Lace and from inside `enter`, and building sets
    /// in both halves, whose nodes must survive garbage collection in the other half.
    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_join() {
        fn sum(sylvan: &Sylvan, range: std::ops::Range<u32>) -> Ldd {
            if range.len() == 1 {
                return sylvan.singleton(&[range.start % 7, range.start]);
            }
            let middle = range.start + range.len() as u32 / 2;
            let (a, b) = sylvan.join(|| sum(sylvan, range.start..middle), || sum(sylvan, middle..range.end));
            a.union(&b)
        }

        let sylvan = &sylvan();
        assert_eq!(sum(sylvan, 0..1000).len(), 1000.0);
        assert_eq!(sylvan.enter(|| sum(sylvan, 0..5000)).len(), 5000.0);
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_panic_in_join_is_propagated() {
        let sylvan = sylvan();
        let result = std::panic::catch_unwind(AssertUnwindSafe(|| sylvan.join(|| 1, || panic!("join"))));
        assert!(result.is_err());
        assert_eq!(sylvan.join(|| 1, || 2), (1, 2));
    }

    /// Every worker runs the closure exactly once.
    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_on_each_worker() {
        let sylvan = sylvan();
        let threads = std::sync::Mutex::new(Vec::new());
        sylvan.on_each_worker(&|| threads.lock().unwrap().push(std::thread::current().id()));
        let mut threads = threads.into_inner().unwrap();
        assert_eq!(threads.len(), sylvan.workers());
        threads.sort_by_key(|id| format!("{id:?}"));
        threads.dedup();
        assert_eq!(threads.len(), sylvan.workers());
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_panic_in_enter_is_propagated() {
        let sylvan = sylvan();
        let result = std::panic::catch_unwind(AssertUnwindSafe(|| sylvan.enter(|| panic!("enter"))));
        assert!(result.is_err());

        // Sylvan is still usable afterwards.
        assert_eq!(sylvan.enter(|| sylvan.singleton(&[1, 2]).len()), 1.0);
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_concurrent_use() {
        let sylvan = &sylvan();
        let results: Vec<_> = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..4u32)
                .map(|thread| {
                    scope.spawn(move || {
                        let mut set = sylvan.empty_set();
                        for i in 0..2000u32 {
                            set = set.union(&sylvan.singleton(&[thread, i % 50, i]));
                        }
                        set.len()
                    })
                })
                .collect();
            handles.into_iter().map(|handle| handle.join().unwrap()).collect()
        });
        assert_eq!(results, vec![2000.0; 4]);
    }
}
