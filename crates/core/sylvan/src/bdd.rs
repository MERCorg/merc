//! The binary decision diagrams (BDDs) of Sylvan, which share the node table, the workers and the
//! protection scheme of the [`Ldd`](crate::Ldd)s, see the crate documentation.

use std::ops::Range;
use std::sync::atomic::AtomicU32;
use std::sync::atomic::Ordering;

use sylvan_sys as ffi;

use crate::Sylvan;
use crate::lace::run_value;
use crate::lace::with_references;

/// The number of a BDD variable. Sylvan orders the variables by their number.
pub type Var = u32;

/// The number of BDD variables that Sylvan can represent: a node stores its variable in 24 bits, so a larger number
/// would be truncated silently.
pub const MAX_BDD_VARS: Var = 1 << 24;

/// The number of BDD variables that [`Sylvan::add_bdd_vars`] handed out. Sylvan has one node table per process, so
/// the variables are numbered process wide: a BDD means the same in every handle. Reset when Sylvan stops, since no
/// BDD is alive then.
static BDD_VARS: AtomicU32 = AtomicU32::new(0);

/// Forgets the BDD variables, when Sylvan stops.
pub(crate) fn reset_bdd_vars() {
    BDD_VARS.store(0, Ordering::Relaxed);
}

/// Panics unless Sylvan can represent `var`, see [`MAX_BDD_VARS`].
fn check_var(var: Var) {
    assert!(
        var < MAX_BDD_VARS,
        "the BDD variable {var} does not fit in the 24 bits that Sylvan stores"
    );
}

/// Returns true iff `id` is `true` or `false`, which own no reference: Sylvan does not count them.
fn is_constant(id: ffi::BDD) -> bool {
    id == ffi::sylvan_true || id == ffi::sylvan_false
}

/// A Boolean function, as a protected node in the Sylvan table.
///
/// Sylvan uses complemented edges, so negation is constant time. Equal functions are equal nodes, so
/// [`PartialEq`] and [`Hash`] are constant time, as is [`Ord`], which orders by node and has no further meaning.
///
/// Cloning or dropping a `Bdd` that is not a constant blocks in the same way as an [`Ldd`](crate::Ldd), see there.
#[derive(Debug, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub struct Bdd {
    id: ffi::BDD,
}

/// Runs `f` on a Lace worker, and returns its result as a protected [`Bdd`].
fn run<F: FnOnce() -> ffi::BDD + Send>(f: F) -> Bdd {
    run_value(|| Bdd::new(f()))
}

impl Sylvan {
    /// Reserves `count` new BDD variables, numbered after all variables that were reserved before, by any handle.
    /// Returns `None` when they would not fit below [`MAX_BDD_VARS`].
    pub fn add_bdd_vars(&self, count: Var) -> Option<Range<Var>> {
        let start = BDD_VARS
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |start| {
                start.checked_add(count).filter(|&end| end <= MAX_BDD_VARS)
            })
            .ok()?;
        Some(start..start + count)
    }

    /// Returns the number of BDD variables that were reserved, see [`Sylvan::add_bdd_vars`].
    pub fn bdd_var_count(&self) -> Var {
        BDD_VARS.load(Ordering::Relaxed)
    }

    /// Returns the constant function `true`.
    pub fn bdd_true(&self) -> Bdd {
        Bdd::new(ffi::sylvan_true)
    }

    /// Returns the constant function `false`.
    pub fn bdd_false(&self) -> Bdd {
        Bdd::new(ffi::sylvan_false)
    }

    /// Returns the function that is true iff `var` is.
    ///
    /// # Panics
    ///
    /// Panics when `var` is not below [`MAX_BDD_VARS`].
    pub fn bdd_var(&self, var: Var) -> Bdd {
        check_var(var);
        // SAFETY: Creates a node; the result is protected inside the same task.
        run(|| unsafe { ffi::mtbdd_ithvar(var) })
    }

    /// Returns the function `if var then high else low`, applying the reduction rule. Every variable of
    /// `high` and `low` must be larger than `var`.
    ///
    /// # Panics
    ///
    /// Panics when `var` is not below [`MAX_BDD_VARS`], or not above the variables of the children.
    pub fn bdd_make_node(&self, var: Var, high: &Bdd, low: &Bdd) -> Bdd {
        check_var(var);
        for child in [high, low] {
            if let Some((child_var, _, _)) = child.node() {
                assert!(
                    var < child_var,
                    "the variable {var} must be above the variable {child_var} of a child"
                );
            }
        }
        // SAFETY: Both children are protected by `high` and `low`.
        run(|| unsafe { ffi::mtbdd_makenode(var, low.id, high.id) })
    }
}

impl Bdd {
    /// Protects `id`.
    ///
    /// Must be called on a Lace worker if `id` was just computed, see the crate documentation.
    fn new(id: ffi::BDD) -> Bdd {
        // A constant needs no reference, and so not the lock of `with_references`, which waits for the operations of
        // other threads.
        if !is_constant(id) {
            // SAFETY: `id` is a valid node, and `with_references` excludes garbage collection while the reference
            // table changes.
            with_references(|| unsafe { ffi::mtbdd_ref(id) });
        }
        Bdd { id }
    }

    /// Returns `¬self`.
    pub fn not(&self) -> Bdd {
        // SAFETY: Negation flips the complement mark of the edge, and does not allocate.
        Bdd::new(unsafe { ffi::sylvan_not(self.id) })
    }

    /// Returns `self ∧ other`.
    pub fn and(&self, other: &Bdd) -> Bdd {
        // SAFETY: Both operands are protected by `self` and `other`.
        run(|| unsafe { ffi::sylvan_and(self.id, other.id) })
    }

    /// Returns `self ∨ other`.
    pub fn or(&self, other: &Bdd) -> Bdd {
        // SAFETY: See `and`.
        run(|| unsafe { ffi::sylvan_or(self.id, other.id) })
    }

    /// Returns `self ⊕ other`.
    pub fn xor(&self, other: &Bdd) -> Bdd {
        // SAFETY: See `and`.
        run(|| unsafe { ffi::sylvan_xor(self.id, other.id) })
    }

    /// Returns `self ⟺ other`.
    pub fn equiv(&self, other: &Bdd) -> Bdd {
        // SAFETY: See `and`.
        run(|| unsafe { ffi::sylvan_equiv(self.id, other.id) })
    }

    /// Returns `self ⟹ other`.
    pub fn imp(&self, other: &Bdd) -> Bdd {
        // SAFETY: See `and`.
        run(|| unsafe { ffi::sylvan_imp(self.id, other.id) })
    }

    /// Returns `self ∧ ¬other`.
    pub fn diff(&self, other: &Bdd) -> Bdd {
        // SAFETY: See `and`.
        run(|| unsafe { ffi::sylvan_diff(self.id, other.id) })
    }

    /// Returns `self ∧ b ∧ c`. The intermediate `self ∧ b` is protected on the stack of the worker, which is
    /// cheaper than the reference table that a [`Bdd`] uses.
    pub fn and3(&self, b: &Bdd, c: &Bdd) -> Bdd {
        // SAFETY: All operands are protected, and the intermediate by the stack of the worker while it is used.
        run(|| unsafe {
            let ab = ffi::mtbdd_refs_push(ffi::sylvan_and(self.id, b.id));
            let result = ffi::sylvan_and(ab, c.id);
            ffi::mtbdd_refs_pop(1);
            result
        })
    }

    /// Returns `self ∧ (b ⟹ c)`, protecting the intermediate as [`Bdd::and3`] does.
    pub fn and_imp(&self, b: &Bdd, c: &Bdd) -> Bdd {
        // SAFETY: See `and3`. Negation does not allocate.
        run(|| unsafe {
            let b_and_not_c = ffi::mtbdd_refs_push(ffi::sylvan_diff(b.id, c.id));
            let result = ffi::sylvan_diff(self.id, b_and_not_c);
            ffi::mtbdd_refs_pop(1);
            result
        })
    }

    /// Returns true iff `self ∧ other` is satisfiable, without protecting the conjunction.
    pub fn intersects(&self, other: &Bdd) -> bool {
        // SAFETY: Both operands are protected; the result is only compared, never used as a node.
        run_value(|| unsafe { ffi::sylvan_and(self.id, other.id) } != ffi::sylvan_false)
    }

    /// Returns true iff `self ∧ ¬other` is unsatisfiable, without protecting the difference.
    pub fn is_subset(&self, other: &Bdd) -> bool {
        // SAFETY: See `intersects`.
        run_value(|| unsafe { ffi::sylvan_diff(self.id, other.id) } == ffi::sylvan_false)
    }

    /// Returns `if self then then_case else else_case`.
    pub fn ite(&self, then_case: &Bdd, else_case: &Bdd) -> Bdd {
        // SAFETY: All operands are protected.
        run(|| unsafe { ffi::sylvan_ite(self.id, then_case.id, else_case.id) })
    }

    /// Returns `∃ vars. self`, where `vars` is the conjunction of the quantified variables.
    pub fn exists(&self, vars: &Bdd) -> Bdd {
        // SAFETY: See `and`.
        run(|| unsafe { ffi::sylvan_exists(self.id, vars.id) })
    }

    /// Returns `∀ vars. self`, where `vars` is the conjunction of the quantified variables.
    pub fn forall(&self, vars: &Bdd) -> Bdd {
        // SAFETY: See `and`.
        run(|| unsafe { ffi::sylvan_forall(self.id, vars.id) })
    }

    /// Returns `∃ vars. self ∧ other`, where `vars` is the conjunction of the quantified variables.
    pub fn and_exists(&self, other: &Bdd, vars: &Bdd) -> Bdd {
        // SAFETY: All operands are protected.
        run(|| unsafe { ffi::sylvan_and_exists(self.id, other.id, vars.id) })
    }

    /// Returns `self[var ↦ replacement]` for every pair, substituted simultaneously.
    pub fn compose(&self, substitution: &[(Var, &Bdd)]) -> Bdd {
        for &(var, _) in substitution {
            check_var(var);
        }
        run(|| {
            // SAFETY: The map is protected while it is built and used, and the replacements by their handles.
            unsafe {
                let mut map = ffi::mtbdd_map_empty();
                ffi::mtbdd_refs_pushptr(&map);
                for (var, replacement) in substitution {
                    map = ffi::mtbdd_map_add(map, *var, replacement.id);
                }
                let result = ffi::sylvan_compose(self.id, map);
                ffi::mtbdd_refs_popptr(1);
                result
            }
        })
    }

    /// Returns true iff this is the constant `false`.
    pub fn is_false(&self) -> bool {
        self.id == ffi::sylvan_false
    }

    /// Returns true iff this is the constant `true`.
    pub fn is_true(&self) -> bool {
        self.id == ffi::sylvan_true
    }

    /// Returns the number of satisfying assignments over the variables in `vars`, the conjunction of
    /// variables that must contain the support. Exact up to 2^53.
    pub fn sat_count(&self, vars: &Bdd) -> f64 {
        // SAFETY: Both are protected.
        run_value(|| unsafe { ffi::sylvan_satcount(self.id, vars.id) })
    }

    /// Returns the number of nodes of the diagram.
    pub fn node_count(&self) -> usize {
        // A constant owns no reference, so it can outlive Sylvan, whose node table `mtbdd_nodecount` reads even for
        // a constant leaf. Sylvan counts the constant as one leaf.
        if is_constant(self.id) {
            return 1;
        }

        // SAFETY: Protected by `self`, which keeps Sylvan running. Counting creates no nodes, so it starts no garbage
        // collection, and it marks the visited nodes in a bitmap of this thread (`nodes_scratch`) instead of in the
        // nodes, so concurrent lookups in the node table and concurrent counts are unaffected.
        unsafe { ffi::mtbdd_nodecount(self.id) }
    }

    /// Returns the variable of the root node and the cofactors `self[var ↦ true]` and `self[var ↦ false]`,
    /// or `None` for a constant.
    pub fn node(&self) -> Option<(Var, Bdd, Bdd)> {
        if is_constant(self.id) {
            return None;
        }

        // SAFETY: The children of a protected node are alive, and `mtbdd_getlow` and `mtbdd_gethigh`
        // apply the complement mark of the edge; we reference them before returning.
        unsafe {
            Some((
                ffi::mtbdd_getvar(self.id),
                Bdd::new(ffi::mtbdd_gethigh(self.id)),
                Bdd::new(ffi::mtbdd_getlow(self.id)),
            ))
        }
    }
}

impl Clone for Bdd {
    fn clone(&self) -> Bdd {
        Bdd::new(self.id)
    }
}

impl Drop for Bdd {
    fn drop(&mut self) {
        if !is_constant(self.id) {
            // SAFETY: Every `Bdd` that is not a constant owns exactly one reference, and `with_references` excludes
            // garbage collection while the reference table changes.
            with_references(|| unsafe { ffi::mtbdd_deref(self.id) })
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::SylvanConfig;

    use super::*;

    fn sylvan() -> Sylvan {
        Sylvan::initialise(&SylvanConfig {
            workers: 2,
            memory_cap: 64 << 20,
            ..Default::default()
        })
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_bdd_operations() {
        let sylvan = sylvan();
        let (x, y) = (sylvan.bdd_var(0), sylvan.bdd_var(1));

        let both = x.and(&y);
        assert_eq!(both.sat_count(&both), 1.0);
        assert_eq!(x.or(&y).sat_count(&both), 3.0);
        assert_eq!(x.xor(&y), x.equiv(&y).not());
        assert_eq!(x.imp(&y), x.not().or(&y));
        assert_eq!(x.diff(&y), x.and(&y.not()));
        assert_eq!(x.ite(&y, &sylvan.bdd_false()), both);
        assert_eq!(both.exists(&y), x);
        assert!(x.forall(&x).is_false());
        assert_eq!(x.and_exists(&y, &x), y);
        assert_eq!(x.compose(&[(0, &y)]), y);
        assert!(x.and(&x.not()).is_false());
        assert!(x.or(&x.not()).is_true());
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_bdd_nodes() {
        let sylvan = sylvan();
        let (x, y) = (sylvan.bdd_var(0), sylvan.bdd_var(1));

        // The complemented edges are resolved in the node view.
        let f = x.and(&y.not());
        let (var, high, low) = f.node().expect("an inner node");
        assert_eq!(var, 0);
        assert_eq!(high, y.not());
        assert!(low.is_false());

        assert_eq!(sylvan.bdd_make_node(0, &high, &low), f);
        assert_eq!(sylvan.bdd_make_node(0, &y, &y), y, "the reduction rule applies");
        assert!(sylvan.bdd_true().node().is_none());
    }
}
