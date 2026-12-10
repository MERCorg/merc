use std::collections::HashSet;
use std::fmt;

use merc_io::LargeFormatter;
use merc_utilities::MercError;
use oxidd::BooleanFunction;
use oxidd::Edge;
use oxidd::Function;
use oxidd::InnerNode;
use oxidd::LevelNo;
use oxidd::Manager;
use oxidd::VarNo;
use oxidd::bdd::BDDFunction;
use oxidd::ldd::LDDFunction;
use oxidd::util::OutOfMemory;
use oxidd::util::Ref;
use oxidd::util::SatCountCache as OxiddSatCountCache;
use oxidd_core::function::OwnEdgeOfFunc;
use oxidd_core::util::num::F64;
use rustc_hash::FxBuildHasher;
use rustc_hash::FxHashMap;

use crate::BddBackend;
use crate::BddOps;

/// Result of [`approx_satcount`] and [`ldd_len`], either an exact integer count or an f64 approximation.
///
/// The underlying [`BooleanFunction::sat_count`] initializes its accumulator to
/// `2^vars`, so a u64 accumulator overflows once `vars >= 64` regardless of the
/// actual count.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum SatCount {
    Exact(u128),
    Approximate(f64),
}

impl SatCount {
    /// The count converted to f64, lossy for [`SatCount::Exact`] values above `2^53`.
    pub fn as_f64(&self) -> f64 {
        match self {
            SatCount::Exact(n) => *n as f64,
            SatCount::Approximate(x) => *x,
        }
    }

    /// The exact count, or `None` if only an f64 approximation is available.
    pub fn exact(&self) -> Option<u128> {
        match self {
            SatCount::Exact(n) => Some(*n),
            SatCount::Approximate(_) => None,
        }
    }
}

impl fmt::Display for SatCount {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SatCount::Exact(n) => write!(f, "{}", LargeFormatter(*n)),
            SatCount::Approximate(x) => write!(f, "~{:e}", x),
        }
    }
}

/// Reusable cache for [`approx_satcount`], holding both the exact (`u64`) and the
/// approximate (`f64`) sub-caches so the same instance can serve calls with
/// any number of variables.
#[derive(Default)]
pub struct SatCountCache {
    exact: OxiddSatCountCache<u64, FxBuildHasher>,
    approximate: OxiddSatCountCache<F64, FxBuildHasher>,
}

impl SatCountCache {
    /// Create an empty cache.
    pub fn new() -> Self {
        Self::default()
    }
}

/// Counts the number of satisfying assignments of `bdd` over `vars` variables.
///
/// Returns an exact [`SatCount::Exact`] when `vars < 64`, and falls back to
/// [`SatCount::Approximate`] otherwise (see [`SatCount`] for the reason).
pub fn approx_satcount(bdd: &BDDFunction, vars: VarNo, cache: &mut SatCountCache) -> SatCount {
    if vars < 64 {
        SatCount::Exact(bdd.sat_count::<u64, FxBuildHasher>(vars, &mut cache.exact).into())
    } else {
        SatCount::Approximate(bdd.sat_count::<F64, FxBuildHasher>(vars, &mut cache.approximate).0)
    }
}

/// Reusable cache for [`ldd_len`], the counterpart of [`SatCountCache`] for LDDs. Its entries
/// belong to the LDD manager of the counted sets, so it must not be shared with another manager.
#[derive(Default)]
pub struct LddLenCache {
    exact: OxiddSatCountCache<u128, FxBuildHasher>,
    approximate: OxiddSatCountCache<F64, FxBuildHasher>,
}

impl LddLenCache {
    /// Create an empty cache.
    pub fn new() -> Self {
        Self::default()
    }
}

/// Counts the number of vectors in `ldd`.
///
/// Returns [`SatCount::Exact`] as long as the count comfortably fits in a `u128`, and falls back
/// to [`SatCount::Approximate`] otherwise. Counting in `u128` directly would silently wrap in a
/// release build, so the count is first computed in `f64`, which cannot overflow, and the exact
/// count is only computed if the approximation shows that it fits.
pub fn ldd_len(ldd: &LDDFunction, cache: &mut LddLenCache) -> SatCount {
    // Powers of two up to `2^100` are exactly representable, and an approximation below it
    // leaves plenty of room for the rounding error of the `f64` accumulation.
    const EXACT_LIMIT: f64 = (1u128 << 100) as f64;

    let approximate = ldd.len::<F64, FxBuildHasher>(&mut cache.approximate).0;
    if approximate < EXACT_LIMIT {
        SatCount::Exact(ldd.len::<u128, FxBuildHasher>(&mut cache.exact))
    } else {
        SatCount::Approximate(approximate)
    }
}

/// Computes the support (set of variables) of the given BDD function.
///
/// # Details
///
/// The `support` is the variables on which the `BDD` is defined, and other
/// variables are irrelevant or don't care, formally:
///
/// > support(f) = { x_i | exists x_0, ..., x_{i-1}, x_{i+1}, ..., x_n : f(x_0, ..., x_{i-1}, true, x_{i+1}, ..., x_n) != f(x_0, ..., x_{i-1}, false, x_{i+1}, ..., x_n) }
///
/// The result is sorted in increasing variable number. A function that belongs to no larger structure has no
/// other list of its variables, and [`FormatConfigSet`](crate::FormatConfigSet) prints one column per variable in
/// the order given, so sorting makes that output independent of the iteration order of the internal set: the same
/// function prints the same, between runs and between backends, which keeps logs and test output comparable.
pub fn support<O: BddOps + ?Sized>(ops: &O, function: &O::Bdd) -> Vec<VarNo> {
    let mut result = HashSet::new();
    let mut visited = HashSet::new();
    let mut stack = vec![function.clone()];
    while let Some(function) = stack.pop() {
        if let Some((level, high, low)) = ops.cofactors(&function)
            && visited.insert(function)
        {
            result.insert(ops.level_to_var(level));
            stack.push(high);
            stack.push(low);
        }
    }

    let mut result: Vec<VarNo> = result.into_iter().collect();
    result.sort_unstable();
    result
}

pub type Substitution = [(VarNo, VarNo)];

/// Translates the variable pairs of `substitution` to level pairs, sorted ascendingly.
fn substitution_levels<O: BddOps + ?Sized>(ops: &O, substitution: &Substitution) -> Vec<(LevelNo, LevelNo)> {
    let mut levels: Vec<(LevelNo, LevelNo)> = substitution
        .iter()
        .map(|(from, to)| (ops.var_to_level(*from), ops.var_to_level(*to)))
        .collect();
    levels.sort_unstable();
    levels
}

/// Specialized substitution function for variables renaming that only works
/// when the target variable is on the level directly below the renamed
/// variable.
///
/// # Details
///
/// In general substitution is defined as follows,
///
/// > f[x <- g] = (!g ∧ f[x <- false]) ∨ (g ∧ f[x <- true])
///
/// but its computation can be fairly expensive. Restricting the substitution to
/// only renaming variables from 'x' to the variable directly below allows for a
/// more efficient implementation, as follows:
///
/// > `f[x <- x+1] = (!x+1 ∧ f[x <- false]) ∨ (x+1 ∧ f[x <- true])`
/// > `            = make_node(x+1, f[x <- true][x+1 <- true], f[x <- false][x+1 <- false])`
///
/// where `x+1` denotes the level below `x`. The variable pairs are translated
/// to level pairs internally, so the renaming remains correct after the
/// variable order has been changed, as long as each target variable is directly
/// below the renamed variable in the current order.
pub fn variable_rename<B: BddBackend>(
    backend: &B,
    function: &B::Bdd,
    substitution: &Substitution,
) -> Result<B::Bdd, MercError> {
    backend.with_bdd_ops(|ops| variable_rename_with(ops, function, substitution))
}

/// [variable_rename] with operations that were already acquired, see [`BddBackend::with_bdd_ops`].
pub fn variable_rename_with<O: BddOps + ?Sized>(
    ops: &O,
    function: &O::Bdd,
    substitution: &Substitution,
) -> Result<O::Bdd, MercError> {
    let levels = substitution_levels(ops, substitution);

    // Every substitution must be to the level directly below.
    for (from, to) in &levels {
        debug_assert!(from + 1 == *to, "Variable renaming must be to the level directly below");
    }

    variable_rename_rec(ops, &mut FxHashMap::default(), function, &levels)
}

/// Implementation of [variable_rename]. The `substitution` contains pairs of
/// *levels* (not variable numbers), sorted ascendingly.
///
/// # Cache key
///
/// The cache is keyed only on the BDD node (not on the substitution slice)
/// because `from < to`: as we traverse top-down, any node at level `L` has
/// already consumed all entries with `from < L`, either at the matching
/// `from`-level node or via the `level > from` branch.  The remaining
/// substitution suffix is therefore uniquely determined by the node's level
/// alone, so two paths to the same node always arrive with the same slice.
fn variable_rename_rec<O: BddOps + ?Sized>(
    ops: &O,
    cache: &mut FxHashMap<O::Bdd, O::Bdd>,
    function: &O::Bdd,
    substitution: &[(LevelNo, LevelNo)],
) -> Result<O::Bdd, MercError> {
    let Some((level, high, low)) = ops.cofactors(function) else {
        return Ok(function.clone());
    };

    if let Some(cached) = cache.get(function) {
        return Ok(cached.clone());
    }

    let Some(&(from, to)) = substitution.first() else {
        // No variables to substitute, so remains identity.
        return Ok(function.clone());
    };

    let result = if level == from {
        // Rename variable from 'from' to 'to'.
        let high = variable_rename_rec(ops, cache, &high, &substitution[1..])?;
        let low = variable_rename_rec(ops, cache, &low, &substitution[1..])?;

        // This is f[x <- true][x+1 <- true] and f[x <- false][x+1 <- false].
        let high_high = match ops.cofactors(&high) {
            Some((level, high_high, _)) if level == to => high_high,
            _ => high,
        };
        let low_low = match ops.cofactors(&low) {
            Some((level, _, low_low)) if level == to => low_low,
            _ => low,
        };

        ops.make_node_at(to, &high_high, &low_low)?
    } else if level > from {
        // We are past the substitution point, so just continue.
        variable_rename_rec(ops, cache, function, &substitution[1..])?
    } else {
        // level < from, in this case we keep the variable as is.
        let high = variable_rename_rec(ops, cache, &high, substitution)?;
        let low = variable_rename_rec(ops, cache, &low, substitution)?;
        ops.make_node_at(level, &high, &low)?
    };

    cache.insert(function.clone(), result.clone());
    Ok(result)
}

/// Specialized substitution function for variables renaming that only works
/// when the target variable is on the level directly above the renamed
/// variable, similar to [variable_rename].
///
/// # Details
///
/// We can derive the following:
///
/// > `f[x+1 <- x] = (!x ∧ f[x+1 <- false]) ∨ (x ∧ f[x+1 <- true])`
/// > `            = make_node(x, f[x+1 <- true][x <- true] , f[x+1 <- false][x <- false])`
///
/// where `x+1` denotes the level below `x`. The variable pairs are translated
/// to level pairs internally, as in [variable_rename].
pub fn variable_rename_reverse<B: BddBackend>(
    backend: &B,
    function: &B::Bdd,
    substitution: &Substitution,
) -> Result<B::Bdd, MercError> {
    backend.with_bdd_ops(|ops| variable_rename_reverse_with(ops, function, substitution))
}

/// [variable_rename_reverse] with operations that were already acquired, see [`BddBackend::with_bdd_ops`].
pub fn variable_rename_reverse_with<O: BddOps + ?Sized>(
    ops: &O,
    function: &O::Bdd,
    substitution: &Substitution,
) -> Result<O::Bdd, MercError> {
    let levels = substitution_levels(ops, substitution);

    // Every substitution must be to the level directly above.
    for (from, to) in &levels {
        debug_assert!(*from == to + 1, "Variable renaming must be to the level directly above");
    }

    variable_rename_reverse_rec(ops, &mut FxHashMap::default(), function, &levels)
}

/// Implementation of [variable_rename_reverse]. The `substitution` contains
/// pairs of *levels* (not variable numbers), sorted ascendingly.
///
/// # Cache key
///
/// The cache is keyed on the node *and* the length of the remaining substitution, because `to < from`: the
/// `to`-level appears above the `from`-level in the BDD.  A node at level `> from` can be reached
/// via two distinct paths:
///
/// 1. Through a `to`-level node, which consumes the entry and passes
///    `substitution[1..]` to its cofactors.
/// 2. Directly from an ancestor above `to` that skips the `to`-level (because
///    the function doesn't depend on that variable along that path), which
///    preserves the full slice.
///
/// The same BDD node can therefore be visited with different substitution
/// suffixes, so the suffix must be part of the cache key to avoid returning a
/// stale result.
fn variable_rename_reverse_rec<O: BddOps + ?Sized>(
    ops: &O,
    cache: &mut FxHashMap<(O::Bdd, usize), O::Bdd>,
    function: &O::Bdd,
    substitution: &[(LevelNo, LevelNo)],
) -> Result<O::Bdd, MercError> {
    let Some((level, high, low)) = ops.cofactors(function) else {
        return Ok(function.clone());
    };

    let key = (function.clone(), substitution.len());
    if let Some(cached) = cache.get(&key) {
        return Ok(cached.clone());
    }

    let Some(&(from, to)) = substitution.first() else {
        // No variables to substitute, identity.
        return Ok(function.clone());
    };

    let result = if level == to {
        // Build node at level `to` using cofactors of `from` where present.
        let high = variable_rename_reverse_rec(ops, cache, &high, &substitution[1..])?;
        let low = variable_rename_reverse_rec(ops, cache, &low, &substitution[1..])?;

        let high_high = match ops.cofactors(&high) {
            Some((level, high_high, _)) if level == from => high_high,
            _ => high,
        };
        let low_low = match ops.cofactors(&low) {
            Some((level, _, low_low)) if level == from => low_low,
            _ => low,
        };

        ops.make_node_at(to, &high_high, &low_low)?
    } else if level == from {
        // `x+1` appears: rename this node to level `to`.
        let high = variable_rename_reverse_rec(ops, cache, &high, &substitution[1..])?;
        let low = variable_rename_reverse_rec(ops, cache, &low, &substitution[1..])?;
        ops.make_node_at(to, &high, &low)?
    } else if level > from {
        // Past both `to` and `from`, drop this substitution.
        variable_rename_reverse_rec(ops, cache, function, &substitution[1..])?
    } else {
        // Recurse normally, keeping the substitution.
        let high = variable_rename_reverse_rec(ops, cache, &high, substitution)?;
        let low = variable_rename_reverse_rec(ops, cache, &low, substitution)?;
        ops.make_node_at(level, &high, &low)?
    };

    cache.insert(key, result.clone());
    Ok(result)
}

/// Collect the two children (high, low) of a binary node
#[inline]
#[must_use]
pub(crate) fn collect_children<E: Edge, N: InnerNode<E>>(node: &N) -> (Ref<'_, E>, Ref<'_, E>) {
    debug_assert_eq!(N::ARITY, 2);
    let mut it = node.children();
    let f_then = it.next().expect("A binary node has a then child");
    let f_else = it.next().expect("A binary node has an else child");
    debug_assert!(it.next().is_none());
    (f_then, f_else)
}

/// Apply the reduction rules, creating a node in `manager` if necessary
#[inline(always)]
pub(crate) fn reduce<'id>(
    manager: &<BDDFunction as Function>::Manager<'id>,
    level: LevelNo,
    t: OwnEdgeOfFunc<'id, BDDFunction>,
    e: OwnEdgeOfFunc<'id, BDDFunction>,
) -> Result<OwnEdgeOfFunc<'id, BDDFunction>, OutOfMemory> {
    // We do not use `DiagramRules::reduce()` here, as the iterator is
    // apparently not fully optimized away.
    if t == e {
        manager.drop_edge(e);
        return Ok(t);
    }
    oxidd_core::LevelView::get_or_insert(
        &mut manager.level(level),
        <<BDDFunction as Function>::Manager<'id> as Manager>::InnerNode::new(level, [t, e], ()),
    )
}

#[cfg(test)]
mod tests {
    use merc_utilities::random_test;

    use oxidd::VarNo;

    use crate::BddBackend;
    use crate::FormatConfigSet;
    use crate::LddBackend;
    use crate::ldd_bdd_backend_tests;
    use crate::random_bdd;
    use crate::support;
    use crate::variable_rename;
    use crate::variable_rename_reverse;

    ldd_bdd_backend_tests!(
        test_bdd_variable_rename => check_bdd_variable_rename,
        test_random_bdd_support => check_random_bdd_support,
        test_random_bdd_renaming => check_random_bdd_renaming,
        test_random_bdd_renaming_reverse => check_random_bdd_renaming_reverse,
    );

    /// Returns a backend with `count` variables, their numbers and their functions.
    fn with_vars<B: BddBackend>(new_bdd_backend: fn() -> B, count: usize) -> (B, Vec<VarNo>, Vec<B::Bdd>) {
        let backend = new_bdd_backend();
        let numbers: Vec<VarNo> = backend
            .add_vars((0..count).map(|i| format!("x{i}")).collect())
            .unwrap()
            .collect();
        let vars = numbers.iter().map(|&var| backend.var(var).unwrap()).collect();
        (backend, numbers, vars)
    }

    fn check_bdd_variable_rename<L: LddBackend, B: BddBackend>(_ldd: &L, new_bdd_backend: fn() -> B) {
        let (backend, n, vars) = with_vars(new_bdd_backend, 3);

        let res = backend.or(&backend.and(&vars[0], &vars[1]).unwrap(), &vars[2]).unwrap();
        let subst = variable_rename(&backend, &res, &[(n[0], n[1]), (n[1], n[2])]).unwrap();
        assert!(!backend.is_false(&subst));
    }

    fn check_random_bdd_support<L: LddBackend, B: BddBackend>(_ldd: &L, new_bdd_backend: fn() -> B) {
        random_test(25, |rng| {
            let (backend, n, vars) = with_vars(new_bdd_backend, 4);

            let function = random_bdd(&backend, rng, &vars, 8).unwrap();
            let support = support(&backend, &function);

            // A variable is in the support iff the function depends on it.
            for (var, function_var) in n.iter().zip(&vars) {
                let positive = backend.restrict(&function, function_var).unwrap();
                let negative = backend
                    .restrict(&function, &backend.not(function_var).unwrap())
                    .unwrap();
                assert_eq!(support.contains(var), positive != negative, "variable {var}");
            }
        });
    }

    fn check_random_bdd_renaming<L: LddBackend, B: BddBackend>(_ldd: &L, new_bdd_backend: fn() -> B) {
        random_test(25, |rng| {
            let (backend, n, vars) = with_vars(new_bdd_backend, 4);

            let function = random_bdd(&backend, rng, &vars, 8).unwrap();
            println!("input: {}", FormatConfigSet::new(&backend, &function, &n));

            let expected = backend
                .substitute(&function, &[n[0], n[2]], &[vars[1].clone(), vars[3].clone()])
                .unwrap();
            let renamed = variable_rename(&backend, &function, &[(n[0], n[1]), (n[2], n[3])]).unwrap();

            println!("expected: {}", FormatConfigSet::new(&backend, &expected, &n));
            println!("result: {}", FormatConfigSet::new(&backend, &renamed, &n));

            assert!(expected == renamed, "Renaming did not match expected substitution");
        });
    }

    fn check_random_bdd_renaming_reverse<L: LddBackend, B: BddBackend>(_ldd: &L, new_bdd_backend: fn() -> B) {
        random_test(25, |rng| {
            let (backend, n, vars) = with_vars(new_bdd_backend, 4);

            let function = random_bdd(&backend, rng, &vars, 8).unwrap();
            println!("input: {}", FormatConfigSet::new(&backend, &function, &n));

            let expected = backend
                .substitute(&function, &[n[1], n[3]], &[vars[0].clone(), vars[2].clone()])
                .unwrap();
            let renamed = variable_rename_reverse(&backend, &function, &[(n[1], n[0]), (n[3], n[2])]).unwrap();

            println!("expected: {}", FormatConfigSet::new(&backend, &expected, &n));
            println!("renamed: {}", FormatConfigSet::new(&backend, &renamed, &n));

            assert!(
                expected == renamed,
                "Renaming with reverse did not match expected substitution"
            );
        });
    }
}
