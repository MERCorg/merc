use std::collections::HashMap;

use ahash::AHashSet;
use merc_data::DataVariable;
use merc_data::collect_variables;
use merc_utilities::optimized_and;
use merc_utilities::optimized_implies;
use merc_utilities::optimized_not;
use merc_utilities::optimized_or;

use crate::Pbes;
use crate::PbesExpression;
use crate::PbesExpressionRef;
use crate::PbesFold;
use crate::PropositionalVariableInstantiationRef;
use crate::fold_pbes_expr;

/// Applies [simplify] to the right-hand side of every equation of `pbes`.
///
/// # Preconditions
///
/// - `pbes` is well typed, see [Pbes::check_well_typed]. This is only checked in debug builds.
/// - Every sort of a quantified variable is non-empty; see [simplify].
pub fn simplify_pbes(pbes: &Pbes) -> Pbes {
    debug_assert_eq!(pbes.check_well_typed(), Ok(()), "the PBES is not well typed");
    let mut cache = HashMap::new();
    pbes.map_formulas(|formula| simplify(&formula.copy(), &mut cache))
}

/// Simplifies `expr` bottom-up:
///
/// - The constants `true` and `false` are absorbed by `!`, `&&`, `||` and `=>`.
/// - A quantified variable that does not occur in the body is removed, and a quantifier without
///   variables is replaced by its body. In particular a quantifier over a closed body, such as a
///   constant, is removed.
///
/// Quantifiers are not moved, see [quantifiers_inside](crate::quantifiers_inside) for that. Two data operands of `&&` or `||` are not merged into a single data expression.
///
/// Whether a variable occurs is decided conservatively: an occurrence that is bound by a nested
/// quantifier or data binder counts as well, which can only keep a variable that could have been
/// removed.
///
/// `cache` memoises the result for every subexpression, so it can be shared between calls.
///
/// # Preconditions
///
/// Every sort of a quantified variable is non-empty: `exists v . a` is only equivalent to `a`
/// when `v` has a value.
pub fn simplify(expr: &PbesExpressionRef<'_>, cache: &mut HashMap<PbesExpression, PbesExpression>) -> PbesExpression {
    replace_instantiations(expr, cache, |_| None)
}

/// Replaces every instantiation in `expr` for which `replace` returns an expression by that
/// expression, and simplifies the result as [simplify] does.
///
/// `cache` memoises the result for every subexpression, and must only be shared between calls
/// whose `replace` agree.
///
/// # Preconditions
///
/// Every sort of a quantified variable is non-empty; see [simplify].
pub fn replace_instantiations<F>(
    expr: &PbesExpressionRef<'_>,
    cache: &mut HashMap<PbesExpression, PbesExpression>,
    mut replace: F,
) -> PbesExpression
where
    F: FnMut(&PropositionalVariableInstantiationRef<'_>) -> Option<PbesExpression>,
{
    fold_pbes_expr(expr, cache, |expr, node| match node {
        PbesFold::Instantiation(instantiation) => replace(&instantiation).unwrap_or_else(|| expr.protect()),
        PbesFold::Not(body) => optimized_not(body),
        PbesFold::And(lhs, rhs) => optimized_and(lhs, rhs),
        PbesFold::Or(lhs, rhs) => optimized_or(lhs, rhs),
        PbesFold::Imp(lhs, rhs) => optimized_implies(lhs, rhs),
        PbesFold::Forall(variables, body) => {
            let variables = occurring(&variables.to_vec(), &body);
            if variables.is_empty() {
                body
            } else {
                PbesExpression::forall(&variables, &body)
            }
        }
        PbesFold::Exists(variables, body) => {
            let variables = occurring(&variables.to_vec(), &body);
            if variables.is_empty() {
                body
            } else {
                PbesExpression::exists(&variables, &body)
            }
        }
        PbesFold::True | PbesFold::False | PbesFold::Data(_) => expr.protect(),
    })
}

/// The `variables` that occur in `expr`, in their original order. See [simplify] for
/// what counts as an occurrence.
pub(super) fn occurring(variables: &[DataVariable], expr: &PbesExpression) -> Vec<DataVariable> {
    let mut occurring = AHashSet::new();
    // Occurrences under a nested quantifier that binds the same variable count as well, which is
    // conservative; see [simplify].
    fold_pbes_expr(&expr.copy(), &mut HashMap::new(), |_, node| match node {
        PbesFold::Data(data) => collect_variables(&data, &mut occurring),
        PbesFold::Instantiation(instantiation) => {
            for argument in instantiation.arguments().iter() {
                collect_variables(&argument, &mut occurring);
            }
        }
        _ => {}
    });

    variables
        .iter()
        .filter(|variable| occurring.contains(*variable))
        .cloned()
        .collect()
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use merc_data::DataExpression;
    use merc_data::DataFunctionSymbol;
    use merc_data::DataVariable;
    use merc_data::SortExpression;

    use crate::PbesExpression;
    use crate::PropositionalVariableInstantiation;

    use super::simplify;

    fn variable(name: &str) -> DataVariable {
        DataVariable::with_sort(name, SortExpression::nat().copy())
    }

    fn x(arguments: &[DataVariable]) -> PbesExpression {
        let arguments: Vec<DataExpression> = arguments.iter().cloned().map(DataExpression::from).collect();
        PropositionalVariableInstantiation::new("X", &arguments).into()
    }

    #[test]
    fn test_removes_unused_variables() {
        let (n, m) = (variable("n"), variable("m"));
        let expr = PbesExpression::exists(&[n.clone(), m], &x(std::slice::from_ref(&n)));
        assert_eq!(
            simplify(&expr.copy(), &mut HashMap::new()),
            PbesExpression::exists(std::slice::from_ref(&n), &x(std::slice::from_ref(&n)))
        );

        let expr = PbesExpression::forall(&[variable("m")], &x(&[]));
        assert_eq!(simplify(&expr.copy(), &mut HashMap::new()), x(&[]));
    }

    /// A quantifier over a closed body that is not a constant is removed.
    #[test]
    fn test_removes_quantifier_over_closed_body() {
        let b: PbesExpression =
            DataExpression::from(DataFunctionSymbol::with_sort("b", SortExpression::bool().copy())).into();
        let body = PbesExpression::and(&b, &x(&[]));
        let expr = PbesExpression::exists(&[variable("n")], &body);
        assert_eq!(simplify(&expr.copy(), &mut HashMap::new()), body);
    }
}
