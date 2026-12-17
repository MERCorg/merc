use std::collections::HashMap;

use merc_data::DataVariable;
use merc_syntax::Quantifier;
use merc_utilities::optimized_conjunction;
use merc_utilities::optimized_disjunction;
use merc_utilities::optimized_implies;
use merc_utilities::optimized_not;
use merc_utilities::unique_chain_operands;

use crate::Pbes;
use crate::PbesConnective;
use crate::PbesExpression;
use crate::PbesExpressionRef;
use crate::PbesFold;
use crate::PbesKind;
use crate::fold_pbes_expr_in_context;
use crate::transformations::simplify::occurring;

/// Moves the quantifiers of every equation of `pbes` inwards, so that each one ranges over as few
/// operands as possible, next to the data operands that restrict its variables:
///
/// - Nested quantifiers of the same kind are merged: `exists n . exists m . φ` becomes
///   `exists n, m . φ`. A variable that the inner quantifier binds again is dropped from the outer
///   one.
/// - `exists v . φ || ψ` becomes `(exists v . φ) || (exists v . ψ)`, and dually `forall` is
///   distributed over `&&`. A quantifier over such a body has no data operand that restricts its
///   variables, while the quantifiers over the operands can have one.
/// - `exists v . φ && ψ` becomes `φ && exists v . ψ` when `φ` does not use any of `v`, and dually
///   for `forall` over `||`.
/// - Variables that do not occur in the body are removed, as [simplify](crate::simplify) does.
///
/// The operands that use *some* of the variables stay together, also when they do not use all of
/// them. The transformation of the same name in mCRL2 splits such a quantifier further:
/// `exists n, m . φ(n) && ψ(n, m)` becomes `exists n . φ(n) && exists m . ψ(n, m)`. That hides from
/// `n` that `ψ` restricts it, so enumerating `n` can become infinite.
///
/// # Preconditions
///
/// - `pbes` is well typed, see [Pbes::check_well_typed]. This is only checked in debug builds.
/// - Every sort of a quantified variable is non-empty; see [simplify](crate::simplify).
///
/// # Postconditions
///
/// The result has the same solution as `pbes`, none of the rules above applies to it, and when
/// `pbes` is simplified, then so is the result.
pub fn quantifiers_inside(pbes: &Pbes) -> Pbes {
    debug_assert_eq!(pbes.check_well_typed(), Ok(()), "the PBES is not well typed");
    let mut cache = HashMap::new();
    pbes.map_formulas(|formula| push_inside(formula, &mut cache))
}

/// Quantified variables that still have to be placed around an expression.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Binder {
    quantifier: Quantifier,
    variables: Vec<DataVariable>,
}

impl Binder {
    /// Returns whether `expr` uses one of the variables.
    fn is_used_in(&self, expr: &PbesExpression) -> bool {
        !occurring(&self.variables, expr).is_empty()
    }

    /// The connective of the operands that can restrict the variables, such as `exists v . g && φ`.
    /// The quantifier distributes over the other connective.
    fn guard_connective(&self) -> PbesConnective {
        match self.quantifier {
            Quantifier::Exists => PbesConnective::And,
            Quantifier::Forall => PbesConnective::Or,
        }
    }

    /// Returns whether the binder moves past `connective`, to the operands that use its variables.
    fn moves_past(&self, connective: PbesConnective, lhs: &PbesExpressionRef<'_>, rhs: &PbesExpressionRef<'_>) -> bool {
        connective != self.guard_connective() || self.is_used_in(&lhs.protect()) != self.is_used_in(&rhs.protect())
    }

    /// Places the binder around `body`, except for the operands of `body` that do not use it.
    fn place(mut self, body: PbesExpression) -> PbesExpression {
        self.variables = occurring(&self.variables, &body);
        if self.variables.is_empty() {
            return body;
        }

        let connective = self.guard_connective();
        let (inside, mut operands): (Vec<_>, Vec<_>) = unique_chain_operands(body.copy(), connective)
            .into_iter()
            .map(|operand| operand.protect())
            .partition(|operand| self.is_used_in(operand));
        operands.push(self.quantify(&combine(connective, inside)));
        combine(connective, operands)
    }

    /// Returns the quantifier over `body`.
    fn quantify(&self, body: &PbesExpression) -> PbesExpression {
        match self.quantifier {
            Quantifier::Exists => PbesExpression::exists(&self.variables, body),
            Quantifier::Forall => PbesExpression::forall(&self.variables, body),
        }
    }
}

/// Applies the rules of [quantifiers_inside] to `expr`, until none applies.
///
/// `cache` memoises the result of a single pass for every subexpression and binder, so it can be
/// shared between calls.
fn push_inside(
    expr: &PbesExpression,
    cache: &mut HashMap<(PbesExpression, Option<Binder>), PbesExpression>,
) -> PbesExpression {
    let mut expr = expr.clone();
    loop {
        // The context is the binder that has to be placed around the subexpression. Carrying it
        // downwards merges a quantifier with one directly below it, before the operands of the
        // inner one are moved out. Otherwise `exists n . exists m . Y(n) && g(n, m)` would become
        // `exists n . Y(n) && exists m . g(n, m)`, which hides from `n` that `g` restricts it.
        let result = fold_pbes_expr_in_context(&expr.copy(), None, cache, enter, |expr, node, binder| {
            let (body, is_placed) = match node {
                PbesFold::Exists(_, body) => (body, is_merged(&binder, Quantifier::Exists)),
                PbesFold::Forall(_, body) => (body, is_merged(&binder, Quantifier::Forall)),
                PbesFold::And(lhs, rhs) => (join(PbesConnective::And, lhs, rhs), is_moved(&binder, expr)),
                PbesFold::Or(lhs, rhs) => (join(PbesConnective::Or, lhs, rhs), is_moved(&binder, expr)),
                PbesFold::Not(body) => (optimized_not(body), false),
                PbesFold::Imp(lhs, rhs) => (optimized_implies(lhs, rhs), false),
                PbesFold::True | PbesFold::False | PbesFold::Data(_) | PbesFold::Instantiation(_) => {
                    (expr.protect(), false)
                }
            };
            match binder {
                Some(binder) if !is_placed => binder.place(body),
                _ => body,
            }
        });

        // Placing a binder can make a rule applicable that was not before: the body of
        // `exists n . forall m . (X(n) || Y(n))` only becomes a disjunction once `m` is removed.
        if result == expr {
            return result;
        }
        expr = result;
    }
}

/// The binder to place around the operands of a node of shape `kind`, given the one to place around
/// the node itself. The variables of a quantifier are always passed on to its body.
fn enter(kind: &PbesKind<'_>, binder: Option<Binder>) -> Option<Binder> {
    let (quantifier, variables) = match kind {
        PbesKind::Exists(variables, _) => (Quantifier::Exists, variables.to_vec()),
        PbesKind::Forall(variables, _) => (Quantifier::Forall, variables.to_vec()),
        PbesKind::And(lhs, rhs) => return binder.filter(|binder| binder.moves_past(PbesConnective::And, lhs, rhs)),
        PbesKind::Or(lhs, rhs) => return binder.filter(|binder| binder.moves_past(PbesConnective::Or, lhs, rhs)),
        _ => return None,
    };

    // Merge the two quantifiers; the inner one binds the variables that both have.
    let mut merged = match binder {
        Some(binder) if binder.quantifier == quantifier => binder.variables,
        _ => Vec::new(),
    };
    merged.retain(|variable| !variables.contains(variable));
    merged.extend(variables);
    Some(Binder {
        quantifier,
        variables: merged,
    })
}

/// Returns whether [enter] merges `binder` with a `quantifier` below it.
fn is_merged(binder: &Option<Binder>, quantifier: Quantifier) -> bool {
    binder.as_ref().is_some_and(|binder| binder.quantifier == quantifier)
}

/// Returns whether [enter] passes `binder` on to the operands of the conjunction or disjunction
/// `expr`.
fn is_moved(binder: &Option<Binder>, expr: &PbesExpressionRef<'_>) -> bool {
    binder.is_some() && enter(&expr.kind(), binder.clone()).is_some()
}

/// Returns `lhs` and `rhs` combined with `connective`, as a single chain without duplicates. The
/// result then does not depend on how the operands were nested.
fn join(connective: PbesConnective, lhs: PbesExpression, rhs: PbesExpression) -> PbesExpression {
    let nested = combine(connective, [lhs, rhs]);
    let operands = unique_chain_operands(nested.copy(), connective);
    combine(connective, operands.iter().map(|operand| operand.protect()))
}

/// Returns `operands` combined with `connective`.
fn combine<I>(connective: PbesConnective, operands: I) -> PbesExpression
where
    I: IntoIterator<Item = PbesExpression>,
{
    match connective {
        PbesConnective::And => optimized_conjunction(operands),
        PbesConnective::Or => optimized_disjunction(operands),
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use merc_data::DataExpression;
    use merc_data::DataVariable;
    use merc_data::SortExpression;

    use crate::PbesExpression;
    use crate::PropositionalVariableInstantiation;

    use super::push_inside;

    fn variable(name: &str) -> DataVariable {
        DataVariable::with_sort(name, SortExpression::nat().copy())
    }

    fn x(arguments: &[DataVariable]) -> PbesExpression {
        let arguments: Vec<DataExpression> = arguments.iter().cloned().map(DataExpression::from).collect();
        PropositionalVariableInstantiation::new("X", &arguments).into()
    }

    fn y(arguments: &[DataVariable]) -> PbesExpression {
        let arguments: Vec<DataExpression> = arguments.iter().cloned().map(DataExpression::from).collect();
        PropositionalVariableInstantiation::new("Y", &arguments).into()
    }

    #[test]
    fn test_moves_operands_out() {
        let n = variable("n");
        let n_ = std::slice::from_ref(&n);

        // exists n . X && Y(n) becomes X && exists n . Y(n).
        let expr = PbesExpression::exists(n_, &PbesExpression::and(&x(&[]), &y(n_)));
        assert_eq!(
            push_inside(&expr, &mut HashMap::new()),
            PbesExpression::and(&x(&[]), &PbesExpression::exists(n_, &y(n_)))
        );

        // forall n . X || Y(n) becomes X || forall n . Y(n).
        let expr = PbesExpression::forall(n_, &PbesExpression::or(&x(&[]), &y(n_)));
        assert_eq!(
            push_inside(&expr, &mut HashMap::new()),
            PbesExpression::or(&x(&[]), &PbesExpression::forall(n_, &y(n_)))
        );
    }

    #[test]
    fn test_distributes() {
        let (n, m) = (variable("n"), variable("m"));

        // exists n, m . X(n) || Y(m) becomes (exists n . X(n)) || (exists m . Y(m)).
        let expr = PbesExpression::exists(
            &[n.clone(), m.clone()],
            &PbesExpression::or(&x(std::slice::from_ref(&n)), &y(std::slice::from_ref(&m))),
        );
        assert_eq!(
            push_inside(&expr, &mut HashMap::new()),
            PbesExpression::or(
                &PbesExpression::exists(std::slice::from_ref(&n), &x(std::slice::from_ref(&n))),
                &PbesExpression::exists(std::slice::from_ref(&m), &y(std::slice::from_ref(&m)))
            )
        );

        // forall n . X(n) && Y(n) becomes (forall n . X(n)) && (forall n . Y(n)).
        let n_ = std::slice::from_ref(&n);
        let expr = PbesExpression::forall(n_, &PbesExpression::and(&x(n_), &y(n_)));
        assert_eq!(
            push_inside(&expr, &mut HashMap::new()),
            PbesExpression::and(&PbesExpression::forall(n_, &x(n_)), &PbesExpression::forall(n_, &y(n_)))
        );
    }

    /// The operands that use different variables stay together under one quantifier.
    #[test]
    fn test_keeps_shared_operands() {
        let n = variable("n");
        let n_ = std::slice::from_ref(&n);
        let expr = PbesExpression::exists(n_, &PbesExpression::and(&x(n_), &y(n_)));
        assert_eq!(push_inside(&expr, &mut HashMap::new()), expr);
    }

    /// `exists n . exists m . X(n) && Y(n, m)` keeps both variables around both operands, and the
    /// outer `m` of `forall m . forall m, n . X(m, n)` is dropped.
    #[test]
    fn test_merges_nested_quantifiers() {
        let (n, m) = (variable("n"), variable("m"));
        let n_ = std::slice::from_ref(&n);
        let m_ = std::slice::from_ref(&m);

        let body = PbesExpression::and(&x(n_), &y(&[n.clone(), m.clone()]));
        let expr = PbesExpression::exists(n_, &PbesExpression::exists(m_, &body));
        assert_eq!(
            push_inside(&expr, &mut HashMap::new()),
            PbesExpression::exists(&[n.clone(), m.clone()], &body)
        );

        let inner = PbesExpression::forall(&[m.clone(), n.clone()], &x(&[m.clone(), n.clone()]));
        let expr = PbesExpression::forall(m_, &inner);
        assert_eq!(push_inside(&expr, &mut HashMap::new()), inner);
    }

    /// Quantifiers of a different kind are not merged.
    #[test]
    fn test_keeps_alternating_quantifiers() {
        let (n, m) = (variable("n"), variable("m"));
        let inner = PbesExpression::forall(std::slice::from_ref(&m), &x(&[n.clone(), m.clone()]));
        let expr = PbesExpression::exists(std::slice::from_ref(&n), &inner);
        assert_eq!(push_inside(&expr, &mut HashMap::new()), expr);
    }

    /// Transforming the body of `exists n . X(n) && (exists m . Y(n) && Y(m))` brings an operand
    /// without `n` to its top level, which is then moved out of the quantifier as well.
    #[test]
    fn test_moves_operands_out_of_every_quantifier() {
        let (n, m) = (variable("n"), variable("m"));
        let n_ = std::slice::from_ref(&n);
        let m_ = std::slice::from_ref(&m);
        let inner = PbesExpression::exists(m_, &PbesExpression::and(&y(n_), &y(m_)));
        let expr = PbesExpression::exists(n_, &PbesExpression::and(&x(n_), &inner));
        assert_eq!(
            push_inside(&expr, &mut HashMap::new()),
            PbesExpression::and(
                &PbesExpression::exists(m_, &y(m_)),
                &PbesExpression::exists(n_, &PbesExpression::and(&x(n_), &y(n_)))
            )
        );
    }

    /// Removing `m` from `exists n . forall m . (X(n) || Y(n))` allows `exists` to be distributed.
    #[test]
    fn test_distributes_after_removing_a_quantifier() {
        let (n, m) = (variable("n"), variable("m"));
        let n_ = std::slice::from_ref(&n);
        let inner = PbesExpression::forall(std::slice::from_ref(&m), &PbesExpression::or(&x(n_), &y(n_)));
        let expr = PbesExpression::exists(n_, &inner);
        assert_eq!(
            push_inside(&expr, &mut HashMap::new()),
            PbesExpression::or(&PbesExpression::exists(n_, &x(n_)), &PbesExpression::exists(n_, &y(n_)))
        );
    }
}
