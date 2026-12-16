use std::collections::HashMap;
use std::ops::ControlFlow;

use ahash::AHashSet;
use log::info;
use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_data::collect_variables;
use merc_enumerate::QuantifierKind;
use merc_enumerate::simplify_one_point;
use merc_sabre::RewriteEngine;
use merc_sabre::utilities::Shadowed;
use merc_sabre::utilities::VecSubstitution;
use merc_syntax::Quantifier;
use merc_utilities::TermTraverse;
use merc_utilities::optimized_and;
use merc_utilities::optimized_conjunction;
use merc_utilities::optimized_disjunction;
use merc_utilities::optimized_implies;
use merc_utilities::optimized_not;
use merc_utilities::optimized_or;

use crate::Pbes;
use crate::PbesEquation;
use crate::PbesExpression;
use crate::PbesFold;
use crate::PbesKind;
use crate::fold_pbes_expr;
use crate::parameterised_system::rebuild;
use crate::split_and;
use crate::split_or;
use crate::transformations::simplify::occurring;

/// Eliminates the quantified variables whose value is determined by the data operands next to the
/// body of their quantifier: `exists d . d == e && φ` becomes `φ[d := e]`, and dually
/// `forall d . d != e || φ` becomes `φ[d := e]`, when `d` does not occur in `e`.
///
/// The rule only sees the data operands as given. An operand that becomes an equation once the
/// parameters have a value does not eliminate its variable. A quantifier is also left as it is when
/// the value of an eliminated variable would be captured by a quantifier in `φ`.
///
/// # Preconditions
///
/// - `rewriter` rewrites with the equations of the data specification of `pbes`, and supports
///   its data expressions.
/// - Every sort of a quantified variable is non-empty, since a remaining variable that no longer
///   occurs is removed.
///
/// # Postconditions
///
/// The result has the same solution as `pbes`. A quantifier of which no variable is eliminated
/// keeps its variables and its data operands.
pub fn one_point_rule_rewrite<R: RewriteEngine>(pbes: &Pbes, rewriter: &mut R) -> Pbes {
    let mut eliminated = 0;
    let mut cache = HashMap::new();
    let equations = pbes
        .equations
        .iter()
        .map(|equation| {
            let formula = fold_pbes_expr(&equation.formula.copy(), &mut cache, |expr, node| match node {
                PbesFold::Not(body) => optimized_not(body),
                PbesFold::And(lhs, rhs) => optimized_and(lhs, rhs),
                PbesFold::Or(lhs, rhs) => optimized_or(lhs, rhs),
                PbesFold::Imp(lhs, rhs) => optimized_implies(lhs, rhs),
                PbesFold::Forall(variables, body) => {
                    let variables = variables.to_vec();
                    eliminate(Quantifier::Forall, &variables, &body, rewriter, &mut eliminated)
                        .unwrap_or_else(|| PbesExpression::forall(&variables, &body))
                }
                PbesFold::Exists(variables, body) => {
                    let variables = variables.to_vec();
                    eliminate(Quantifier::Exists, &variables, &body, rewriter, &mut eliminated)
                        .unwrap_or_else(|| PbesExpression::exists(&variables, &body))
                }
                PbesFold::True | PbesFold::False | PbesFold::Data(_) | PbesFold::Instantiation(_) => expr.protect(),
            });
            PbesEquation::new(equation.symbol, equation.variable.clone(), formula)
        })
        .collect();

    info!("The one point rule eliminated {eliminated} quantified variable(s)");
    Pbes::new(
        pbes.data_specification.clone(),
        pbes.global_variables.clone(),
        equations,
        pbes.initial_state.clone(),
    )
}

/// Applies the one-point rule to `quantifier variables . body`, and adds the number of variables
/// that it eliminates to `count`. Returns `None` when there are none.
fn eliminate<R: RewriteEngine>(
    quantifier: Quantifier,
    variables: &[DataVariable],
    body: &PbesExpression,
    rewriter: &mut R,
    count: &mut usize,
) -> Option<PbesExpression> {
    // Split the body into a guard and the rest: `exists v . guard && rest`, and
    // `forall v . !guard || rest`.
    let operands = match quantifier {
        Quantifier::Exists => split_and(&body.copy()),
        Quantifier::Forall => split_or(&body.copy()),
    };
    let mut guards = Vec::new();
    let mut rest = Vec::new();
    for operand in operands {
        match (operand.kind(), quantifier) {
            (PbesKind::Data(data), Quantifier::Exists) => guards.push(data.protect()),
            (PbesKind::Data(data), Quantifier::Forall) => guards.push(optimized_not(data.protect())),
            _ => rest.push(operand.protect()),
        }
    }
    if guards.is_empty() {
        return None;
    }

    // The values of the variables come from the guard, which is a conjunction for both quantifiers.
    let mut guard = rewriter.rewrite(&optimized_conjunction(guards));
    let (remaining, eliminated) = simplify_one_point(rewriter, QuantifierKind::Exists, variables, &mut guard);
    let rest = match quantifier {
        Quantifier::Exists => optimized_conjunction(rest),
        Quantifier::Forall => optimized_disjunction(rest),
    };
    if eliminated.is_empty() || captures(&rest, &eliminated) {
        return None;
    }
    *count += eliminated.len();

    let mut substitute = |bound: &[DataVariable], expression: &DataExpression| {
        rewriter.rewrite_with(expression, &Shadowed::new(&eliminated, bound))
    };
    let rest = rebuild(&rest, &mut substitute, &HashMap::new(), None);
    let body = match quantifier {
        Quantifier::Exists => optimized_and(guard.into(), rest),
        Quantifier::Forall => optimized_or(optimized_not(guard).into(), rest),
    };

    // Rewriting the guard can remove the last occurrence of a variable.
    let remaining = occurring(&remaining, &body);
    Some(match quantifier {
        _ if remaining.is_empty() => body,
        Quantifier::Exists => PbesExpression::exists(&remaining, &body),
        Quantifier::Forall => PbesExpression::forall(&remaining, &body),
    })
}

/// Returns whether a quantifier in `expr` binds a variable that occurs in a value of `sigma`.
fn captures(expr: &PbesExpression, sigma: &VecSubstitution) -> bool {
    let mut occurring = AHashSet::new();
    for value in sigma.values() {
        collect_variables(value, &mut occurring);
    }
    if occurring.is_empty() {
        return false;
    }

    let result: Option<()> = expr.copy().visit_distinct(&mut AHashSet::new(), |_, kind| match kind {
        PbesKind::Forall(variables, _) | PbesKind::Exists(variables, _)
            if variables.iter().any(|variable| occurring.contains(&variable)) =>
        {
            ControlFlow::Break(())
        }
        _ => ControlFlow::Continue(()),
    });
    result.is_some()
}
