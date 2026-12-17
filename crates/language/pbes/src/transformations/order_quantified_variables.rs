use std::collections::HashMap;

use merc_data::Mcrl2DataSpecification;
use merc_enumerate::EnumerationPlans;
use merc_utilities::optimized_and;
use merc_utilities::optimized_implies;
use merc_utilities::optimized_not;
use merc_utilities::optimized_or;

use crate::Pbes;
use crate::PbesExpression;
use crate::PbesFold;
use crate::fold_pbes_expr;

/// Sorts the variables of every quantifier of `pbes` into the order in which they are best
/// enumerated; see [EnumerationPlans::order_for_enumeration].
///
/// # Preconditions
///
/// `data_specification` is the complete data specification of `pbes`, see
/// [Pbes::complete_data_specification].
///
/// # Postconditions
///
/// The result is `pbes` up to the order of the variables of its quantifiers, and up to the
/// constants that the Boolean operators absorb, so it has the same solution.
pub(super) fn order_quantified_variables(pbes: &Pbes, data_specification: &Mcrl2DataSpecification) -> Pbes {
    let plans = EnumerationPlans::build(data_specification);
    let mut cache = HashMap::new();
    pbes.map_formulas(|formula| {
        fold_pbes_expr(&formula.copy(), &mut cache, |expr, node| match node {
            PbesFold::Not(body) => optimized_not(body),
            PbesFold::And(lhs, rhs) => optimized_and(lhs, rhs),
            PbesFold::Or(lhs, rhs) => optimized_or(lhs, rhs),
            PbesFold::Imp(lhs, rhs) => optimized_implies(lhs, rhs),
            PbesFold::Forall(variables, body) => {
                let mut variables = variables.to_vec();
                plans.order_for_enumeration(&mut variables);
                PbesExpression::forall(&variables, &body)
            }
            PbesFold::Exists(variables, body) => {
                let mut variables = variables.to_vec();
                plans.order_for_enumeration(&mut variables);
                PbesExpression::exists(&variables, &body)
            }
            PbesFold::True | PbesFold::False | PbesFold::Data(_) | PbesFold::Instantiation(_) => expr.protect(),
        })
    })
}
