use ahash::AHashSet;
use log::info;
use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_data::free_variables;

use crate::ActionSummand;
use crate::DeadlockSummand;
use crate::LinearProcessSpecification;

/// Removes the variables of `lps` that are declared but not used: the summation variables that do
/// not occur free in their summand, and the global variables that do not occur free in a summand or
/// in the initial state, see [merc_equations::remove_unused_global_variables].
///
/// An unused summation variable only multiplies its summand by the values of its sort, all with the
/// same transition. Removing it avoids the enumeration of a sort that may be infinite.
///
/// The process parameters are kept, see
/// [remove_unused_parameters](crate::transformations::remove_unused_parameters()).
///
/// # Preconditions
///
/// The sort of every removed summation variable is non-empty. A summand that sums over an empty
/// sort has no transitions, while the summand without that variable has them.
///
/// # Postconditions
///
/// The result is strongly bisimilar to `lps`, for every valuation of the global variables.
pub fn simplify(mut lps: LinearProcessSpecification) -> LinearProcessSpecification {
    debug_assert_eq!(lps.check_well_typed(), Ok(()), "the LPS is not well typed");

    let mut removed = 0;
    for summand in &mut lps.action_summands {
        let ActionSummand {
            summation_variables,
            condition,
            action,
            next_state,
        } = summand;
        let expressions = std::iter::once(&*condition)
            .chain(action.actions.iter().flat_map(|action| &action.arguments))
            .chain(&action.time)
            .chain(next_state.iter().flatten());
        removed += retain_occurring(summation_variables, expressions);
    }
    for summand in &mut lps.deadlock_summands {
        let DeadlockSummand {
            summation_variables,
            condition,
            time,
        } = summand;
        removed += retain_occurring(summation_variables, std::iter::once(&*condition).chain(&*time));
    }
    let global = merc_equations::remove_unused_global_variables(&mut lps).len();

    info!("Removed {removed} unused summation variable(s) and {global} unused global variable(s)");
    lps
}

/// Removes the `variables` that do not occur free in `expressions`, and returns how many.
fn retain_occurring<'a, I>(variables: &mut Vec<DataVariable>, expressions: I) -> usize
where
    I: Iterator<Item = &'a DataExpression>,
{
    if variables.is_empty() {
        return 0;
    }
    let occurring: AHashSet<DataVariable> = expressions.flat_map(free_variables).collect();
    let before = variables.len();
    variables.retain(|variable| occurring.contains(variable));
    before - variables.len()
}
