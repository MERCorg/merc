use merc_data::DataExpression;
use merc_data::DataVariable;

use crate::Action;
use crate::ActionSummand;
use crate::DeadlockSummand;
use crate::MultiAction;

/// Applies `f` to every data expression of `summand`, in the order: the condition, the next
/// state, the action arguments and the time. The first argument of `f` is the summation variables
/// of `summand`, which are bound in every one of them.
pub(super) fn map_action_summand<F>(summand: &mut ActionSummand, mut f: F)
where
    F: FnMut(&[DataVariable], &DataExpression) -> DataExpression,
{
    let ActionSummand {
        summation_variables,
        condition,
        action: MultiAction { actions, time },
        next_state,
    } = summand;

    *condition = f(summation_variables, condition);
    for value in next_state.iter_mut().flatten() {
        *value = f(summation_variables, value);
    }
    for Action { arguments, .. } in actions {
        for argument in arguments {
            *argument = f(summation_variables, argument);
        }
    }
    if let Some(time) = time {
        *time = f(summation_variables, time);
    }
}

/// Applies `f` to every data expression of `summand`, in the order: the condition and the time.
/// The first argument of `f` is the summation variables of `summand`, which are bound in both.
pub(super) fn map_deadlock_summand<F>(summand: &mut DeadlockSummand, mut f: F)
where
    F: FnMut(&[DataVariable], &DataExpression) -> DataExpression,
{
    let DeadlockSummand {
        summation_variables,
        condition,
        time,
    } = summand;

    *condition = f(summation_variables, condition);
    if let Some(time) = time {
        *time = f(summation_variables, time);
    }
}

/// The data expressions of `summand`, in the order in which [map_action_summand] visits them.
pub(super) fn action_summand_expressions(summand: &ActionSummand) -> impl Iterator<Item = &DataExpression> {
    std::iter::once(&summand.condition)
        .chain(summand.action.actions.iter().flat_map(|action| &action.arguments))
        .chain(&summand.action.time)
        .chain(summand.next_state.iter().flatten())
}
