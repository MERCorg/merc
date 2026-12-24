#![forbid(unsafe_code)]

use merc_data::DataApplication;
use merc_data::DataExpression;
use merc_data::DataExpressionKind;

use super::Application;
use super::Curried;
use super::HigherOrder;
use super::curried_arguments;
use crate::rewrite_machine::MachineView;
use crate::rewrite_machine::Scheduler;

/// Replaces the `arity` terms below the top, and the head on top, by the normal form of the head
/// applied to them, by scheduling what computes it.
///
/// - The body of a lambda is rewritten with the arguments as the values of its variables.
/// - A function symbol is applied to its arguments as usual.
/// - An application whose innermost head is a function symbol can match a curried left-hand side.
///   If there is one of that shape it is returned, and the arguments of all its applications are
///   on top, to be matched as that symbol applied to them.
/// - Any other head, such as a variable, gives a normal form.
///
/// # Preconditions
///
/// The head and its arguments are normal forms.
pub(crate) fn apply_value<'p, S: Scheduler>(
    machine: &mut MachineView<'_, '_, '_, S>,
    scheduler: &S,
    higher_order: &'p HigherOrder,
    arity: usize,
) -> Option<&'p Curried> {
    let head = machine.stacks.pop();
    let base = machine.stacks.len() - arity;

    match (higher_order.classify(&head.copy(), arity), head.kind()) {
        (Application::Lambda, DataExpressionKind::Abstraction(lambda)) => {
            machine.stacks.schedule_body(&lambda, base);
            return None;
        }
        (Application::Symbol, DataExpressionKind::FunctionSymbol(symbol)) => {
            if !scheduler.apply(machine, &symbol, arity) {
                machine.stacks.schedule_construct(&symbol, arity);
            }
            return None;
        }
        (Application::Curried(curried), _) => {
            machine.stacks.insert(base, &curried_arguments(&head.copy()));
            return Some(curried);
        }
        _ => {}
    }

    let arguments = machine.stacks.arguments(base, arity).iter().flatten();
    let result: DataExpression = DataApplication::with_iter(&head, arity, arguments).into();
    machine.stacks.replace_from(base, &result.copy());
    None
}
