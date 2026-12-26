use merc_data::SortNormaliser;

use crate::Action;
use crate::ActionLabel;
use crate::ActionSummand;
use crate::DeadlockSummand;
use crate::LinearProcessSpecification;
use crate::MultiAction;

/// Rewrites every sort of `lps` to its normal form with respect to the aliases of `lps`: every
/// reference to an alias of a non-structured sort is replaced by the normal form of its right-hand
/// side, and a reference to an alias of a structured sort keeps its name.
///
/// # Postconditions
///
/// - Every sort in the result is in normal form with respect to the aliases of `lps`, as defined
///   above.
/// - The result denotes the same linear process: only sort annotations change, and each is
///   replaced by an equal sort.
pub fn normalise_sorts(lps: &LinearProcessSpecification) -> LinearProcessSpecification {
    let normaliser = SortNormaliser::new(lps.data_specification.aliases());
    let label = |label: &ActionLabel| {
        ActionLabel::new(
            label.name.clone(),
            label.sorts.iter().map(|sort| normaliser.apply(sort)).collect(),
        )
    };

    LinearProcessSpecification {
        data_specification: normaliser.apply_data_specification(&lps.data_specification),
        action_labels: lps.action_labels.iter().map(label).collect(),
        global_variables: lps
            .global_variables
            .iter()
            .map(|variable| normaliser.apply(variable))
            .collect(),
        process_parameters: lps
            .process_parameters
            .iter()
            .map(|variable| normaliser.apply(variable))
            .collect(),
        action_summands: lps
            .action_summands
            .iter()
            .map(|summand| {
                ActionSummand::new(
                    summand
                        .summation_variables
                        .iter()
                        .map(|variable| normaliser.apply(variable))
                        .collect(),
                    normaliser.apply(&summand.condition),
                    MultiAction::new(
                        summand
                            .action
                            .actions
                            .iter()
                            .map(|action| {
                                Action::new(
                                    label(&action.label),
                                    action
                                        .arguments
                                        .iter()
                                        .map(|argument| normaliser.apply(argument))
                                        .collect(),
                                )
                            })
                            .collect(),
                        summand.action.time.as_ref().map(|time| normaliser.apply(time)),
                    ),
                    summand
                        .next_state
                        .iter()
                        .map(|value| value.as_ref().map(|value| normaliser.apply(value)))
                        .collect(),
                )
            })
            .collect(),
        deadlock_summands: lps
            .deadlock_summands
            .iter()
            .map(|summand| DeadlockSummand {
                summation_variables: summand
                    .summation_variables
                    .iter()
                    .map(|variable| normaliser.apply(variable))
                    .collect(),
                condition: normaliser.apply(&summand.condition),
                time: summand.time.as_ref().map(|time| normaliser.apply(time)),
            })
            .collect(),
        initial_state: lps.initial_state.iter().map(|value| normaliser.apply(value)).collect(),
    }
}
