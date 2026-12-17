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

#[cfg(test)]
mod tests {
    use merc_data::BasicSort;
    use merc_data::ContainerSortKind;
    use merc_data::DataVariable;
    use merc_data::Mcrl2DataSpecification;
    use merc_data::SortAlias;
    use merc_data::SortCons;
    use merc_data::SortExpression;

    use super::normalise_sorts;
    use crate::LinearProcessSpecification;

    fn lps_with_parameter(alias: SortAlias, parameter: SortExpression) -> LinearProcessSpecification {
        LinearProcessSpecification {
            data_specification: Mcrl2DataSpecification::new(
                Vec::new(),
                vec![alias],
                Vec::new(),
                Vec::new(),
                Vec::new(),
            ),
            action_labels: Vec::new(),
            global_variables: Vec::new(),
            process_parameters: vec![DataVariable::with_sort("x", parameter.copy())],
            action_summands: Vec::new(),
            deadlock_summands: Vec::new(),
            initial_state: Vec::new(),
        }
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_alias_of_container_is_expanded() {
        let list: SortExpression = SortCons::new(ContainerSortKind::List, BasicSort::new("Nat").into()).into();
        let alias = BasicSort::new("C");
        let lps = lps_with_parameter(SortAlias::new(alias.clone(), list.clone()), alias.into());

        let normalised = normalise_sorts(&lps);
        assert_eq!(normalised.process_parameters[0].sort().protect(), list);
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_alias_chain_is_expanded() {
        let alias = BasicSort::new("A");
        let target = BasicSort::new("Nat");
        let lps = lps_with_parameter(SortAlias::new(alias.clone(), target.clone().into()), alias.into());

        let normalised = normalise_sorts(&lps);
        assert_eq!(
            normalised.process_parameters[0].sort().protect(),
            SortExpression::from(target)
        );
    }
}
