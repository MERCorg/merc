use std::cell::RefCell;
use std::collections::HashMap;
use std::collections::HashSet;

use merc_aterm::ATerm;
use merc_aterm::ApplyContext;
use merc_aterm::apply;
use merc_aterm::apply_with;
use merc_aterm::storage::THREAD_TERM_POOL;
use merc_data::Mcrl2DataSpecification;
use merc_data::SortAlias;
use merc_data::SortExpression;
use merc_data::is_basic_sort;
use merc_data::is_structured_sort;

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
    let expansions = alias_expansions(lps.data_specification.aliases());
    if expansions.is_empty() {
        return lps.clone();
    }

    let normaliser = SortNormaliser {
        expansions,
        context: RefCell::new(ApplyContext::new()),
    };
    let label = |label: &ActionLabel| {
        ActionLabel::new(
            label.name.clone(),
            label.sorts.iter().map(|sort| normaliser.apply(sort)).collect(),
        )
    };

    let data = &lps.data_specification;
    LinearProcessSpecification {
        data_specification: Mcrl2DataSpecification::new(
            data.sorts().to_vec(),
            data.aliases()
                .iter()
                .map(|alias| SortAlias::new(alias.name().protect(), normaliser.apply(&alias.reference().protect())))
                .collect(),
            data.constructors()
                .iter()
                .map(|symbol| normaliser.apply(symbol))
                .collect(),
            data.mappings().iter().map(|symbol| normaliser.apply(symbol)).collect(),
            data.equations()
                .iter()
                .map(|equation| normaliser.apply(equation))
                .collect(),
        ),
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

/// Maps the name of every alias that has to be expanded to its fully expanded definition.
///
/// Within the expansion of an alias, an alias that is reached again while it is being expanded is
/// kept as a name, so that recursion through an inline `struct` terminates. An alias that does not
/// depend on such a recursion expands to the same sort wherever it is reached, so these are
/// expanded once each, after the aliases that they refer to.
fn alias_expansions(aliases: &[SortAlias]) -> HashMap<SortExpression, SortExpression> {
    let definitions: HashMap<SortExpression, SortExpression> = aliases
        .iter()
        .filter(|alias| !is_structured_sort(&alias.reference()))
        .map(|alias| (alias.name().protect().into(), alias.reference().protect()))
        .collect();

    // The aliases that every definition refers to, and conversely.
    let mut pending: HashMap<&SortExpression, usize> = HashMap::new();
    let mut referrers: HashMap<&SortExpression, Vec<&SortExpression>> = HashMap::new();
    let mut context = ApplyContext::new();
    for (name, definition) in &definitions {
        // The references are collected as a side effect, which a remembered result would skip.
        context.clear();
        let references = RefCell::new(HashSet::new());
        THREAD_TERM_POOL.with(|tp| {
            apply_with(&mut context, tp, &definition.clone().into(), &|_, subterm| {
                if !is_basic_sort(subterm) {
                    return None;
                }
                if let Some((reference, _)) = definitions.get_key_value(&SortExpression::from(subterm.clone())) {
                    references.borrow_mut().insert(reference);
                }
                Some(subterm.clone())
            })
        });
        let references = references.into_inner();
        pending.insert(name, references.len());
        for reference in references {
            referrers.entry(reference).or_default().push(name);
        }
    }

    let mut expansions: HashMap<SortExpression, SortExpression> = HashMap::new();
    let mut ready: Vec<&SortExpression> = pending
        .iter()
        .filter(|(_, count)| **count == 0)
        .map(|(name, _)| *name)
        .collect();
    while let Some(name) = ready.pop() {
        let expansion = expand(
            &definitions[name],
            &definitions,
            &expansions,
            std::slice::from_ref(name),
        );
        expansions.insert(name.clone(), expansion);
        for referrer in referrers.get(name).into_iter().flatten() {
            let count = pending.get_mut(referrer).expect("every alias has a count");
            *count -= 1;
            if *count == 0 {
                ready.push(referrer);
            }
        }
    }

    // The remaining aliases depend on a recursion, so their expansion depends on where it is
    // reached and they are expanded separately.
    let recursive: Vec<(SortExpression, SortExpression)> = definitions
        .iter()
        .filter(|(name, _)| !expansions.contains_key(*name))
        .map(|(name, definition)| {
            (
                name.clone(),
                expand(definition, &definitions, &expansions, std::slice::from_ref(name)),
            )
        })
        .collect();
    expansions.extend(recursive);
    expansions
}

/// Expands the aliases in `sort`, where `path` holds the aliases that are being expanded. An alias
/// in `expanded` is replaced by its expansion, and an alias on `path` is kept as a name.
fn expand(
    sort: &SortExpression,
    definitions: &HashMap<SortExpression, SortExpression>,
    expanded: &HashMap<SortExpression, SortExpression>,
    path: &[SortExpression],
) -> SortExpression {
    THREAD_TERM_POOL
        .with(|tp| {
            apply(tp, &sort.clone().into(), &|_, subterm| {
                if !is_basic_sort(subterm) {
                    return None;
                }
                let name = SortExpression::from(subterm.clone());
                if let Some(expansion) = expanded.get(&name) {
                    return Some(expansion.clone().into());
                }
                match definitions.get(&name) {
                    Some(definition) if !path.contains(&name) => {
                        let path = [path, std::slice::from_ref(&name)].concat();
                        Some(expand(definition, definitions, expanded, &path).into())
                    }
                    _ => Some(subterm.clone()),
                }
            })
        })
        .into()
}

struct SortNormaliser {
    expansions: HashMap<SortExpression, SortExpression>,
    /// Shared by all terms of the LPS, since they are normalised with the same function.
    context: RefCell<ApplyContext>,
}

impl SortNormaliser {
    fn apply<T: Clone + From<ATerm> + Into<ATerm>>(&self, term: &T) -> T {
        let expansions = &self.expansions;
        let mut context = self.context.borrow_mut();
        T::from(THREAD_TERM_POOL.with(|tp| {
            apply_with(&mut context, tp, &term.clone().into(), &|_, subterm| {
                if is_basic_sort(subterm) {
                    Some(
                        expansions
                            .get(&SortExpression::from(subterm.clone()))
                            .map_or_else(|| subterm.clone(), |expansion| expansion.clone().into()),
                    )
                } else {
                    None
                }
            })
        }))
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
