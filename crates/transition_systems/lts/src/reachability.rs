#![forbid(unsafe_code)]

use log::trace;

use crate::LTS;
use crate::LabelIndex;
use crate::LabelledTransitionSystem;
use crate::LtsBuilder;
use crate::LtsBuilderMem;
use crate::StateIndex;
use crate::TransitionLabel;

/// Performs a depth-first reachability search over `lts` starting from `state`.
///
/// Only follows transitions for which `filter` returns `true`. Calls `visit` for
/// every newly reached state, including `state` itself.
///
/// # Panics
///
/// `state` must be less than `lts.num_of_states()`.
pub fn reachability<P, F, L: LTS>(lts: &L, state: StateIndex, mut filter: F, mut visit: P)
where
    P: FnMut(StateIndex),
    F: FnMut(LabelIndex) -> bool,
{
    let mut reachable = vec![false; lts.num_of_states()];
    visit(state);
    reachable[state] = true;

    let mut stack = vec![state];

    while let Some(state) = stack.pop() {
        debug_assert!(reachable[state], "State {} must already be marked as reachable", state);
        trace!("Visiting {}", state);

        for transition in lts.outgoing_transitions(state) {
            if filter(transition.label) && !reachable[transition.to] {
                trace!("Transition -[{}]-> {}", transition.label, transition.to);
                reachable[transition.to] = true;
                visit(transition.to);
                stack.push(transition.to);
            }
        }
    }

    trace!("Finished reachability");
}

/// Returns the number of states reachable from the given state of the LTS.
#[cfg(test)]
pub(crate) fn num_reachable_states<L: LTS>(lts: &L, state: StateIndex) -> usize {
    let mut count = 0;
    reachability(lts, state, |_| true, |_| count += 1);
    count
}

/// Returns a new LTS containing only the states and transitions reachable from
/// the initial state of `lts`.
pub fn reachable_lts<L: LTS>(lts: &L) -> LabelledTransitionSystem<L::Label>
where
    L::Label: TransitionLabel,
{
    let initial = lts.initial_state_index();

    // Collect reachable states in discovery order.
    let mut old_to_new: Vec<Option<StateIndex>> = vec![None; lts.num_of_states()];
    let mut new_to_old: Vec<StateIndex> = Vec::new();

    reachability(
        lts,
        initial,
        |_| true,
        |state| {
            let new_index = StateIndex::new(new_to_old.len());
            old_to_new[state] = Some(new_index);
            new_to_old.push(state);
        },
    );

    let num_reachable = new_to_old.len();

    // Use LtsBuilderMem to collect the reachable transitions with renumbered state indices.
    let mut builder = LtsBuilderMem::new(lts.labels().to_vec(), vec![]);
    let labels = builder.label_indices(lts.labels());
    builder.require_num_of_states(num_reachable);

    for &old_state in &new_to_old {
        let new_from = old_to_new[old_state].expect("reachable state must have a mapping");
        for t in lts.outgoing_transitions(old_state) {
            if let Some(new_to) = old_to_new[t.to] {
                builder.add_transition_index(new_from, labels[t.label.value()], new_to);
            }
        }
    }

    builder.finish(StateIndex::new(0), false)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use merc_utilities::random_test;

    use crate::LTS;
    use crate::LabelIndex;
    use crate::LabelledTransitionSystem;
    use crate::StateIndex;
    use crate::TransitionLabel;
    use crate::random_lts;
    use crate::reachability;
    use crate::reachable_lts;

    /// Of the states 0 to 4, state 2 reaches 0 and 4, and 1 and 3 only reach state 2.
    #[test]
    fn test_reachable_lts() {
        let transitions = [(1, 1, 2), (2, 1, 0), (0, 0, 4), (4, 1, 2), (3, 0, 2)]
            .map(|(from, label, to)| (StateIndex::new(from), LabelIndex::new(label), StateIndex::new(to)));
        let lts = LabelledTransitionSystem::new(
            StateIndex::new(2),
            None,
            || transitions.iter().copied(),
            vec![String::tau_label(), "a".to_string()],
        );

        let mut visited = Vec::new();
        reachability(
            &lts,
            StateIndex::new(2),
            |label| label.value() == 1,
            |s| visited.push(s.value()),
        );
        assert_eq!(visited, [2, 0]);

        let result = reachable_lts(&lts);
        assert_eq!(result.initial_state_index(), StateIndex::new(0));
        assert_eq!(result.num_of_states(), 3);
        // The cycle 2 -a-> 0 -tau-> 4 -a-> 2, renumbered.
        let labels_and_targets: Vec<_> = result
            .iter_states()
            .map(|s| {
                result
                    .outgoing_transitions(s)
                    .map(|t| (t.label.value(), t.to.value()))
                    .collect::<Vec<_>>()
            })
            .collect();
        assert_eq!(labels_and_targets, [[(1, 1)], [(0, 2)], [(1, 0)]]);
    }

    /// `reachability` visits exactly the states that are reachable by accepted transitions, each of them once.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_random_reachability() {
        random_test(100, |rng| {
            let lts = random_lts::<String, _>(rng, 50, 3);
            let filter = |label: LabelIndex| lts.labels()[label] != "a";

            for state in lts.iter_states() {
                let mut visited = Vec::new();
                reachability(&lts, state, filter, |s| visited.push(s));

                let expected = naive_reachable(&lts, state, filter);
                assert_eq!(visited.len(), expected.len(), "every state is visited once");
                assert_eq!(BTreeSet::from_iter(visited), expected);
            }
        });
    }

    /// `reachable_lts` is the part of the LTS that the initial state reaches, with its states numbered in the order
    /// in which `reachability` visits them.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_random_reachable_lts() {
        random_test(100, |rng| {
            let lts = random_lts::<String, _>(rng, 50, 3);
            let mut order = Vec::new();
            reachability(&lts, lts.initial_state_index(), |_| true, |s| order.push(s));

            let result = reachable_lts(&lts);

            assert_eq!(result.initial_state_index(), StateIndex::new(0));
            assert_eq!(result.num_of_states(), order.len());
            for state in result.iter_states() {
                let actual: BTreeSet<_> = result
                    .outgoing_transitions(state)
                    .map(|t| (&result.labels()[t.label], order[t.to]))
                    .collect();
                let expected: BTreeSet<_> = lts
                    .outgoing_transitions(order[state])
                    .map(|t| (&lts.labels()[t.label], t.to))
                    .collect();
                assert_eq!(actual, expected);
            }
        });
    }

    /// Returns the states that `state` reaches by transitions that `filter` accepts, as the least fixpoint.
    fn naive_reachable<L: LTS, F: Fn(LabelIndex) -> bool>(
        lts: &L,
        state: StateIndex,
        filter: F,
    ) -> BTreeSet<StateIndex> {
        let mut reachable = BTreeSet::from([state]);
        loop {
            let successors: Vec<_> = reachable
                .iter()
                .flat_map(|s| lts.outgoing_transitions(*s))
                .filter(|t| filter(t.label))
                .map(|t| t.to)
                .collect();
            let size = reachable.len();
            reachable.extend(successors);
            if reachable.len() == size {
                return reachable;
            }
        }
    }
}
