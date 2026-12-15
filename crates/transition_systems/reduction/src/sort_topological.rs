#![forbid(unsafe_code)]

use log::trace;

use merc_lts::LTS;
use merc_lts::LabelIndex;
use merc_lts::StateIndex;
use merc_utilities::MercError;
use merc_utilities::is_valid_permutation;

/// Returns a topological ordering of the states of the given LTS, ensuring
/// `s` occurs before `t` whenever there is a transition from `s` to `t` that
/// `filter` accepts.
///
/// If `reverse` is true, the ordering is reversed (`t` before `s` instead).
///
/// # Errors
///
/// Returns an error if the transitions accepted by `filter` contain a cycle.
pub(crate) fn sort_topological<F, L>(lts: &L, filter: F, reverse: bool) -> Result<Vec<StateIndex>, MercError>
where
    F: Fn(LabelIndex, StateIndex) -> bool,
    L: LTS,
{
    // The resulting order of states.
    let mut stack = Vec::new();

    let mut visited = vec![false; lts.num_of_states()];
    let mut depth_stack = Vec::new();
    let mut marks = vec![None; lts.num_of_states()];

    for state_index in lts.iter_states() {
        if marks[state_index].is_none()
            && !sort_topological_visit(
                lts,
                &filter,
                state_index,
                &mut depth_stack,
                &mut marks,
                &mut visited,
                &mut stack,
            )
        {
            trace!("There is a cycle from state {state_index} on path {stack:?}");
            return Err("Labelled transition system contains a cycle".into());
        }
    }

    if !reverse {
        stack.reverse();
    }
    trace!("Topological order: {stack:?}");

    // Turn the stack into a permutation.
    let mut reorder = vec![StateIndex::new(0); lts.num_of_states()];
    for (i, &state_index) in stack.iter().enumerate() {
        reorder[state_index] = StateIndex::new(i);
    }

    debug_assert!(
        is_topologically_sorted(lts, filter, |i| reorder[i], reverse),
        "The permutation {reorder:?} is not a valid topological ordering for the states of the given LTS"
    );

    Ok(reorder)
}

// The mark of a state in the depth first search.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mark {
    Temporary,
    Permanent,
}

/// Visits the given state in a depth first search.
///
/// Returns false if a cycle is detected.
fn sort_topological_visit<F, L>(
    lts: &L,
    filter: &F,
    state_index: StateIndex,
    depth_stack: &mut Vec<StateIndex>,
    marks: &mut [Option<Mark>],
    visited: &mut [bool],
    stack: &mut Vec<StateIndex>,
) -> bool
where
    F: Fn(LabelIndex, StateIndex) -> bool,
    L: LTS,
{
    // Perform a depth first search.
    depth_stack.push(state_index);

    while let Some(state) = depth_stack.pop() {
        match marks[state] {
            None => {
                marks[state] = Some(Mark::Temporary);
                depth_stack.push(state); // Re-add to stack to mark as permanent later
                for transition in lts
                    .outgoing_transitions(state)
                    .filter(|transition| state != transition.to && filter(transition.label, transition.to))
                {
                    // If it was marked temporary, then a cycle is detected.
                    if marks[transition.to] == Some(Mark::Temporary) {
                        return false;
                    }
                    if marks[transition.to].is_none() {
                        depth_stack.push(transition.to);
                    }
                }
            }
            Some(Mark::Temporary) => {
                marks[state] = Some(Mark::Permanent);
                visited[state] = true;
                stack.push(state);
            }
            Some(Mark::Permanent) => {}
        }
    }

    true
}

/// Returns true if the given permutation is a topological ordering of the states of the given LTS.
fn is_topologically_sorted<F, P, L>(lts: &L, filter: F, permutation: P, reverse: bool) -> bool
where
    F: Fn(LabelIndex, StateIndex) -> bool,
    P: Fn(StateIndex) -> StateIndex,
    L: LTS,
{
    debug_assert!(is_valid_permutation(
        |i| permutation(StateIndex::new(i)).value(),
        lts.num_of_states()
    ));

    // Check that each vertex appears before its successors.
    for state_index in lts.iter_states() {
        let state_order = permutation(state_index);
        for transition in lts
            .outgoing_transitions(state_index)
            .filter(|transition| state_index != transition.to && filter(transition.label, transition.to))
        {
            if reverse {
                if state_order <= permutation(transition.to) {
                    return false;
                }
            } else if state_order >= permutation(transition.to) {
                return false;
            }
        }
    }

    true
}

#[cfg(test)]
mod tests {
    use merc_lts::LTS;
    use merc_lts::LabelIndex;
    use merc_lts::LabelledTransitionSystem;
    use merc_lts::StateIndex;
    use merc_lts::TransitionLabel;
    use merc_lts::random_lts;
    use merc_lts::reachability;
    use merc_utilities::random_test;
    use test_log::test;

    use super::is_topologically_sorted;
    use super::sort_topological;

    /// The transitions with a given label have a topological order iff they contain no cycle, besides self-loops.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_random_sort_topological() {
        let mut num_of_cyclic = 0;
        random_test(100, |rng| {
            let lts = random_lts::<String, _>(rng, 20, 3);

            for label in (0..lts.num_of_labels()).map(LabelIndex::new) {
                let filter = |l: LabelIndex, _| l == label;
                let cyclic = lts.iter_states().any(|s| {
                    lts.outgoing_transitions(s).any(|t| {
                        let mut reaches_source = false;
                        if t.label == label && t.to != s {
                            reachability(&lts, t.to, |l| l == label, |u| reaches_source |= u == s);
                        }
                        reaches_source
                    })
                });
                num_of_cyclic += usize::from(cyclic);

                for reverse in [false, true] {
                    match sort_topological(&lts, filter, reverse) {
                        Ok(order) => {
                            assert!(!cyclic, "a cycle of {label} transitions has no order");
                            assert!(is_topologically_sorted(&lts, filter, |i| order[i], reverse));
                        }
                        Err(_) => assert!(cyclic, "the {label} transitions are acyclic"),
                    }
                }
            }
        });
        assert!((1..300).contains(&num_of_cyclic), "cycles must occur, but not always");
    }

    #[test]
    fn test_sort_topological_cycle() {
        let transitions = [(0, 2), (2, 1), (1, 1), (1, 0)]
            .map(|(from, to)| (StateIndex::new(from), LabelIndex::new(0), StateIndex::new(to)));
        let lts = |transitions: &[(StateIndex, LabelIndex, StateIndex)]| {
            LabelledTransitionSystem::new(
                StateIndex::new(0),
                Some(3),
                || transitions.iter().copied(),
                vec![String::tau_label()],
            )
        };

        assert!(sort_topological(&lts(&transitions), |_, _| true, false).is_err());

        // Without the last transition only the self-loop remains, which is ignored.
        let order = |reverse| sort_topological(&lts(&transitions[..3]), |_, _| true, reverse).unwrap();
        assert_eq!(order(false), [0, 2, 1].map(StateIndex::new));
        assert_eq!(order(true), [2, 0, 1].map(StateIndex::new));
    }
}
