use log::debug;
use log::info;
use log::trace;
use rustc_hash::FxBuildHasher;
use rustc_hash::FxHashSet;
use streaming_iterator::StreamingIterator;

use merc_collections::IndexedSet;
use merc_io::LargeFormatter;
use merc_io::TimeProgress;
use merc_lts::LtsBuilder;
use merc_lts::StateIndex;
use merc_utilities::MercError;

use crate::LddBackend;
use crate::LddOps;
use crate::SymbolicLTS;
use crate::TransitionGroup;
use crate::iter;
use crate::ldd::ldd_util::reject_copy_nodes;

/// Converts a symbolic LDD LTS to an explicit LTS.
///
/// # Details
///
/// This basically applies the symbolic transitions to every state in the state
/// space, and constructs the explicit LTS.
///
/// The transition groups do not need to have an action label position (see
/// [`TransitionGroup::action_label_index`]). The transitions of a group without
/// one are all labelled with the first of [`SymbolicLTS::action_labels`], which
/// is then the single default label provided by the caller.
pub fn convert_symbolic_lts<B, L>(manager: &L::Backend, output: &mut B, lts: &L) -> Result<B::LTS, MercError>
where
    L: SymbolicLTS,
    B: LtsBuilder<L::Label>,
{
    // The backend determines the position of every read and write index in the transition vectors.
    let mut read_positions = Vec::new();
    let mut write_positions = Vec::new();

    for group in lts.transition_groups() {
        reject_copy_nodes(manager, group.relation(), "the conversion to an explicit LTS")?;
        let read: Vec<usize> = group.read_indices().iter().map(|&index| index as usize).collect();
        let write: Vec<usize> = group.write_indices().iter().map(|&index| index as usize).collect();
        let meta = manager.labeled_relation_meta(&read, &write)?;

        read_positions.push(meta.read_positions);
        write_positions.push(meta.write_positions);
    }

    for (group_index, group) in lts.transition_groups().iter().enumerate() {
        debug!("Transition group {}: {:?}", group_index, group,);

        debug!("  Read indices: {:?}", read_positions[group_index]);
        debug!("  Write indices: {:?}", write_positions[group_index]);
    }

    // Total number of states for progress reporting.
    let total_number_of_states = manager.len_cached(lts.states(), &mut Default::default()).as_f64() as usize;
    info!(
        "Converting symbolic LTS to explicit LTS with {} states",
        LargeFormatter(total_number_of_states)
    );

    // Use floating-point division so progress reporting never divides by zero (mirrors the BDD variant).
    let total_states_f64 = total_number_of_states as f64;
    let state_progress = TimeProgress::new(
        move |number_of_states| {
            info!(
                "Added {} states to discovered ({}%)",
                LargeFormatter(number_of_states),
                (number_of_states as f64 * 100.0 / total_states_f64) as usize
            );
        },
        1,
    );

    // All states have been explored, so add them to the discovered set immediately.
    let mut discovered: IndexedSet<Vec<u32>, FxBuildHasher> = IndexedSet::new();
    let mut all_states_iter = iter(manager, lts.states());
    while let Some(state) = all_states_iter.next() {
        let (_, inserted) = discovered.insert(state.clone());
        debug_assert!(inserted, "State space contains duplicate states");
        state_progress.print(discovered.len())
    }

    // Total number of states for progress reporting.
    let progress = TimeProgress::new(
        move |(number_of_states, number_of_transitions)| {
            info!(
                "Explored {} states and {} transitions ({}%)",
                LargeFormatter(number_of_states),
                LargeFormatter(number_of_transitions),
                (number_of_states as f64 * 100.0 / total_states_f64) as usize
            );
        },
        1,
    );

    // Keep track of outgoing transitions to avoid duplicates.
    let mut outgoing = FxHashSet::default();

    // Avoid reallocations.
    let mut target = vec![0u32; manager.height(lts.states())];

    // The value that every position of a transition vector must have to match the current state, see
    // `for_each_matching`, and the vector that it is matched into.
    let mut required: Vec<Option<u32>> = Vec::new();
    let mut transition: Vec<u32> = Vec::new();

    // The length of the transition vectors of every group, or `None` for an empty relation, which has no
    // vectors.
    let lengths: Vec<Option<usize>> = lts
        .transition_groups()
        .iter()
        .map(|group| (!manager.is_empty(group.relation())).then(|| manager.height(group.relation())))
        .collect();

    let mut state_iter = iter(manager, lts.states());
    let mut pos: usize = 0;

    while let Some(state) = state_iter.next() {
        // Find the index of this state, it was already added before.
        let state_index = discovered
            .index(state)
            .ok_or("Found state that was not in the state set")?;

        // Apply every transition group to this state.
        for (group_index, group) in lts.transition_groups().iter().enumerate() {
            let Some(length) = lengths[group_index] else {
                continue;
            };

            // Only the transitions whose read parameters match this state are enumerated.
            required.clear();
            required.resize(length, None);
            for (index, i) in group.read_indices().iter().enumerate() {
                required[read_positions[group_index][index]] = Some(state[*i as usize]);
            }

            transition.clear();
            for_each_matching(
                manager,
                group.relation(),
                &required,
                &mut transition,
                &mut |transition| {
                    // Apply the transition writes to the state vector.
                    target.clone_from_slice(state);
                    trace!("transition {:?}", transition);
                    for (index, i) in group.write_indices().iter().enumerate() {
                        target[*i as usize] = transition[write_positions[group_index][index]];
                    }

                    // Find the action label. A group without an action label position, e.g. one read from a
                    // Sylvan file, does not distinguish its transitions, so they all get the first action label
                    // of the LTS as their single default label.
                    let action_value = match group.action_label_index() {
                        Some(index) => transition[index],
                        None => 0,
                    };
                    let label = lts
                        .action_labels()
                        .get(action_value as usize)
                        .ok_or("Transition has an action label that is not among the action labels of the LTS")?;

                    // Find the target state index.
                    let target_index = discovered
                        .index(&target)
                        .ok_or("Found state that was not in the state set")?;
                    // Include the action label in the dedup key: the same source/target pair can be
                    // connected by transitions with different labels, and dropping any of them would
                    // silently lose behavior.
                    if outgoing.insert((*state_index, action_value, *target_index)) {
                        trace!(
                            " Found transition in {group_index} from {:?} to {:?} with label {:?}",
                            state, target, label
                        );

                        output.add_transition(StateIndex::new(*state_index), label, StateIndex::new(*target_index))?;
                    }
                    Ok(())
                },
            )?;
        }

        progress.print((pos, output.num_of_transitions()));
        pos += 1;

        // Clear the outgoing set for the next state.
        outgoing.clear();
    }

    // Find the initial state.
    let mut state_iter = iter(manager, lts.initial_state());
    let initial_state = state_iter.next().ok_or("Symbolic LTS has no initial state")?;

    let initial_state_index = discovered
        .index(initial_state)
        .ok_or("Initial state was not found in the discovered state set")?;

    output.finish(StateIndex::new(*initial_state_index))
}

/// Calls `found` with every vector of `set` that has the value `required[p]` at every position `p` where that
/// is `Some`, in lexicographic order. `prefix` holds the values of the positions above `set`.
///
/// Only the branches that can match are visited: at a position with a required value the walk follows the right
/// siblings until the first value that is not smaller, see [`LddOps::node`].
///
/// # Preconditions
///
/// - The vectors of `set` have `required.len() - prefix.len()` values, which holds for the relation of a
///   transition group when `required` has one entry per position of its vectors.
fn for_each_matching<O: LddOps + ?Sized>(
    ops: &O,
    set: &O::Ldd,
    required: &[Option<u32>],
    prefix: &mut Vec<u32>,
    found: &mut dyn FnMut(&[u32]) -> Result<(), MercError>,
) -> Result<(), MercError> {
    let Some(&wanted) = required.get(prefix.len()) else {
        // The terminal: the empty vector is in it iff it is not the empty set.
        debug_assert!(
            ops.node(set).is_none(),
            "The vectors of the set are longer than required"
        );
        if !ops.is_empty(set) {
            found(prefix)?;
        }
        return Ok(());
    };

    let mut current = set.clone();
    while let Some((value, down, right)) = ops.node(&current) {
        match wanted {
            Some(wanted) if value < wanted => {}
            Some(wanted) if value > wanted => break,
            _ => {
                prefix.push(value);
                for_each_matching(ops, &down, required, prefix, found)?;
                prefix.pop();
                if wanted.is_some() {
                    // The right siblings have larger values.
                    break;
                }
            }
        }
        current = right;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use merc_lts::LTS;
    use merc_lts::LtsBuilderMem;
    use merc_utilities::test_logger;

    use crate::LddBackend;
    use crate::backend_tests;
    use crate::read_symbolic_lts;

    use super::convert_symbolic_lts;

    backend_tests!(test_convert_symbolic_lts => check_convert_symbolic_lts);

    fn check_convert_symbolic_lts<B: LddBackend>(manager: &B) {
        test_logger();

        let input = include_bytes!("../../../../../examples/lts/abp.sym");
        let symbolic_lts = read_symbolic_lts(manager, &input[..]).unwrap();

        let mut builder = LtsBuilderMem::new(Vec::new(), Vec::new());
        let lts = convert_symbolic_lts(manager, &mut builder, &symbolic_lts).unwrap();

        assert_eq!(lts.num_of_states(), 74);
        assert_eq!(lts.num_of_transitions(), 92);
    }
}
