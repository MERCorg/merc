//! The breadth-first, chaining and fixpoint strategies: an outer loop over the frontier, where every
//! iteration applies the transition groups once ([`step`]).

use log::debug;
use log::info;
use log::trace;

use merc_io::TimeProgress;
use merc_utilities::MercError;
use merc_utilities::Timing;

use crate::ForkJoinPool;
use crate::GroupLearner;
use crate::LddBackend;
use crate::LddDisplay;
use crate::LddOf;
use crate::LddOps;
use crate::SatCount;
use crate::SymbolicLPS;
use crate::TransitionGroup;
use crate::parallel_map_reduce;

use super::ExplorationSnapshot;
use super::ExplorationStrategy;
use super::Explored;
use super::IterationControl;
use super::LearnedRelations;
use super::ReachabilityOptions;
use super::remove_states_with_successor;

/// Performs reachability with the breadth-first, chaining or fixpoint strategies, see
/// [`super::reachability_with_restarts`].
pub(super) fn step_reachability<L, T, F>(
    storage: &L::Backend,
    lts: &L,
    relations: &LearnedRelations<'_, L::Backend, T>,
    options: &ReachabilityOptions,
    timing: &Timing,
    mut on_iteration: F,
) -> Result<Explored<L::Backend>, MercError>
where
    L: SymbolicLPS + Sync,
    T: GroupLearner<L::Backend> + Sync,
    F: FnMut(&ExplorationSnapshot<'_, L::Backend>) -> Result<IterationControl<L::Backend>, MercError>,
{
    let empty = storage.empty_set();
    let mut len_cache = <<L::Backend as LddBackend>::LenCache>::default();

    let progress = TimeProgress::new(
        |(iteration, num_of_states)| {
            info!("explored {} state(s) after {} iteration(s)", num_of_states, iteration);
        },
        1,
    );

    // The chaining and fixpoint strategies can compute a long fixpoint inside a single step, so the
    // progress above can stay silent for a very long time. This one reports the frontier as it grows.
    let step_progress = TimeProgress::new(
        |(group, num_of_states)| {
            info!("found {} todo state(s) up to transition group {}", num_of_states, group);
        },
        10,
    );

    let groups = || relations.groups(lts);

    timing.measure("reachability", || {
        // The states that are added when reached, but never expanded. Set by a restart.
        let mut prune = empty.clone();
        let mut restarts = 0;

        'restart: loop {
            let initial = lts.initial_state();
            let mut states = initial.clone();
            let mut pruned = storage.intersection(initial, &prune)?;
            let mut todo = storage.difference(initial, &prune)?;
            let mut deadlocks = options.detect_deadlocks.then(|| empty.clone());
            let mut iteration = 0;

            trace!("states = {}", LddDisplay::new(storage, &states));

            while !storage.is_empty(&todo) {
                debug!(
                    "Iteration {}: todo size = {}",
                    iteration,
                    storage.len_cached(&todo, &mut len_cache)
                );

                // The whole step runs on the worker pool: every learning and decision diagram
                // operation of the step would otherwise be handed to the pool separately, and with
                // hundreds of transition groups the waiting for those hand-offs dominates.
                let (todo1, step_deadlocks) = storage
                    .pool()
                    .install(|| step(storage, lts, relations, &todo, &prune, options, timing, &step_progress))?;

                trace!("todo1 = {}", LddDisplay::new(storage, &todo1));

                // Every new state is added, but only the ones outside the prune set are expanded.
                let new = timing.measure("bf_diff", || storage.difference(&todo1, &states))?;
                states = timing.measure("bf_union_states", || storage.union(&states, &new))?;
                todo = if storage.is_empty(&prune) {
                    new
                } else {
                    pruned = storage.union(&pruned, &storage.intersection(&new, &prune)?)?;
                    storage.difference(&new, &prune)?
                };

                if let Some(accumulated) = &mut deadlocks {
                    *accumulated = storage.union(accumulated, &step_deadlocks)?;
                }

                storage.log_statistics();

                if progress.is_due() {
                    progress.print((iteration, storage.len_cached(&states, &mut len_cache)));
                }

                iteration += 1;

                let snapshot = ExplorationSnapshot {
                    iteration,
                    restarts,
                    states: &states,
                    frontier: &todo,
                    pruned: &pruned,
                    deadlocks: deadlocks.as_ref(),
                    groups: &groups,
                    storage,
                };
                match on_iteration(&snapshot)? {
                    IterationControl::Continue => {}
                    IterationControl::Stop => {
                        // The iteration that is stopped can also be the one that found nothing new.
                        let complete = storage.is_empty(&todo);
                        return Ok(Explored {
                            states,
                            deadlocks,
                            complete,
                            pruned,
                        });
                    }
                    IterationControl::Restart(next) => {
                        restarts += 1;
                        info!(
                            "restarting exploration ({restarts}) after {iteration} iteration(s) and {} state(s)",
                            storage.len_cached(&states, &mut len_cache)
                        );
                        prune = next;
                        continue 'restart;
                    }
                }
            }

            return Ok(Explored {
                states,
                deadlocks,
                complete: true,
                pruned,
            });
        }
    })
}

/// Performs a single exploration step from the frontier `todo`.
///
/// Returns `(todo1, deadlocks)`: the states reachable this step (the caller subtracts the already
/// visited states) and, when [ReachabilityOptions::detect_deadlocks] is set, the subset of `todo`
/// with no outgoing transition in any group. The transition relations are learned on the fly.
///
/// For the chaining and fixpoint strategies a single step can be a fixpoint computation that takes
/// arbitrarily long, so `progress` reports `(group, frontier size)` while that fixpoint is computed.
///
/// The chaining and fixpoint strategies apply groups to states found earlier in the same step; the
/// states in `prune` are never used as such a source, so they are not expanded (`todo` must already
/// be disjoint from `prune`).
#[allow(clippy::type_complexity, clippy::too_many_arguments)]
fn step<L: SymbolicLPS, T: GroupLearner<L::Backend> + Sync>(
    storage: &L::Backend,
    lts: &L,
    relations: &LearnedRelations<'_, L::Backend, T>,
    todo: &LddOf<L::Backend>,
    prune: &LddOf<L::Backend>,
    options: &ReachabilityOptions,
    timing: &Timing,
    progress: &TimeProgress<(usize, SatCount)>,
) -> Result<(LddOf<L::Backend>, LddOf<L::Backend>), MercError> {
    // The order in which the groups are applied; it only matters when groups feed each other.
    let groups = lts.transition_groups();
    let order = if matches!(
        options.strategy,
        ExplorationStrategy::Chaining | ExplorationStrategy::FixpointChaining
    ) {
        chaining_order(groups)
    } else {
        (0..groups.len()).collect()
    };

    // The manager is acquired once for the whole step, see [`LddBackend::with_ops`].
    storage.with_ops(|ops| step_with_ops(ops, storage, &order, relations, todo, prune, options, timing, progress))
}

#[allow(clippy::type_complexity, clippy::too_many_arguments)]
fn step_with_ops<B: LddBackend, T: GroupLearner<B> + Sync>(
    ops: &dyn LddOps<Ldd = B::Ldd>,
    storage: &B,
    order: &[usize],
    relations: &LearnedRelations<'_, B, T>,
    todo: &B::Ldd,
    prune: &B::Ldd,
    options: &ReachabilityOptions,
    timing: &Timing,
    progress: &TimeProgress<(usize, SatCount)>,
) -> Result<(B::Ldd, B::Ldd), MercError> {
    // We only print a message when this step takes a significant amount of time.
    progress.reset();

    let chaining = matches!(
        options.strategy,
        ExplorationStrategy::Chaining | ExplorationStrategy::FixpointChaining
    );
    let fixpoint = matches!(
        options.strategy,
        ExplorationStrategy::Fixpoint | ExplorationStrategy::FixpointChaining
    );
    let detect_deadlocks = options.detect_deadlocks;

    if !fixpoint && !chaining {
        return step_parallel_groups(ops, storage, order.len(), relations, todo, detect_deadlocks, timing);
    }

    // Potential deadlocks start as the whole frontier; a state is removed as soon as a group is found
    // that takes it to a successor. Only tracked when requested.
    let mut deadlocks = if detect_deadlocks {
        todo.clone()
    } else {
        ops.empty_set()
    };

    if !fixpoint {
        // Regular breadth-first, or chaining where successors found by earlier groups feed later groups.
        let mut todo1 = if chaining { todo.clone() } else { ops.empty_set() };

        for &i in order {
            trace!("Learning successors for transition group {}:", i);
            let source = if chaining {
                ops.difference(&todo1, prune)?
            } else {
                todo.clone()
            };
            timing.measure(&format!("learn_successors_{}", i), || relations.learn(ops, i, &source))?;

            let relation = relations.relation(i);
            let result = timing.measure("bf_relprod", || {
                ops.relational_successors(&source, &relation, relations.meta(i))
            })?;
            todo1 = timing.measure("bf_union_todo", || ops.union(&todo1, &result))?;

            if detect_deadlocks {
                deadlocks = remove_states_with_successor(ops, &todo1, &relation, relations.meta(i), &deadlocks)?;
            }

            // Only chaining accumulates the frontier across groups; for breadth-first every group
            // starts from `todo` again and the per-iteration progress already covers it.
            if chaining && progress.is_due() {
                progress.print((i, storage.len_cached(&todo1, &mut Default::default())));
            }
        }

        Ok((todo1, deadlocks))
    } else {
        // Fixpoint: apply each group to a fixpoint before the next, optionally re-applying earlier
        // groups (chaining) after every group.
        let mut todo1 = todo.clone();

        for (applied, &i) in order.iter().enumerate() {
            trace!("Learning successors for transition group {}:", i);
            let source = ops.difference(&todo1, prune)?;
            timing.measure(&format!("learn_successors_{}", i), || relations.learn(ops, i, &source))?;

            // Apply group i repeatedly until it no longer adds new states.
            let relation = relations.relation(i);
            loop {
                let old = todo1.clone();
                let result =
                    ops.relational_successors(&ops.difference(&todo1, prune)?, &relation, relations.meta(i))?;
                todo1 = ops.union(&todo1, &result)?;
                if todo1 == old {
                    break;
                }

                if progress.is_due() {
                    progress.print((i, storage.len_cached(&todo1, &mut Default::default())));
                }
            }

            if detect_deadlocks {
                deadlocks = remove_states_with_successor(ops, &todo1, &relation, relations.meta(i), &deadlocks)?;
            }

            // Apply all previously learned groups repeatedly until a fixpoint.
            if chaining {
                #[allow(clippy::type_complexity)]
                let applied_relations: Vec<(B::Ldd, &B::Ldd)> = order[..=applied]
                    .iter()
                    .map(|&j| (relations.relation(j), relations.meta(j)))
                    .collect();
                loop {
                    let old = todo1.clone();
                    for (relation, meta) in &applied_relations {
                        let result = ops.relational_successors(&ops.difference(&todo1, prune)?, relation, meta)?;
                        todo1 = ops.union(&todo1, &result)?;
                    }
                    if todo1 == old {
                        break;
                    }

                    if progress.is_due() {
                        progress.print((i, storage.len_cached(&todo1, &mut Default::default())));
                    }
                }
            }
        }

        Ok((todo1, deadlocks))
    }
}

/// Returns the order in which chaining applies the `groups`: by their top, the first position they
/// read or write, from the deepest to the highest, as saturation fires them bottom-up. The sort is
/// stable, so groups with the same top keep their order. Groups that read and write nothing come
/// last; they cannot add states.
///
/// With chaining every group is applied to the states found by the groups before it. A group only
/// changes the positions from its top on, so applying the groups that start deepest first lets the
/// groups above them work on states that are already closed under the changes below.
fn chaining_order<B: LddBackend, G: TransitionGroup<B>>(groups: &[G]) -> Vec<usize> {
    let top = |group: &G| group.read_indices().iter().chain(group.write_indices()).min().copied();
    let mut order: Vec<usize> = (0..groups.len()).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(top(&groups[i])));
    order
}

/// A breadth-first step that applies the groups in parallel. Every group reads the same `todo`, so
/// all groups learn at the same time, each in parallel itself, and then the relational products of
/// all groups and their unions run as a balanced tree of `join`s on the workers of the backend
/// ([`parallel_map_reduce`]).
///
/// With `detect_deadlocks`, every group also computes the states of `todo` that have a successor
/// under it, in the same tree; the deadlocks are the states of `todo` that have none. This does not
/// depend on the order of the groups, unlike chaining and the fixpoint strategies.
fn step_parallel_groups<B: LddBackend, T: GroupLearner<B> + Sync>(
    ops: &dyn LddOps<Ldd = B::Ldd>,
    storage: &B,
    num_groups: usize,
    relations: &LearnedRelations<'_, B, T>,
    todo: &B::Ldd,
    detect_deadlocks: bool,
    timing: &Timing,
) -> Result<(B::Ldd, B::Ldd), MercError> {
    let empty = ops.empty_set();
    if num_groups == 0 {
        // Without groups no state has a successor.
        let deadlocks = if detect_deadlocks { todo.clone() } else { empty.clone() };
        return Ok((empty, deadlocks));
    }

    if relations.has_learner() {
        timing.measure("pg_learn", || {
            parallel_map_reduce(
                storage.pool(),
                0..num_groups,
                &|i| relations.learn(ops, i, todo),
                &|a, b| Ok(a || b),
            )
        })?;
    }

    // The relational products of all groups and their union, as a balanced tree, together with the
    // states of `todo` that have a successor. Every successor of `todo` under a group is in the
    // successors of that group, so these suffice to find the states with a successor.
    let (todo1, with_successor) = timing.measure("pg_relprod_union", || {
        parallel_map_reduce(
            storage.pool(),
            0..num_groups,
            &|i| -> Result<(B::Ldd, B::Ldd), MercError> {
                let relation = relations.relation(i);
                let successors = ops.relational_successors(todo, &relation, relations.meta(i))?;
                let with_successor = if detect_deadlocks {
                    ops.relational_predecessors(&successors, &relation, relations.meta(i), todo)?
                } else {
                    empty.clone()
                };
                Ok((successors, with_successor))
            },
            &|(a, a_with), (b, b_with)| Ok((ops.union(&a, &b)?, ops.union(&a_with, &b_with)?)),
        )
    })?;

    let deadlocks = if detect_deadlocks {
        ops.difference(todo, &with_successor)?
    } else {
        empty
    };
    Ok((todo1, deadlocks))
}
