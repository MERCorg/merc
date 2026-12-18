use std::ops::ControlFlow;
use std::time::Duration;

use oxidd::ldd::LDDManagerRef;

use merc_data::DataExpression;
use merc_lts::TransitionLabel;
use merc_utilities::MercError;
use merc_utilities::Timing;

use crate::LddBackend;
use crate::LddOf;
use crate::LddOps;
use crate::SymbolicLPS;

mod learned;
mod saturation;
mod step;

pub use learned::ExploredGroup;
use learned::LearnedRelations;

/// A symbolic LTS — extends [SymbolicLPS] with LTS-specific metadata.
pub trait SymbolicLTS: SymbolicLPS {
    /// The label type for transitions in this LTS.
    type Label: TransitionLabel;

    /// Returns the LDD representing the set of states.
    fn states(&self) -> &LddOf<Self::Backend>;

    /// Returns the action labels for the LTS.
    fn action_labels(&self) -> &[Self::Label];

    /// Returns the possible values for each process parameter.
    fn parameter_values(&self) -> &[Vec<DataExpression>];
}

/// The order in which transition groups are applied during reachability.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[cfg_attr(feature = "clap", derive(clap::ValueEnum))]
pub enum ExplorationStrategy {
    /// Plain breadth-first: every group computes successors of the original frontier.
    #[default]
    BreadthFirst,
    /// Successors found by earlier groups feed into later groups within the same iteration.
    Chaining,
    /// Each group is applied to a fixpoint before moving on to the next on.
    Fixpoint,
    /// Like [Self::Fixpoint], but after each group all earlier groups are re-applied to a fixpoint.
    FixpointChaining,
    /// Saturation (van Dijk, Meijer, van de Pol, TACAS 2019), as `lpsreach --recursive-saturation`:
    /// every node is closed under the groups that start at its level and below, bottom-up, and the
    /// groups learn their transitions inside the saturation, at their top position. Always caches
    /// the learned domains. It can learn in rounds, see [`ReachabilityOptions::saturation_rounds`].
    Saturation,
}

/// Options controlling [reachability_with_options].
///
/// Build with the `metrics` cargo feature to also log manager node counts and oxidd's own per-op
/// apply-cache counters (calls/queries/hits) at `info` level once per outer iteration/round,
/// unconditionally — there is no separate runtime flag for this.
#[derive(Clone, Copy, Debug, Default)]
pub struct ReachabilityOptions {
    /// The strategy used to apply the transition groups.
    pub strategy: ExplorationStrategy,

    /// Whether to detect and report deadlock states (states without outgoing transitions).
    pub detect_deadlocks: bool,

    /// Whether every transition group caches the domain of its learned relation, so that it only
    /// learns the successors of read projections it has not seen before.
    pub cached: bool,

    /// Saturation in rounds, for [`ExplorationStrategy::Saturation`] only: every pass learns on the
    /// fly for at most this long. When that time is up and the pass has learned something, the
    /// pass stops, and the states reached so far are saturated with the relations learned so far,
    /// fixed, to their fixpoint, which saves the projections that learning needs. The next pass
    /// learns again. Only a pass that finishes can end the exploration, so the reachable states are
    /// the same as without rounds. `None` saturates without rounds.
    pub saturation_rounds: Option<Duration>,
}

/// The result of a reachability run.
pub struct ReachabilityResult<B: LddBackend = LDDManagerRef> {
    /// The set of reachable states.
    pub states: B::Ldd,

    /// The deadlock states (reachable states with no outgoing transition), or `None` when
    /// [ReachabilityOptions::detect_deadlocks] was not requested.
    ///
    /// If the exploration was stopped early (see [ReachabilityResult::complete]), these are only the
    /// deadlocks among the states that were explored, and saturation finds none.
    pub deadlocks: Option<B::Ldd>,

    /// Whether the fixpoint was reached. This is `false` if the callback of
    /// [reachability_with_callback] stopped the exploration first, in which case
    /// [ReachabilityResult::states] is only an under-approximation of the reachable states.
    pub complete: bool,

    /// The transition groups with the relations as learned (or given) during this run, in the order
    /// of [`SymbolicLPS::transition_groups`]. When the exploration was not
    /// [complete](ReachabilityResult::complete), a learned relation only covers the states that
    /// were learned from.
    pub groups: Vec<ExploredGroup<B>>,

    /// The states of [ReachabilityResult::states] that were reached but never expanded, because they
    /// were in the prune set of the last [IterationControl::Restart]. Empty unless
    /// [reachability_with_restarts] was asked to restart with a non-empty prune set.
    pub pruned: B::Ldd,
}

/// What a strategy computes; [reachability_with_restarts] adds the learned relations.
struct Explored<B: LddBackend> {
    states: B::Ldd,
    deadlocks: Option<B::Ldd>,
    complete: bool,
    pruned: B::Ldd,
}

/// The state of a run of [reachability_with_restarts] after an iteration, passed to its callback.
pub struct ExplorationSnapshot<'a, B: LddBackend = LDDManagerRef> {
    /// The number of iterations completed since the exploration (re)started, starting at one.
    pub iteration: usize,

    /// The number of restarts so far.
    pub restarts: usize,

    /// The states found so far.
    pub states: &'a B::Ldd,

    /// The states that will be expanded in the next iteration. When it is empty the exploration has
    /// reached its fixpoint, and the exploration ends unless the callback restarts it.
    pub frontier: &'a B::Ldd,

    /// The states that were reached but will never be expanded in this run, because they are in the
    /// prune set.
    pub pruned: &'a B::Ldd,

    /// The deadlocks among the expanded states, when [ReachabilityOptions::detect_deadlocks] is set.
    pub deadlocks: Option<&'a B::Ldd>,

    /// Returns the groups with their relations as learned so far.
    groups: &'a dyn Fn() -> Vec<ExploredGroup<B>>,

    /// The backend of the sets above.
    storage: &'a B,
}

impl<B: LddBackend> ExplorationSnapshot<'_, B> {
    /// Returns the transition groups with the relations learned so far. A relation covers at least
    /// every expanded state, i.e. every state outside [Self::unexpanded].
    pub fn groups(&self) -> Vec<ExploredGroup<B>> {
        (self.groups)()
    }

    /// Returns the states whose outgoing transitions are not all known yet: the frontier and the
    /// pruned states. Every iteration expands exactly the frontier, so all other states are expanded.
    pub fn unexpanded(&self) -> Result<B::Ldd, MercError> {
        self.storage.union(self.frontier, self.pruned)
    }
}

/// What [reachability_with_restarts] does after an iteration.
pub enum IterationControl<B: LddBackend = LDDManagerRef> {
    /// Continue the exploration.
    Continue,

    /// Stop the exploration; the result is not [complete](ReachabilityResult::complete) unless the
    /// frontier was empty.
    Stop,

    /// Restart the exploration from the initial state, keeping the learned relations. The states in
    /// the given prune set are added to the states when they are reached, but never expanded. The
    /// prune set replaces that of an earlier restart.
    Restart(B::Ldd),
}

/// Performs reachability analysis using the given initial state and transitions.
///
/// Uses the default [ReachabilityOptions]; see [reachability_with_options] for strategies and
/// deadlock detection. Returns only the reachable states.
pub fn reachability<L: SymbolicLPS + Sync>(
    storage: &L::Backend,
    lts: &L,
    timing: &Timing,
) -> Result<LddOf<L::Backend>, MercError> {
    Ok(reachability_with_options(storage, lts, &ReachabilityOptions::default(), timing)?.states)
}

/// Performs reachability analysis using the given initial state, transitions and [ReachabilityOptions].
pub fn reachability_with_options<L: SymbolicLPS + Sync>(
    storage: &L::Backend,
    lts: &L,
    options: &ReachabilityOptions,
    timing: &Timing,
) -> Result<ReachabilityResult<L::Backend>, MercError> {
    reachability_with_callback(storage, lts, options, timing, |_, _| ControlFlow::Continue(()))
}

/// Like [reachability_with_options], but calls `on_iteration` after every iteration of the outer loop.
///
/// The arguments are the number of iterations that have completed so far, starting at one, and the
/// states that have been found up to and including that iteration. What an iteration is depends on
/// [ExplorationStrategy]: for the breadth-first, chaining and fixpoint strategies it is one step over
/// the frontier, and for saturation it is one round of learning relations and saturating.
///
/// If `on_iteration` returns [ControlFlow::Break] the exploration stops, and the states found so far
/// are returned with [ReachabilityResult::complete] set to `false`, unless that iteration had
/// already reached the fixpoint. This allows, for example, to limit the number of iterations or the
/// time spent, or to report on the progress.
///
/// The transition relations are learned with the [`SymbolicLPS::group_learner`] of `lts`, if it has
/// one, and returned in [ReachabilityResult::groups]; the relations of `lts` are not changed.
pub fn reachability_with_callback<L: SymbolicLPS + Sync, F: FnMut(usize, &LddOf<L::Backend>) -> ControlFlow<()>>(
    storage: &L::Backend,
    lts: &L,
    options: &ReachabilityOptions,
    timing: &Timing,
    mut on_iteration: F,
) -> Result<ReachabilityResult<L::Backend>, MercError> {
    if options.saturation_rounds.is_some() && options.strategy != ExplorationStrategy::Saturation {
        return Err(format!(
            "saturation rounds require the saturation strategy, not {:?}",
            options.strategy
        )
        .into());
    }

    let learner = lts.group_learner(storage);

    // Saturation always caches the domains: without it, a group would enumerate the same
    // projections at every node.
    let cached = options.cached || options.strategy == ExplorationStrategy::Saturation;
    let relations = LearnedRelations::new(storage, lts, learner.as_ref(), cached)?;

    let explored = match options.strategy {
        ExplorationStrategy::Saturation => {
            saturation::saturation_reachability(storage, lts, &relations, options, timing, on_iteration)
        }
        ExplorationStrategy::BreadthFirst
        | ExplorationStrategy::Chaining
        | ExplorationStrategy::Fixpoint
        | ExplorationStrategy::FixpointChaining => {
            step::step_reachability(storage, lts, &relations, options, timing, |snapshot| {
                Ok(match on_iteration(snapshot.iteration, snapshot.states) {
                    ControlFlow::Continue(()) => IterationControl::Continue,
                    ControlFlow::Break(()) => IterationControl::Stop,
                })
            })
        }
    }?;

    Ok(ReachabilityResult {
        states: explored.states,
        deadlocks: explored.deadlocks,
        complete: explored.complete,
        groups: relations.groups(lts),
        pruned: explored.pruned,
    })
}

/// Like [reachability_with_callback], but the callback sees an [ExplorationSnapshot] after every
/// iteration and can also [restart](IterationControl::Restart) the exploration from the initial
/// state with a set of states that must not be expanded.
///
/// The learned relations are kept over restarts, so with [ReachabilityOptions::cached] a restart
/// only learns the transitions of states that were not expanded before; re-exploring the rest only
/// costs relational products. Without caching every restart learns everything again.
///
/// The callback is also called after the iteration that reaches the fixpoint, with an empty
/// [frontier](ExplorationSnapshot::frontier), so it can still restart the exploration then.
///
/// Saturation has no frontier to prune, so [ExplorationStrategy::Saturation] and
/// [ReachabilityOptions::saturation_rounds] are rejected.
pub fn reachability_with_restarts<L, F>(
    storage: &L::Backend,
    lts: &L,
    options: &ReachabilityOptions,
    timing: &Timing,
    on_iteration: F,
) -> Result<ReachabilityResult<L::Backend>, MercError>
where
    L: SymbolicLPS + Sync,
    F: FnMut(&ExplorationSnapshot<'_, L::Backend>) -> Result<IterationControl<L::Backend>, MercError>,
{
    if options.strategy == ExplorationStrategy::Saturation || options.saturation_rounds.is_some() {
        return Err("reachability with restarts does not support the saturation strategy".into());
    }

    let learner = lts.group_learner(storage);
    let relations = LearnedRelations::new(storage, lts, learner.as_ref(), options.cached)?;
    let explored = step::step_reachability(storage, lts, &relations, options, timing, on_iteration)?;

    Ok(ReachabilityResult {
        states: explored.states,
        deadlocks: explored.deadlocks,
        complete: explored.complete,
        groups: relations.groups(lts),
        pruned: explored.pruned,
    })
}

/// Removes from `deadlocks` every state that has a transition into `todo1` with `relation`, i.e.
/// every state that is not actually a deadlock with respect to that group. Uses the relational
/// predecessor (the inverse of the relational product) restricted to the current deadlock candidates.
pub(crate) fn remove_states_with_successor<O: LddOps + ?Sized>(
    ops: &O,
    todo1: &O::Ldd,
    relation: &O::Ldd,
    meta: &O::Ldd,
    deadlocks: &O::Ldd,
) -> Result<O::Ldd, MercError> {
    let with_successor = ops.relational_predecessors(todo1, relation, meta, deadlocks)?;
    ops.difference(deadlocks, &with_successor)
}

#[cfg(test)]
mod tests;
