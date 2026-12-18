use std::time::Duration;
use std::time::Instant;

use log::debug;
use log::info;
use mcrl2::DataRewriter;
use mcrl2::SrfPbes;
use merc_symbolic::ExplorationSnapshot;
use merc_symbolic::ExplorationStrategy;
use merc_symbolic::ExploredGroup;
use merc_symbolic::IterationControl;
use merc_symbolic::LddBackend;
use merc_symbolic::OxiddBackend;
use merc_symbolic::ReachabilityOptions;
use merc_symbolic::SymbolicLPS;
use merc_symbolic::SymbolicLps;
use merc_symbolic::SymbolicLpsOptions;
use merc_symbolic::Value;
use merc_symbolic::VariableOrder;
use merc_symbolic::reachability_with_options;
use merc_symbolic::reachability_with_restarts;
use merc_utilities::MercError;
use merc_utilities::Timing;
use merc_vpg::ExtendedParityGame;
use merc_vpg::LayeredStrategy;
use merc_vpg::PartialSolver;
use merc_vpg::Player;
use merc_vpg::Priority;
use merc_vpg::SymbolicParityGame;
use merc_vpg::SymbolicSolution;
use merc_vpg::run_partial_solver;

use crate::explore_srf::PbesSrfLps;

/// How to split the summand conditions of an SRF PBES before symbolic exploration, mirroring the
/// levels of mCRL2's `pbessolvesymbolic --split-conditions-unsafe`. Splitting yields more summands
/// with fewer dependencies each, and so smaller transition groups; PBESs tend to have large
/// summands.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, clap::ValueEnum)]
pub enum SplitConditions {
    /// Do not split conditions.
    None,

    /// Split a disjunctive condition `c1 || c2` into a summand per disjunct (level 1). This never
    /// changes the game, and is cheap.
    #[default]
    Disjunctive,

    /// Also split a conjunctive condition `c1 && c2` of a summand without summation variables, by
    /// introducing an equation per conjunct (level 2). This weakens the guards and introduces more
    /// reachable BES equations; a conjunct that is rewritten without the others can fail to rewrite
    /// to true or false when the data equations are not sufficiently complete.
    Conjunctive,

    /// Like [`Self::Conjunctive`], but every conjunct escapes to `X_true`/`X_false` instead of
    /// getting its own equation (level 3), so that even more states can become reachable.
    ConjunctiveEscape,
}

impl SplitConditions {
    /// Splits the conditions of `srf`, whose parameters must be unified.
    pub fn apply(self, srf: &mut SrfPbes) -> Result<(), MercError> {
        let granularity = match self {
            Self::None => return Ok(()),
            Self::Disjunctive => 1,
            Self::Conjunctive => 2,
            Self::ConjunctiveEscape => 3,
        };
        debug_assert!(
            srf.is_unified(),
            "conditions must be split after unifying the parameters"
        );
        srf.split_conditions(granularity)
    }
}

/// A PBES explored symbolically into the ingredients of a parity game.
pub struct SymbolicPbes<B: LddBackend = OxiddBackend> {
    /// The reachable states (BES equations).
    pub vertices: B::Ldd,

    /// The encoded initial state.
    pub initial_vertex: B::Ldd,

    /// Reachable states without an enabled summand.
    pub sinks: B::Ldd,

    /// The symbolic parity game built from `vertices`, `initial_vertex`'s owner/priority partition
    /// and the transition groups learned during exploration.
    ///
    /// `None` when the exploration was aborted because `decided` already decides `initial_vertex`,
    /// see [`OnTheFlyOptions`]; there is nothing left to solve then.
    pub game: Option<SymbolicParityGame<B>>,

    /// The vertices whose outgoing edges are not all in `game`: the vertices that were not expanded
    /// because of [`OnTheFlyOptions::prune_todo_set`], otherwise empty.
    pub unexpanded: B::Ldd,

    /// The vertices decided during exploration, a sound seed for solving `game` that covers
    /// `unexpanded`. Empty without [`OnTheFlyOptions`].
    pub decided: SymbolicSolution<B>,
}

/// How to decide vertices during symbolic exploration.
///
/// Once in a while the game explored so far is given to a partial solver. The vertices it decides
/// seed the final solve, and the exploration is aborted as soon as the initial vertex is decided.
///
/// With [`Self::prune_todo_set`], the exploration also restarts from the initial vertex whenever
/// new vertices are decided, keeping the learned transitions, and never expands a decided vertex;
/// whatever was reachable only through decided vertices is then no longer explored. Nothing
/// restarts when no new vertex was decided.
#[derive(Clone, Copy, Debug)]
pub struct OnTheFlyOptions {
    /// The partial solver to run.
    pub solver: PartialSolver,

    /// Whether to use the `_within_safe_vertices` variants of the partial solvers.
    pub within_safe_vertices: bool,

    /// Whether to restart the exploration without expanding the decided vertices, see [`Self`].
    pub prune_todo_set: bool,

    /// The minimal exploration time between two runs of the partial solver. The solver also waits
    /// for at least as long as its previous run took, so it takes at most about half of the time.
    pub min_interval: Duration,

    /// Whether the final game must be complete, e.g. to verify a strategy on it or to write it: the
    /// exploration then continues after the initial vertex is decided, and once a pruned exploration
    /// is done it restarts once more without pruning, so that every vertex is expanded.
    pub complete_game: bool,
}

/// Explores a PBES in SRF normal form into a symbolic parity game, using LDD-based reachability.
///
/// State vectors have layout `[equation_index, param_0, …, param_{n-1}]`. The summand machinery
/// (equation-index gating via `prepare`, condition enumeration, read/write positions) is reused
/// from the explicit [`PbesSrfLps`] through the generic [`SymbolicLps`] adapter, shared with LPS
/// symbolic exploration.
///
/// The `encoding` decides how the equations are distributed over the transition groups and in
/// which order their parameters are stored. `options` selects how the transition groups are
/// applied, as for LPS symbolic exploration. With [`ReachabilityOptions::cached`] every group
/// remembers the parameter values it has already learned successors for and only enumerates the
/// new ones: this trades memory for enumeration work and does not change the learned relations.
///
/// Without an explicit variable order ([`VariableOrder::None`]) the equation index is stored at the
/// last level. Every summand reads the equation index, so at the first level it would be the top
/// position of every transition group, and saturation would then fire all groups at the root and
/// lose its locality. Any other order is used as given.
///
/// With `on_the_fly`, vertices are decided during the exploration, see [`OnTheFlyOptions`]; this
/// does not support saturation. Pruning the todo set always caches the learned relations, since
/// every restart would otherwise learn everything again.
///
/// Deadlocks are always detected, regardless of [`ReachabilityOptions::detect_deadlocks`]: the
/// states without successors become the sinks of the game.
///
/// Builds the game from the interning of the same `SymbolicLps` that reachability ran with; the
/// value → equation-index mapping is only valid for that one `SymbolicLps` and must not be
/// recombined with states obtained from a different one.
#[allow(clippy::too_many_arguments)]
pub fn explore_pbes_symbolic_game<B: LddBackend>(
    storage: &B,
    srf_pbes: SrfPbes,
    rewriter: DataRewriter,
    encoding: &SymbolicLpsOptions,
    options: &ReachabilityOptions,
    compute_strategy: bool,
    on_the_fly: Option<OnTheFlyOptions>,
    timing: &Timing,
) -> Result<SymbolicPbes<B>, MercError> {
    if on_the_fly.is_some() && options.strategy == ExplorationStrategy::Saturation {
        return Err("deciding vertices during exploration is not supported with the saturation strategy".into());
    }

    let lps = PbesSrfLps::new(srf_pbes, rewriter)?;
    let encoding = srf_encoding(&lps, encoding);
    let symbolic = SymbolicLps::with_options(storage, lps, &encoding)?;
    debug!("{symbolic:?}");

    // `with_options` wraps the LPS in a `PermutedLps` to realise the variable order, so the equation
    // index (position 0 of the unpermuted state vector) is not necessarily at level 0.
    let level = symbolic.lps().position_of(0);

    // The equations interned so far determine the owner and priority of the vertices; the
    // interning grows during exploration, so this is recomputed for every game.
    let build_game = |groups: &[ExploredGroup<B>], vertices: &B::Ldd| {
        let info = symbolic.lps().inner().equation_info();
        let blocks: Vec<(Value, Player, Priority)> = symbolic
            .interning()
            .values(level)
            .into_iter()
            .enumerate()
            .map(|(value, equation)| (value as Value, info[equation].player, info[equation].priority))
            .collect();

        SymbolicParityGame::from_block_index(storage, groups, vertices.clone(), level, &blocks, compute_strategy)
    };

    let options = ReachabilityOptions {
        detect_deadlocks: true,
        cached: options.cached || on_the_fly.is_some_and(|on_the_fly| on_the_fly.prune_todo_set),
        ..*options
    };

    let empty = storage.empty_set();
    let mut decided = SymbolicSolution {
        winning: [empty.clone(), empty],
        strategy: LayeredStrategy::empty_pair(compute_strategy),
    };
    let result = match on_the_fly {
        None => reachability_with_options(storage, &symbolic, &options, timing)?,
        Some(on_the_fly) => {
            let mut on_the_fly = OnTheFly::new(on_the_fly, symbolic.initial_state().clone(), storage);
            let result = reachability_with_restarts(storage, &symbolic, &options, timing, |snapshot| {
                on_the_fly.on_iteration(snapshot, &build_game, &mut decided, timing)
            })?;
            info!(
                "decided {} vertices during exploration with {} solver run(s)",
                storage.len_cached(
                    &storage.union(&decided.winning[0], &decided.winning[1])?,
                    &mut B::LenCache::default()
                ),
                on_the_fly.runs
            );
            result
        }
    };

    let sinks = result
        .deadlocks
        .expect("detect_deadlocks was requested, so deadlocks must be Some");

    // The exploration only stops early once the initial vertex is decided: then the solve is done.
    let (game, unexpanded) = if result.complete {
        (Some(build_game(&result.groups, &result.states)?), result.pruned)
    } else {
        debug_assert!(decided.winner(storage, symbolic.initial_state()).is_some());
        (None, result.states.clone())
    };
    for winning in &mut decided.winning {
        *winning = storage.intersection(winning, &result.states)?;
    }

    Ok(SymbolicPbes {
        vertices: result.states,
        initial_vertex: symbolic.initial_state().clone(),
        sinks,
        game,
        unexpanded,
        decided,
    })
}

/// The state of deciding vertices during exploration, kept over restarts; see [`OnTheFlyOptions`].
struct OnTheFly<'a, B: LddBackend> {
    storage: &'a B,
    options: OnTheFlyOptions,
    initial_vertex: B::Ldd,

    /// When the last solver run ended, and how long it took.
    last_end: Instant,
    last_duration: Duration,

    /// The number of solver runs.
    runs: usize,

    /// Whether the exploration only continues to complete the game (for
    /// [`OnTheFlyOptions::complete_game`]), without running the solver any more.
    finishing: bool,
}

impl<'a, B: LddBackend> OnTheFly<'a, B> {
    fn new(options: OnTheFlyOptions, initial_vertex: B::Ldd, storage: &'a B) -> Self {
        Self {
            storage,
            options,
            initial_vertex,
            last_end: Instant::now(),
            last_duration: Duration::ZERO,
            runs: 0,
            finishing: false,
        }
    }

    /// Decides what the exploration does after an iteration, running the partial solver on the game
    /// explored so far when it is due and extending `decided` with its result.
    fn on_iteration(
        &mut self,
        snapshot: &ExplorationSnapshot<'_, B>,
        build_game: &impl Fn(&[ExploredGroup<B>], &B::Ldd) -> Result<SymbolicParityGame<B>, MercError>,
        decided: &mut SymbolicSolution<B>,
        timing: &Timing,
    ) -> Result<IterationControl<B>, MercError> {
        let storage = self.storage;
        if self.finishing {
            return Ok(IterationControl::Continue);
        }

        if storage.is_empty(snapshot.frontier) {
            // The exploration is done; the final solve uses the decided vertices.
            return Ok(if self.options.complete_game {
                self.finish(snapshot)
            } else {
                IterationControl::Continue
            });
        }

        let wait = self.last_duration.max(self.options.min_interval);
        if self.last_end.elapsed() < wait {
            return Ok(IterationControl::Continue);
        }

        let start = Instant::now();
        let before = storage.union(&decided.winning[0], &decided.winning[1])?;

        let solution = timing.measure("partial solve", || -> Result<SymbolicSolution<B>, MercError> {
            let game = build_game(&snapshot.groups(), snapshot.states)?;
            let sinks = snapshot
                .deadlocks
                .expect("detect_deadlocks was requested, so deadlocks must be Some")
                .clone();
            let epg = ExtendedParityGame::new(game, self.initial_vertex.clone(), sinks);

            // The seed only contains decided vertices of the current game; its strategies are kept
            // whole, since they only ever grow.
            let seed = SymbolicSolution {
                winning: [
                    storage.intersection(&decided.winning[0], snapshot.states)?,
                    storage.intersection(&decided.winning[1], snapshot.states)?,
                ],
                strategy: decided.strategy.clone(),
            };
            run_partial_solver(
                self.options.solver,
                self.options.within_safe_vertices,
                &epg,
                &snapshot.unexpanded()?,
                seed,
            )
        })?;
        // Vertices decided earlier that are not reached since the last restart stay decided: they
        // can be reached again later and must not be expanded then.
        let SymbolicSolution { winning, strategy } = solution;
        decided.winning = [
            storage.union(&winning[0], &decided.winning[0])?,
            storage.union(&winning[1], &decided.winning[1])?,
        ];
        decided.strategy = strategy;
        let after = storage.union(&decided.winning[0], &decided.winning[1])?;

        self.runs += 1;
        self.last_duration = start.elapsed();
        self.last_end = Instant::now();
        info!(
            "partial solver run {} took {:.2?}: {} vertices decided, {} explored",
            self.runs,
            self.last_duration,
            storage.len_cached(&after, &mut B::LenCache::default()),
            storage.len_cached(snapshot.states, &mut B::LenCache::default()),
        );

        if decided.winner(storage, &self.initial_vertex).is_some() {
            info!("the initial vertex is decided during exploration");
            return Ok(if self.options.complete_game {
                self.finish(snapshot)
            } else {
                IterationControl::Stop
            });
        }

        Ok(if self.options.prune_todo_set && after != before {
            IterationControl::Restart(after)
        } else {
            IterationControl::Continue
        })
    }

    /// Stops running the solver and completes the game, see [`OnTheFlyOptions::complete_game`]: a
    /// pruned exploration restarts once more without pruning, otherwise the exploration continues.
    fn finish(&mut self, snapshot: &ExplorationSnapshot<'_, B>) -> IterationControl<B> {
        self.finishing = true;
        if snapshot.restarts > 0 {
            info!("restarting the exploration without pruning to complete the game");
            IterationControl::Restart(self.storage.empty_set())
        } else {
            IterationControl::Continue
        }
    }
}

/// Explores a PBES in SRF normal form using symbolic LDD-based reachability, returning only the
/// reachable states.
///
/// Unlike [`explore_pbes_symbolic_game`] this builds no game and does not compute the sinks, unless
/// [`ReachabilityOptions::detect_deadlocks`] is set. The arguments are as for
/// [`explore_pbes_symbolic_game`].
pub fn explore_pbes_symbolic<B: LddBackend>(
    storage: &B,
    srf_pbes: SrfPbes,
    rewriter: DataRewriter,
    encoding: &SymbolicLpsOptions,
    options: &ReachabilityOptions,
    timing: &Timing,
) -> Result<B::Ldd, MercError> {
    let lps = PbesSrfLps::new(srf_pbes, rewriter)?;
    let encoding = srf_encoding(&lps, encoding);
    let symbolic = SymbolicLps::with_options(storage, lps, &encoding)?;
    debug!("{symbolic:?}");

    Ok(reachability_with_options(storage, &symbolic, options, timing)?.states)
}

/// Returns `encoding` for the symbolic exploration of `lps`: the default order ([`VariableOrder::None`]) is
/// replaced by [`equation_index_last`].
fn srf_encoding(lps: &PbesSrfLps, encoding: &SymbolicLpsOptions) -> SymbolicLpsOptions {
    let mut encoding = encoding.clone();
    if encoding.order == VariableOrder::None {
        encoding.order = equation_index_last(1 + lps.num_params());
    }
    encoding
}

/// Returns the order of `num_positions` positions that stores the equation index (position 0) at the last level
/// and keeps the parameters in their order, i.e. `1 2 … n-1 0`.
fn equation_index_last(num_positions: usize) -> VariableOrder {
    VariableOrder::Explicit((1..num_positions).chain([0]).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_equation_index_last() {
        assert_eq!(equation_index_last(4), VariableOrder::Explicit(vec![1, 2, 3, 0]));

        // Without parameters only the equation index remains.
        assert_eq!(equation_index_last(1), VariableOrder::Explicit(vec![0]));
    }
}
