use std::ops::ControlFlow;

use merc_symbolic::LddBackend;
use merc_utilities::MercError;

use crate::ExtendedParityGame;
use crate::LayeredStrategy;
use crate::Player;
use crate::symbolic::AttractorProgress;
use crate::symbolic::RecursionProgress;
use crate::symbolic::SymbolicParityGame;
use crate::symbolic::SymbolicSolution;
use crate::symbolic::symbolic_zielonka::includes;
use crate::symbolic::symbolic_zielonka::new_attractor_progress;
use crate::symbolic::symbolic_zielonka::new_recursion_progress;

/// The partial solvers that can decide vertices of a game whose exploration is not finished, see
/// [`run_partial_solver`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "clap", derive(clap::ValueEnum))]
pub enum PartialSolver {
    /// [`detect_solitair_cycles`]
    SolitairCycles,
    /// [`detect_forced_cycles`]
    ForcedCycles,
    /// [`detect_fatal_attractors`]
    FatalAttractors,
    /// [`partial_solve`]: Zielonka's algorithm on the safe vertices of each player.
    Zielonka,
}

/// Runs `solver` on `epg`, whose vertices in `incomplete` may have edges that are not in the game
/// yet, extending `seed`; the result is sound for every completion of the game.
///
/// This computes a partial solution for `epg.initial_vertex`: every region the solver decides is
/// propagated to the rest of the game with an attractor, and the solver returns as soon as
/// `epg.initial_vertex` is decided. Vertices that do not influence the initial vertex may remain
/// undecided even when the solver could decide them.
///
/// `within_safe_vertices` selects the `_within_safe_vertices` variants of the cycle and fatal
/// attractor detection; [`PartialSolver::Zielonka`] always restricts itself to the safe vertices.
///
/// # Panics
///
/// When `seed` tracks a strategy and `epg.game` does not compute one, or the other way around.
pub fn run_partial_solver<B: LddBackend>(
    solver: PartialSolver,
    within_safe_vertices: bool,
    epg: &ExtendedParityGame<B>,
    incomplete: &B::Ldd,
    seed: SymbolicSolution<B>,
) -> Result<SymbolicSolution<B>, MercError> {
    let attractor_progress = new_attractor_progress();
    let mode_name = if within_safe_vertices {
        " (within safe vertices)"
    } else {
        ""
    };
    log::debug!("running partial solver {solver:?}{mode_name}");

    match solver {
        PartialSolver::SolitairCycles => {
            detect_solitair_cycles_impl(epg, incomplete, within_safe_vertices, seed, &attractor_progress)
        }
        PartialSolver::ForcedCycles => {
            detect_forced_cycles_impl(epg, incomplete, within_safe_vertices, seed, &attractor_progress)
        }
        PartialSolver::FatalAttractors => {
            detect_fatal_attractors_impl(epg, incomplete, within_safe_vertices, seed, &attractor_progress)
        }
        PartialSolver::Zielonka => partial_solve(epg, incomplete, seed, &new_recursion_progress(), &attractor_progress),
    }
}

/// Which of two equivalent ways [`detect_solitair_cycles`]/[`detect_forced_cycles`]/
/// [`detect_fatal_attractors`] (and their `_within_safe_vertices` counterparts) stay sound against
/// `incomplete`'s unlearned edges. Resolved once, right after `total` is known (via
/// [`Self::resolve`]), and threaded from there as one value.
///
/// [`Self::Restricted`] is not cheaper than [`Self::Safe`]: [`Self::resolve`] pays two extra full
/// `safe_vertices` attractor fixed points up front to build it.
enum SafetyMode<B: LddBackend> {
    /// Fold `incomplete` directly into every attractor/control-predecessor call.
    Safe,
    /// Restrict the whole search up front to [`SymbolicParityGame::safe_vertices`].
    ///
    /// The safe vertices are computed against the initial `total`; the solvers intersect them
    /// with the part of `total` that is still undecided, see [`Self::search_space`].
    Restricted([B::Ldd; 2]),
}

impl<B: LddBackend> SafetyMode<B> {
    /// Resolves the mode: `Restricted` (computing both players' `safe_vertices` against `total`)
    /// when `restrict_to_safe_vertices`, else `Safe`.
    fn resolve(
        restrict_to_safe_vertices: bool,
        game: &SymbolicParityGame<B>,
        total: &B::Ldd,
        incomplete: &B::Ldd,
        attractor_progress: &AttractorProgress,
    ) -> Result<Self, MercError> {
        if restrict_to_safe_vertices {
            Ok(Self::Restricted([
                game.safe_vertices(Player::Even, total, incomplete, attractor_progress)?,
                game.safe_vertices(Player::Odd, total, incomplete, attractor_progress)?,
            ]))
        } else {
            Ok(Self::Safe)
        }
    }

    /// The vertices of the undecided `total` in which a dominion of `alpha` is searched.
    ///
    /// Intersecting the safe vertices with a `total` from which attractor-closed winning regions
    /// have been removed stays sound: such a `total` is a trap for the player whose region was
    /// removed, so a dominion found inside it is a dominion of the whole game.
    fn search_space(&self, m: &B, alpha: Player, total: &B::Ldd) -> Result<B::Ldd, MercError> {
        match self {
            Self::Safe => Ok(total.clone()),
            Self::Restricted(safe) => Ok(m.intersection(&safe[alpha.to_index()], total)?),
        }
    }
}

/// Propagates the region `won`, decided for `alpha` by a partial solver, to the rest of the game:
/// adds the `alpha`-attractor of `won` within `total` to `winning[alpha]`, together with
/// `won_strategy` and the attractor strategy, and removes it from `total` (updating `vplayer`).
///
/// The attractor folds in `incomplete`, so it is sound for every completion of the game. Returns
/// [`ControlFlow::Break`] when `epg.initial_vertex` is decided, after which `total` and `vplayer` are
/// left unchanged.
///
/// Removing an attractor keeps `total` a subgame in which the solvers can continue: it is a trap
/// for `alpha`, so dominions of either player found in it are dominions of the whole game. It also
/// keeps the sources of the strategies disjoint, as [`SymbolicSolution`] requires: the sources of
/// `won_strategy` must be in `won`, which is in `total`, and `total` has no vertices that are won.
#[allow(clippy::too_many_arguments)]
fn propagate_solution<B: LddBackend>(
    epg: &ExtendedParityGame<B>,
    alpha: Player,
    won: &B::Ldd,
    won_strategy: Option<LayeredStrategy<B>>,
    incomplete: &B::Ldd,
    total: &mut B::Ldd,
    vplayer: &mut [B::Ldd; 2],
    winning: &mut [B::Ldd; 2],
    strategy: &mut [Option<LayeredStrategy<B>>; 2],
    attractor_progress: &AttractorProgress,
) -> Result<ControlFlow<()>, MercError> {
    let game = &epg.game;
    let m = game.manager();
    if m.is_empty(won) {
        return Ok(ControlFlow::Continue(()));
    }

    let i = alpha.to_index();

    let (attracted, attr_layers) = game.attractor(alpha, won, total, vplayer, Some(incomplete), attractor_progress)?;

    winning[i] = m.union(&winning[i], &attracted)?;
    if let Some(strategy) = &mut strategy[i] {
        strategy.append(won_strategy.expect("compute_strategy is set"));
        strategy.push_attractor(attr_layers.expect("compute_strategy is set"));
    }

    if includes(m, &attracted, &epg.initial_vertex)? {
        return Ok(ControlFlow::Break(()));
    }

    *total = m.difference(total, &attracted)?;
    *vplayer = game.players(total)?;
    Ok(ControlFlow::Continue(()))
}

/// Computes a partial solution for `epg.initial_vertex`, using
/// [`SymbolicParityGame::compute_total_graph`] and a `zielonka` call per player, restricted to the
/// *safe* vertices of that player.
///
/// The region each `zielonka` call wins for its player is propagated to the rest of the game with
/// an attractor, and the second call only considers the vertices that are still undecided.
///
/// Extends `partial_solution` rather than replacing it, and returns early once
/// `epg.initial_vertex` is resolved; sound but not necessarily complete, so a real subset of
/// `epg.game.vertices()` going unresolved is expected, not a bug.
///
/// # Panics
///
/// When `partial_solution` tracks a strategy and `epg.game` does not compute one, or the other way
/// around.
pub fn partial_solve<B: LddBackend>(
    epg: &ExtendedParityGame<B>,
    incomplete: &B::Ldd,
    partial_solution: SymbolicSolution<B>,
    recursion_progress: &RecursionProgress,
    attractor_progress: &AttractorProgress,
) -> Result<SymbolicSolution<B>, MercError> {
    assert_tracks_strategy(&epg.game, &partial_solution);
    let SymbolicSolution {
        mut winning,
        mut strategy,
    } = partial_solution;

    let mut total =
        match epg.total_graph_with_early_exit(incomplete, &mut winning, &mut strategy, attractor_progress)? {
            ControlFlow::Break(solution) => return Ok(solution),
            ControlFlow::Continue(total) => total,
        };
    let game = &epg.game;
    let mut vplayer = game.players(&total)?;

    for alpha in [Player::Even, Player::Odd] {
        let i = alpha.to_index();

        // Only the region won by `alpha` is sound: the opponent may escape the safe vertices of
        // `alpha` along edges that are not known yet.
        let safe = game.safe_vertices(alpha, &total, incomplete, attractor_progress)?;
        let mut solution = game.zielonka(&safe, recursion_progress, attractor_progress)?;

        if propagate_solution(
            epg,
            alpha,
            &solution.winning[i],
            solution.strategy[i].take(),
            incomplete,
            &mut total,
            &mut vplayer,
            &mut winning,
            &mut strategy,
            attractor_progress,
        )?
        .is_break()
        {
            break;
        }
    }

    Ok(SymbolicSolution { winning, strategy })
}

/// Detects "solitair" winning cycles: a set `U` of vertices all owned by `alpha`, each with at
/// least one edge staying inside `U`, so `alpha` can simply choose to loop inside `U` forever
/// (winning it outright, since `U` only ever contains vertices at `alpha`'s own parity).
///
/// Computes a partial solution for `epg.initial_vertex`: each cycle is propagated to the rest of
/// the game with an attractor, and the detection returns as soon as `epg.initial_vertex` is
/// decided. Extends `partial_solution` rather than replacing it.
///
/// Folds `incomplete` directly into every attractor call — see
/// [`detect_solitair_cycles_within_safe_vertices`] for the variant that instead restricts the
/// whole search up front to the safe vertices of each player.
///
/// # Panics
///
/// When `partial_solution` tracks a strategy and `epg.game` does not compute one, or the other way
/// around.
pub fn detect_solitair_cycles<B: LddBackend>(
    epg: &ExtendedParityGame<B>,
    incomplete: &B::Ldd,
    partial_solution: SymbolicSolution<B>,
    attractor_progress: &AttractorProgress,
) -> Result<SymbolicSolution<B>, MercError> {
    detect_solitair_cycles_impl(epg, incomplete, false, partial_solution, attractor_progress)
}

/// Like [`detect_solitair_cycles`], but restricts the search for cycles up front to
/// [`SymbolicParityGame::safe_vertices`] instead of folding `incomplete` directly into every
/// attractor call. This finds the same dominion, at a higher up-front cost (two extra full
/// `safe_vertices` attractor fixed points), rather than a different (cheaper or more
/// conservative) one.
///
/// Computes a partial solution for `epg.initial_vertex`, as [`detect_solitair_cycles`] does; the
/// cycles found are propagated with an attractor over the whole undecided game, not only over the
/// safe vertices.
pub fn detect_solitair_cycles_within_safe_vertices<B: LddBackend>(
    epg: &ExtendedParityGame<B>,
    incomplete: &B::Ldd,
    partial_solution: SymbolicSolution<B>,
    attractor_progress: &AttractorProgress,
) -> Result<SymbolicSolution<B>, MercError> {
    detect_solitair_cycles_impl(epg, incomplete, true, partial_solution, attractor_progress)
}

fn detect_solitair_cycles_impl<B: LddBackend>(
    epg: &ExtendedParityGame<B>,
    incomplete: &B::Ldd,
    restrict_to_safe_vertices: bool,
    partial_solution: SymbolicSolution<B>,
    attractor_progress: &AttractorProgress,
) -> Result<SymbolicSolution<B>, MercError> {
    assert_tracks_strategy(&epg.game, &partial_solution);
    let SymbolicSolution {
        mut winning,
        mut strategy,
    } = partial_solution;

    let mut total =
        match epg.total_graph_with_early_exit(incomplete, &mut winning, &mut strategy, attractor_progress)? {
            ControlFlow::Break(solution) => return Ok(solution),
            ControlFlow::Continue(total) => total,
        };
    let game = &epg.game;
    let m = game.manager();

    let mut vplayer = game.players(&total)?;
    let mode = SafetyMode::resolve(restrict_to_safe_vertices, game, &total, incomplete, attractor_progress)?;

    for alpha in [Player::Even, Player::Odd] {
        let i = alpha.to_index();

        // Recomputed for every player, since `total` shrinks when a cycle is accepted.
        let parity = game.parity(&total)?;

        let mut u = m.empty_set();
        let mut u_next = m.intersection(&parity[i], &vplayer[i])?;
        u_next = m.intersection(&u_next, &mode.search_space(m, alpha, &total)?)?;

        while u != u_next {
            u = u_next.clone();
            u_next = game.predecessors(&u, &u)?;
        }

        if accept_cycle(
            epg,
            alpha,
            &u,
            incomplete,
            &mut total,
            &mut vplayer,
            &mut winning,
            &mut strategy,
            attractor_progress,
        )?
        .is_break()
        {
            break;
        }
    }

    Ok(SymbolicSolution { winning, strategy })
}

/// Detects "forced" winning cycles: a set `U` of vertices (any owner) such that `alpha` can
/// *force* play to stay inside `U` forever regardless of what its opponent does — unlike
/// [`detect_solitair_cycles`], `U` is not restricted to `alpha`'s own vertices, so an
/// opponent-owned vertex only joins `U` once every one of its edges is proven to stay inside.
///
/// Computes a partial solution for `epg.initial_vertex`: each cycle is propagated to the rest of
/// the game with an attractor, and the detection returns as soon as `epg.initial_vertex` is
/// decided. Extends `partial_solution` rather than replacing it.
///
/// Folds `incomplete` directly into every attractor/control-predecessor call — see
/// [`detect_forced_cycles_within_safe_vertices`] for the variant that instead restricts the whole
/// search up front to the safe vertices of each player.
///
/// # Panics
///
/// When `partial_solution` tracks a strategy and `epg.game` does not compute one, or the other way
/// around.
pub fn detect_forced_cycles<B: LddBackend>(
    epg: &ExtendedParityGame<B>,
    incomplete: &B::Ldd,
    partial_solution: SymbolicSolution<B>,
    attractor_progress: &AttractorProgress,
) -> Result<SymbolicSolution<B>, MercError> {
    detect_forced_cycles_impl(epg, incomplete, false, partial_solution, attractor_progress)
}

/// Like [`detect_forced_cycles`], but restricts the search for cycles up front to
/// [`SymbolicParityGame::safe_vertices`] instead of folding `incomplete` directly into every
/// control-predecessor call. This finds the same dominion, at a higher up-front cost, rather than
/// a different (cheaper or more conservative) one.
///
/// Computes a partial solution for `epg.initial_vertex`, as [`detect_forced_cycles`] does; the
/// cycles found are propagated with an attractor over the whole undecided game, not only over the
/// safe vertices.
pub fn detect_forced_cycles_within_safe_vertices<B: LddBackend>(
    epg: &ExtendedParityGame<B>,
    incomplete: &B::Ldd,
    partial_solution: SymbolicSolution<B>,
    attractor_progress: &AttractorProgress,
) -> Result<SymbolicSolution<B>, MercError> {
    detect_forced_cycles_impl(epg, incomplete, true, partial_solution, attractor_progress)
}

fn detect_forced_cycles_impl<B: LddBackend>(
    epg: &ExtendedParityGame<B>,
    incomplete: &B::Ldd,
    restrict_to_safe_vertices: bool,
    partial_solution: SymbolicSolution<B>,
    attractor_progress: &AttractorProgress,
) -> Result<SymbolicSolution<B>, MercError> {
    assert_tracks_strategy(&epg.game, &partial_solution);
    let SymbolicSolution {
        mut winning,
        mut strategy,
    } = partial_solution;

    let mut total =
        match epg.total_graph_with_early_exit(incomplete, &mut winning, &mut strategy, attractor_progress)? {
            ControlFlow::Break(solution) => return Ok(solution),
            ControlFlow::Continue(total) => total,
        };
    let game = &epg.game;
    let m = game.manager();

    let mut vplayer = game.players(&total)?;
    let mode = SafetyMode::resolve(restrict_to_safe_vertices, game, &total, incomplete, attractor_progress)?;

    for alpha in [Player::Even, Player::Odd] {
        let i = alpha.to_index();

        // Recomputed for every player, since `total` shrinks when a cycle is accepted.
        let parity = game.parity(&total)?;
        let search_space = mode.search_space(m, alpha, &total)?;

        let mut u = m.empty_set();
        let mut u_next = m.intersection(&parity[i], &search_space)?;

        while u != u_next {
            u = u_next.clone();
            u_next = match &mode {
                SafetyMode::Safe => m.intersection(
                    &u,
                    &game.control_predecessors_within(alpha, &u, &total, &vplayer, Some(incomplete))?,
                )?,
                SafetyMode::Restricted(_) => m.intersection(
                    &u,
                    &game.control_predecessors_within(alpha, &u, &search_space, &vplayer, None)?,
                )?,
            };
        }

        if accept_cycle(
            epg,
            alpha,
            &u,
            incomplete,
            &mut total,
            &mut vplayer,
            &mut winning,
            &mut strategy,
            attractor_progress,
        )?
        .is_break()
        {
            break;
        }
    }

    Ok(SymbolicSolution { winning, strategy })
}

/// Records `U` as won by `alpha`, with the strategy piece `[U, U]` (every vertex of `alpha` in `U`
/// has an edge staying in `U`), and propagates it to the rest of the game with
/// [`propagate_solution`].
///
/// Shared by [`detect_solitair_cycles_impl`] and [`detect_forced_cycles_impl`],
/// which differ only in how they compute `u`, not in what happens once they
/// have it.
#[allow(clippy::too_many_arguments)]
fn accept_cycle<B: LddBackend>(
    epg: &ExtendedParityGame<B>,
    alpha: Player,
    u: &B::Ldd,
    incomplete: &B::Ldd,
    total: &mut B::Ldd,
    vplayer: &mut [B::Ldd; 2],
    winning: &mut [B::Ldd; 2],
    strategy: &mut [Option<LayeredStrategy<B>>; 2],
    attractor_progress: &AttractorProgress,
) -> Result<ControlFlow<()>, MercError> {
    let cycle_strategy = epg.game.compute_strategy().then(|| {
        let mut strategy = LayeredStrategy::new();
        strategy.allow_moves(u.clone(), u.clone());
        strategy
    });

    propagate_solution(
        epg,
        alpha,
        u,
        cycle_strategy,
        incomplete,
        total,
        vplayer,
        winning,
        strategy,
        attractor_progress,
    )
}

/// Detects fatal attractors: for each priority `c`, searches for a set of
/// priority-`c` vertices that `alpha = Player::from_priority(c)` can force play
/// to always return to — winning `alpha` the whole attractor into that set.
///
/// Computes a partial solution for `epg.initial_vertex`: each fatal attractor is propagated to the
/// rest of the game with an attractor, and the detection returns as soon as `epg.initial_vertex`
/// is decided. Extends `partial_solution` rather than replacing it.
///
/// When the game computes strategies, a fatal attractor `Z ⊇ X` adds the layers of the monotone
/// attractor `[X, M₁, …]`, which keep play returning to `X` through priorities at most `c`, and the
/// layers of the attractor into `Z`. Only vertices that are still undecided get these moves, so every
/// play only moves into regions claimed earlier and eventually stays in one.
///
/// # Panics
///
/// When `partial_solution` tracks a strategy and `epg.game` does not compute one, or the other way
/// around.
pub fn detect_fatal_attractors<B: LddBackend>(
    epg: &ExtendedParityGame<B>,
    incomplete: &B::Ldd,
    partial_solution: SymbolicSolution<B>,
    attractor_progress: &AttractorProgress,
) -> Result<SymbolicSolution<B>, MercError> {
    detect_fatal_attractors_impl(epg, incomplete, false, partial_solution, attractor_progress)
}

/// Like [`detect_fatal_attractors`], but searches for fatal attractors only within the safe
/// vertices of each player. Computes a partial solution for `epg.initial_vertex` in the same
/// way; the fatal attractors found are propagated over the whole undecided game, not only over
/// the safe vertices.
pub fn detect_fatal_attractors_within_safe_vertices<B: LddBackend>(
    epg: &ExtendedParityGame<B>,
    incomplete: &B::Ldd,
    partial_solution: SymbolicSolution<B>,
    attractor_progress: &AttractorProgress,
) -> Result<SymbolicSolution<B>, MercError> {
    detect_fatal_attractors_impl(epg, incomplete, true, partial_solution, attractor_progress)
}

fn detect_fatal_attractors_impl<B: LddBackend>(
    epg: &ExtendedParityGame<B>,
    incomplete: &B::Ldd,
    restrict_to_safe_vertices: bool,
    partial_solution: SymbolicSolution<B>,
    attractor_progress: &AttractorProgress,
) -> Result<SymbolicSolution<B>, MercError> {
    assert_tracks_strategy(&epg.game, &partial_solution);
    let SymbolicSolution {
        mut winning,
        mut strategy,
    } = partial_solution;

    let mut total =
        match epg.total_graph_with_early_exit(incomplete, &mut winning, &mut strategy, attractor_progress)? {
            ControlFlow::Break(solution) => return Ok(solution),
            ControlFlow::Continue(total) => total,
        };
    let game = &epg.game;
    let m = game.manager();

    let mut vplayer = game.players(&total)?;
    let mode = SafetyMode::resolve(restrict_to_safe_vertices, game, &total, incomplete, attractor_progress)?;

    // Ascending order: from least to most significant priority.
    for (&priority, block) in game.priorities() {
        let alpha = Player::from_priority(priority);
        let search_space = mode.search_space(m, alpha, &total)?;

        // Restricting the target to `search_space` up front saves a wasted
        // `monotone_attractor` fixpoint.
        let mut x = m.intersection(block, &search_space)?;
        let mut y = m.empty_set();

        while !m.is_empty(&x) && x != y {
            y = x.clone();
            let (z, monotone_layers) = game.monotone_attractor(
                &x,
                alpha,
                priority,
                &search_space,
                &vplayer,
                matches!(mode, SafetyMode::Safe).then_some(incomplete),
                None,
            )?;

            if includes(m, &z, &x)? {
                let monotone_strategy = monotone_layers.map(|layers| {
                    let mut strategy = LayeredStrategy::new();
                    strategy.push_attractor(layers);
                    strategy
                });
                if propagate_solution(
                    epg,
                    alpha,
                    &z,
                    monotone_strategy,
                    incomplete,
                    &mut total,
                    &mut vplayer,
                    &mut winning,
                    &mut strategy,
                    attractor_progress,
                )?
                .is_break()
                {
                    return Ok(SymbolicSolution { winning, strategy });
                }
                break;
            }
            x = m.intersection(&x, &z)?;
        }
    }

    Ok(SymbolicSolution { winning, strategy })
}

/// Panics unless `solution` tracks a strategy for each player exactly when `game` computes one, the
/// invariant of [`SymbolicSolution`] that the detectors rely on when they add their pieces.
fn assert_tracks_strategy<B: LddBackend>(game: &SymbolicParityGame<B>, solution: &SymbolicSolution<B>) {
    for strategy in &solution.strategy {
        assert_eq!(
            strategy.is_some(),
            game.compute_strategy(),
            "partial solving: the solution must track a strategy exactly when the game computes one"
        );
    }
}
