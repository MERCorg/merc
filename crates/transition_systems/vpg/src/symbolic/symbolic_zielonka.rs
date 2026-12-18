use std::ops::ControlFlow;

use log::debug;
use log::info;
use log::trace;

use merc_io::TimeProgress;
use merc_symbolic::LddBackend;
use merc_symbolic::OxiddBackend;
use merc_symbolic::SatCount;
use merc_utilities::MercError;

use crate::LayeredStrategy;
use crate::Player;
use crate::Repeat;
use crate::SymbolicParityGame;
use crate::symbolic::AttractorProgress;
use crate::symbolic::symbolic_parity_game::num_vertices;

/// Progress reported by `zielonka`'s recursion.
pub type RecursionProgress = TimeProgress<(usize, SatCount)>;

/// The winning sets of both players in a symbolic parity game, indexed by [`Player::to_index`].
///
/// `strategy[Player::to_index()]` is `Some` exactly when the [`SymbolicParityGame`] this solution
/// is for was built with `compute_strategy: true`. The sources of the moves of a player's
/// strategy are pairwise disjoint, and a vertex of that player in its winning set is in no
/// sources only when it is a deadlock won by that player.
pub struct SymbolicSolution<B: LddBackend = OxiddBackend> {
    pub winning: [B::Ldd; 2],
    pub strategy: [Option<LayeredStrategy<B>>; 2],
}

impl<B: LddBackend> SymbolicSolution<B> {
    /// Returns an empty solution for `game`, with strategy accumulators when `game.compute_strategy()`
    /// is set.
    pub fn empty(game: &SymbolicParityGame<B>) -> Self {
        let empty = game.manager().empty_set();
        Self {
            winning: [empty.clone(), empty],
            strategy: LayeredStrategy::empty_pair(game.compute_strategy()),
        }
    }

    /// Returns the winner of `vertex`, or `None` if `vertex` was not part of the solved game.
    pub fn winner(&self, manager: &B, vertex: &B::Ldd) -> Option<Player> {
        if includes(manager, &self.winning[Player::Even.to_index()], vertex)
            .expect("LDD operation should not run out of memory")
        {
            Some(Player::Even)
        } else if includes(manager, &self.winning[Player::Odd.to_index()], vertex)
            .expect("LDD operation should not run out of memory")
        {
            Some(Player::Odd)
        } else {
            None
        }
    }
}

/// Returns whether `vertex` is a subset of `winning`, computed as `vertex \ winning = ∅` since the
/// [`LddBackend`] has no inclusion test.
pub(crate) fn includes<B: LddBackend>(manager: &B, winning: &B::Ldd, vertex: &B::Ldd) -> Result<bool, MercError> {
    Ok(manager.is_empty(&manager.difference(vertex, winning)?))
}

/// An extended parity game, which includes the initial vertex and the deadlock
/// vertices (sinks).
pub struct ExtendedParityGame<B: LddBackend = OxiddBackend> {
    /// The symbolic parity game to solve.
    pub game: SymbolicParityGame<B>,
    /// The initial vertex whose winner is sought.
    pub initial_vertex: B::Ldd,
    /// The deadlock vertices to resolve.
    pub sinks: B::Ldd,
}

impl<B: LddBackend> ExtendedParityGame<B> {
    pub fn new(game: SymbolicParityGame<B>, initial_vertex: B::Ldd, sinks: B::Ldd) -> Self {
        Self {
            game,
            initial_vertex,
            sinks,
        }
    }

    /// Computes the total graph of `self.game` with respect to `self.sinks` and the current
    /// winning sets, and returns early with the accumulated [`SymbolicSolution`] if
    /// `self.initial_vertex` is already resolved.
    pub fn total_graph_with_early_exit(
        &self,
        incomplete: &B::Ldd,
        winning: &mut [B::Ldd; 2],
        strategy: &mut [Option<LayeredStrategy<B>>; 2],
        attractor_progress: &AttractorProgress,
    ) -> Result<ControlFlow<SymbolicSolution<B>, B::Ldd>, MercError> {
        let m = self.game.manager();
        let total = self.game.compute_total_graph(
            self.game.vertices(),
            &self.sinks,
            winning,
            strategy,
            Some(incomplete),
            attractor_progress,
        )?;

        if includes(m, &winning[0], &self.initial_vertex)? || includes(m, &winning[1], &self.initial_vertex)? {
            return Ok(ControlFlow::Break(SymbolicSolution {
                winning: winning.clone(),
                strategy: strategy.clone(),
            }));
        }

        Ok(ControlFlow::Continue(total))
    }
}

/// Solves `epg.game` restricted to `epg.game.vertices()`, with `epg.sinks` as the deadlocks to
/// resolve, and returns the winner of `epg.initial_vertex` together with the winning partition.
///
/// When `allow_early_termination` is true, the solver will terminate as soon as
/// `epg.initial_vertex` is resolved.
pub fn solve_symbolic_zielonka<B: LddBackend>(
    epg: &ExtendedParityGame<B>,
    allow_early_termination: bool,
) -> Result<(Player, SymbolicSolution<B>), MercError> {
    solve_symbolic_zielonka_from(epg, None, SymbolicSolution::empty(&epg.game), allow_early_termination)
}

/// Like [`solve_symbolic_zielonka`], but starts from the winning sets (and strategies) of `seed`,
/// which must be sound for the complete game, e.g. computed by the partial solvers during
/// exploration.
///
/// The vertices of `incomplete` are the ones whose outgoing edges are not all in `epg.game`. Unless
/// `seed` already decides `epg.initial_vertex` (and `allow_early_termination` is set), every one of
/// them must be won in `seed`: the vertices that are not are then all complete, so the remaining
/// game is total and solving it is exact.
pub fn solve_symbolic_zielonka_from<B: LddBackend>(
    epg: &ExtendedParityGame<B>,
    incomplete: Option<&B::Ldd>,
    seed: SymbolicSolution<B>,
    allow_early_termination: bool,
) -> Result<(Player, SymbolicSolution<B>), MercError> {
    let game = &epg.game;
    let m = game.manager();
    let SymbolicSolution {
        mut winning,
        mut strategy,
    } = seed;
    let attractor_progress = new_attractor_progress();

    let total = game.compute_total_graph(
        game.vertices(),
        &epg.sinks,
        &mut winning,
        &mut strategy,
        incomplete,
        &attractor_progress,
    )?;

    let already_resolved = allow_early_termination
        && (includes(m, &winning[0], &epg.initial_vertex)? || includes(m, &winning[1], &epg.initial_vertex)?);

    if !already_resolved {
        if let Some(incomplete) = incomplete {
            debug_assert!(
                m.is_empty(&m.difference(&m.difference(incomplete, &winning[0])?, &winning[1])?),
                "every incomplete vertex must be won in the seed, unless the initial vertex already is"
            );
        }

        let recursion_progress = new_recursion_progress();
        let solution = game.zielonka(&total, &recursion_progress, &attractor_progress)?;
        winning[0] = m.union(&winning[0], &solution.winning[0])?;
        winning[1] = m.union(&winning[1], &solution.winning[1])?;
        LayeredStrategy::append_pair(&mut strategy, solution.strategy);
    }

    if includes(m, &winning[0], &epg.initial_vertex)? {
        Ok((Player::Even, SymbolicSolution { winning, strategy }))
    } else if includes(m, &winning[1], &epg.initial_vertex)? {
        Ok((Player::Odd, SymbolicSolution { winning, strategy }))
    } else {
        Err("solve_symbolic_zielonka: initial vertex was not resolved by the solver".into())
    }
}

/// Builds the throttled progress tracker [`SymbolicParityGame::attractor`] reports through:
/// iteration number and attractor size so far, logged at most once every 5 seconds.
pub(crate) fn new_attractor_progress() -> AttractorProgress {
    TimeProgress::new(
        |(iteration, size)| {
            info!("attractor: iteration {iteration}, {size} vertices so far");
        },
        5,
    )
}

/// Builds the throttled progress tracker [`SymbolicParityGame::zielonka`]'s recursion reports through:
/// depth and `|V|` at that call, logged at most once every 5 seconds.
pub(crate) fn new_recursion_progress() -> RecursionProgress {
    TimeProgress::new(
        |(depth, size)| {
            info!("zielonka: recursion depth {depth}, {size} vertices remaining");
        },
        5,
    )
}

impl<B: LddBackend> SymbolicParityGame<B> {
    /// The recursive Zielonka solver, restricted to the vertex set `v`.
    ///
    /// `v` must be deadlock-free (every vertex has an outgoing edge staying within `v`) — callers
    /// route it through [`Self::compute_total_graph`] first to guarantee this. On return,
    /// `winning[0]` and `winning[1]` partition `v` exactly.
    pub fn zielonka(
        &self,
        v: &B::Ldd,
        recursion_progress: &RecursionProgress,
        attractor_progress: &AttractorProgress,
    ) -> Result<SymbolicSolution<B>, MercError> {
        #[cfg(debug_assertions)]
        {
            let m = self.manager();
            let sinks = self.sinks(v, v)?;
            debug_assert!(
                m.is_empty(&sinks),
                "zielonka: v must be total, but {} vertices have no successor in v",
                num_vertices(m, &sinks)
            );
        }

        recursion_progress.reset();
        self.zielonka_rec(v, 0, recursion_progress, attractor_progress)
    }

    /// The recursive worker behind [`Self::zielonka`].
    fn zielonka_rec(
        &self,
        v: &B::Ldd,
        depth: usize,
        recursion_progress: &RecursionProgress,
        attractor_progress: &AttractorProgress,
    ) -> Result<SymbolicSolution<B>, MercError> {
        let indent = Repeat::new(" ", depth);
        let m = self.manager();

        if m.is_empty(v) {
            return Ok(SymbolicSolution::empty(self));
        }

        recursion_progress.print_with(|| (depth, num_vertices(m, v)));

        let vplayer = self.players(v)?;
        let (priority, u) = self
            .max_priority(v)?
            .expect("v is non-empty, so it must contain at least one priority");
        let alpha = Player::from_priority(priority);
        let not_alpha = alpha.opponent();

        debug!(
            "{indent}zielonka: |V| = {}, priority = {priority}, player = {alpha}",
            num_vertices(m, v)
        );
        trace!(
            "{indent}U (highest priority vertices) has {} elements",
            num_vertices(m, &u)
        );

        let (a, a_layers) = self.attractor(alpha, &u, v, &vplayer, None, attractor_progress)?;
        trace!("{indent}A (attractor of U) has {} elements", num_vertices(m, &a));

        let v_minus_a = m.difference(v, &a)?;
        let mut solution_v_minus_a =
            self.zielonka_rec(&v_minus_a, depth + 1, recursion_progress, attractor_progress)?;

        let solution = if m.is_empty(&solution_v_minus_a.winning[not_alpha.to_index()]) {
            let mut winning = [m.empty_set(), m.empty_set()];
            winning[alpha.to_index()] = m.union(&a, &solution_v_minus_a.winning[alpha.to_index()])?;

            let mut strategy = LayeredStrategy::empty_pair(self.compute_strategy());
            if let Some(combined) = &mut strategy[alpha.to_index()] {
                // The attractor layers have no move for U itself (the attractor's target, not
                // something pulled in). Since `alpha` wins all of the total subgame `v`, a vertex of
                // `alpha` in U may take any edge into `v`.
                let u_alpha = m.intersection(&u, &vplayer[alpha.to_index()])?;
                combined.push_attractor(a_layers.expect("compute_strategy is set"));
                combined.append(
                    solution_v_minus_a.strategy[alpha.to_index()]
                        .take()
                        .expect("compute_strategy is set"),
                );
                combined.allow_moves(u_alpha, v.clone());
            }

            SymbolicSolution { winning, strategy }
        } else {
            let (b, b_layers) = self.attractor(
                not_alpha,
                &solution_v_minus_a.winning[not_alpha.to_index()],
                v,
                &vplayer,
                None,
                attractor_progress,
            )?;
            trace!(
                "{indent}B (attractor of the opponent's win in V \\ A) has {} elements",
                num_vertices(m, &b)
            );

            let v_minus_b = m.difference(v, &b)?;
            let mut solution = self.zielonka_rec(&v_minus_b, depth + 1, recursion_progress, attractor_progress)?;
            solution.winning[not_alpha.to_index()] = m.union(&solution.winning[not_alpha.to_index()], &b)?;

            if let Some(combined) = &mut solution.strategy[not_alpha.to_index()] {
                combined.append(
                    solution_v_minus_a.strategy[not_alpha.to_index()]
                        .take()
                        .expect("compute_strategy is set"),
                );
                combined.push_attractor(b_layers.expect("compute_strategy is set"));
            }

            solution
        };

        #[cfg(debug_assertions)]
        {
            let partition = m.union(&solution.winning[0], &solution.winning[1])?;
            debug_assert!(partition == *v, "zielonka: winning sets must partition V");
        }

        Ok(solution)
    }
}

#[cfg(test)]
mod tests {
    use merc_symbolic::LddBackend;

    use merc_symbolic::backend_tests;
    use rand::RngExt;

    use merc_io::DumpFiles;
    use merc_utilities::random_test;

    use crate::AttractorAlgorithm;
    use crate::PG;
    use crate::Player;
    use crate::encode_parity_game;
    use crate::random_parity_game;
    use crate::solve_zielonka;
    use crate::write_pg;

    use super::ExtendedParityGame;
    use super::solve_symbolic_zielonka;
    use crate::symbolic::verify_symbolic::make_parity_game_total;

    /// Cross-checks [`solve_symbolic_zielonka`] against the explicit [`solve_zielonka`] on random
    /// total games.
    fn check_random_symbolic_zielonka_solver<B: LddBackend>(manager: &B) {
        random_test(100, |rng| {
            let files = DumpFiles::new("test_random_symbolic_zielonka_solver");
            let game = random_parity_game(rng, true, 20, 5, 3);
            files.dump("input.pg", |writer| write_pg(writer, &game)).unwrap();

            let (expected, _) = solve_zielonka(&game, false);
            let radix = rng.random_range(2..=5);
            let num_groups = rng.random_range(1..=3);
            let (symbolic, all_vertices, cubes) =
                encode_parity_game(manager, &game, rng, radix, num_groups, false).unwrap();

            let empty_sinks = symbolic.sinks(&all_vertices, &all_vertices).unwrap();
            assert!(manager.is_empty(&empty_sinks), "a total game must have no sinks");

            let initial = manager.singleton(&cubes[0]).unwrap();
            let algorithm = [
                AttractorAlgorithm::Frontier,
                AttractorAlgorithm::Chaining,
                AttractorAlgorithm::Saturation,
            ][rng.random_range(0..3)];
            let epg = ExtendedParityGame::new(symbolic.with_attractor_algorithm(algorithm), initial, empty_sinks);
            let (_, solution) = solve_symbolic_zielonka(&epg, true).unwrap();

            for v in game.iter_vertices() {
                let vertex = manager.singleton(&cubes[*v]).unwrap();
                let symbolic_winner = solution
                    .winner(manager, &vertex)
                    .expect("every vertex should be solved");
                let expected_winner = if expected[Player::Even.to_index()][*v] {
                    Player::Even
                } else {
                    Player::Odd
                };
                assert_eq!(symbolic_winner, expected_winner, "vertex {v}");
            }
        });
    }

    /// Cross-checks the sink handling of [`crate::SymbolicParityGame::compute_total_graph`]
    /// against an explicit oracle: a deadlock is resolved by giving it a self-loop whose priority
    /// has the parity of the *opponent* of its owner (so the self-loop's unique play is won by
    /// that opponent), matching `compute_total_graph`'s `winning[Even] |= sinks ∩ Odd-owned`.
    ///
    /// Also checks that early termination doesn't change the initial vertex's winner: since
    /// `solve_symbolic_zielonka(..., false)` fully solves the game (needed to cross-check every
    /// vertex against the oracle below, not just the initial one),
    /// `solve_symbolic_zielonka(..., true)` on the same game must agree with it there.
    fn check_random_symbolic_zielonka_solver_non_total<B: LddBackend>(manager: &B) {
        random_test(100, |rng| {
            // See the same-sized game in `test_random_symbolic_zielonka_solver` above.
            let game = random_parity_game(rng, false, 20, 5, 3);

            // Build the explicit oracle: same game, but every deadlock gets a self-loop and a
            // priority whose parity is the opponent of its owner (shared with
            // `verify_symbolic_solution`'s decode path, since both need the same convention).
            let expected_game = make_parity_game_total(&game);
            let (expected, _) = solve_zielonka(&expected_game, false);
            let radix = rng.random_range(2..=5);
            let num_groups = rng.random_range(1..=3);
            let (symbolic, all_vertices, cubes) =
                encode_parity_game(manager, &game, rng, radix, num_groups, false).unwrap();

            let sinks = symbolic.sinks(&all_vertices, &all_vertices).unwrap();
            let initial = manager.singleton(&cubes[0]).unwrap();

            let algorithm = [
                AttractorAlgorithm::Frontier,
                AttractorAlgorithm::Chaining,
                AttractorAlgorithm::Saturation,
            ][rng.random_range(0..3)];
            let epg = ExtendedParityGame::new(symbolic.with_attractor_algorithm(algorithm), initial, sinks);
            let (_, solution) = solve_symbolic_zielonka(&epg, false).unwrap();

            let (early_winner, _) = solve_symbolic_zielonka(&epg, true).unwrap();
            assert_eq!(Some(early_winner), solution.winner(manager, &epg.initial_vertex));

            for v in game.iter_vertices() {
                let vertex = manager.singleton(&cubes[*v]).unwrap();
                let symbolic_winner = solution
                    .winner(manager, &vertex)
                    .expect("every vertex should be solved");
                let expected_winner = if expected[Player::Even.to_index()][*v] {
                    Player::Even
                } else {
                    Player::Odd
                };
                assert_eq!(symbolic_winner, expected_winner, "vertex {v}");
            }
        });
    }

    backend_tests!(
        test_random_symbolic_zielonka_solver => check_random_symbolic_zielonka_solver,
        test_random_symbolic_zielonka_solver_non_total => check_random_symbolic_zielonka_solver_non_total,
    );
}
