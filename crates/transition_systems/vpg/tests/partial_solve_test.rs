use rand::RngExt;
use rand::SeedableRng;

use merc_io::DumpFiles;
use merc_symbolic::LddBackend;
use merc_utilities::random_test;

use merc_vpg::AttractorAlgorithm;
use merc_vpg::AttractorProgress;
use merc_vpg::ExtendedParityGame;
use merc_vpg::LayeredStrategy;
use merc_vpg::PG;
use merc_vpg::ParityGameBuilder;
use merc_vpg::Player;
use merc_vpg::Priority;
use merc_vpg::RecursionProgress;
use merc_vpg::SymbolicParityGame;
use merc_vpg::SymbolicSolution;
use merc_vpg::VertexIndex;
use merc_vpg::detect_fatal_attractors;
use merc_vpg::detect_fatal_attractors_within_safe_vertices;
use merc_vpg::detect_forced_cycles;
use merc_vpg::detect_forced_cycles_within_safe_vertices;
use merc_vpg::detect_solitair_cycles;
use merc_vpg::detect_solitair_cycles_within_safe_vertices;
use merc_vpg::encode_parity_game;
use merc_vpg::partial_solve;
use merc_vpg::random_local_parity_game;
use merc_vpg::random_parity_game;
use merc_vpg::solve_symbolic_zielonka;
use merc_vpg::solve_zielonka;
use merc_vpg::write_pg;

/// A progress tracker that never actually prints (interval far longer than any test run),
/// for tests that need one to pass but have nothing useful to say about it.
fn silent_attractor_progress() -> AttractorProgress {
    AttractorProgress::new(|_| {}, 3600)
}

/// See [`silent_attractor_progress`].
fn silent_recursion_progress() -> RecursionProgress {
    RecursionProgress::new(|_| {}, 3600)
}

/// Returns one of the attractor algorithms, uniformly.
fn random_algorithm(rng: &mut impl RngExt) -> AttractorAlgorithm {
    [
        AttractorAlgorithm::Frontier,
        AttractorAlgorithm::Chaining,
        AttractorAlgorithm::Saturation,
    ][rng.random_range(0..3)]
}

/// Returns the union of the singletons of `singletons`, each kept with probability `p`.
fn random_subset<B: LddBackend>(manager: &B, singletons: &[B::Ldd], rng: &mut impl RngExt, p: f64) -> B::Ldd {
    let mut subset = manager.empty_set();
    for singleton in singletons {
        if rng.random_bool(p) {
            subset = manager.union(&subset, singleton).unwrap();
        }
    }
    subset
}

/// Cross-checks [`partial_solve`] against the explicit [`solve_zielonka`] for *soundness* on
/// random total games, with `incomplete = ∅`: whichever vertices it does resolve must agree
/// with the oracle. It is not required to resolve everything — `incomplete = ∅` makes every
/// vertex *safe*, but `partial_solve` still returns as soon as `initial_vertex`'s winner is
/// decided (see its doc comment), so a real subset of `v` going unresolved is expected, not a
/// bug.
fn check_partial_solve_is_sound<B: LddBackend>(manager: &B) {
    random_test(100, |rng| {
        let game = random_parity_game(rng, true, 60, 5, 3);
        let (expected, _) = solve_zielonka(&game, false);
        let radix = rng.random_range(2..=5);
        let num_groups = rng.random_range(1..=3);
        let (symbolic, all_vertices, cubes) =
            encode_parity_game(manager, &game, rng, radix, num_groups, false).unwrap();

        let empty_sinks = symbolic.sinks(&all_vertices, &all_vertices).unwrap();
        let incomplete = manager.empty_set();
        let initial = manager.singleton(&cubes[0]).unwrap();

        let empty = manager.empty_set();
        let partial_solution = SymbolicSolution {
            winning: [empty.clone(), empty],
            strategy: [None, None],
        };

        let epg = ExtendedParityGame::new(symbolic, initial, empty_sinks);
        let solution = partial_solve(
            &epg,
            &incomplete,
            partial_solution,
            &silent_recursion_progress(),
            &silent_attractor_progress(),
        )
        .unwrap();

        let initial_winner = if expected[Player::Even.to_index()][0] {
            Player::Even
        } else {
            Player::Odd
        };
        assert_eq!(
            solution.winner(manager, &epg.initial_vertex),
            Some(initial_winner),
            "initial vertex must be resolved"
        );

        for v in game.iter_vertices() {
            let vertex = manager.singleton(&cubes[*v]).unwrap();
            if let Some(winner) = solution.winner(manager, &vertex) {
                let expected_winner = if expected[Player::Even.to_index()][*v] {
                    Player::Even
                } else {
                    Player::Odd
                };
                assert_eq!(winner, expected_winner, "vertex {v}");
            }
        }
    });
}

/// Cross-checks [`detect_solitair_cycles`], [`detect_forced_cycles`] and
/// [`detect_fatal_attractors`] (and their `_within_safe_vertices` counterparts) for
/// *soundness* against the explicit [`solve_zielonka`] on random total games: unlike
/// [`partial_solve`], these accelerators only ever resolve part of the game (a
/// solitair/forced/fatal cycle need not exist at all in a given random game), so the property
/// to check is that whatever they *do* claim agrees with the oracle — completeness is checked
/// separately, on hand-built fixtures guaranteed to contain a cycle, below.
fn check_cycle_detectors_are_sound<B: LddBackend>(manager: &B) {
    random_test(100, |rng| {
        let game = random_parity_game(rng, true, 60, 5, 3);
        let (expected, _) = solve_zielonka(&game, false);
        let radix = rng.random_range(2..=5);
        let num_groups = rng.random_range(1..=3);
        let (symbolic, all_vertices, cubes) =
            encode_parity_game(manager, &game, rng, radix, num_groups, false).unwrap();

        let empty_sinks = symbolic.sinks(&all_vertices, &all_vertices).unwrap();
        let incomplete = manager.empty_set();
        let initial = manager.singleton(&cubes[0]).unwrap();
        let empty = manager.empty_set();

        let epg = ExtendedParityGame::new(symbolic, initial, empty_sinks);

        let expected_winner = |v: usize| {
            if expected[Player::Even.to_index()][v] {
                Player::Even
            } else {
                Player::Odd
            }
        };

        let fresh_solution = || SymbolicSolution {
            winning: [empty.clone(), empty.clone()],
            strategy: [None, None],
        };

        // "safe" mode: folds `incomplete` directly into every attractor call.
        let solitair_safe =
            detect_solitair_cycles(&epg, &incomplete, fresh_solution(), &silent_attractor_progress()).unwrap();
        let forced_safe =
            detect_forced_cycles(&epg, &incomplete, fresh_solution(), &silent_attractor_progress()).unwrap();
        let fatal_safe =
            detect_fatal_attractors(&epg, &incomplete, fresh_solution(), &silent_attractor_progress()).unwrap();

        // "within_safe_vertices" mode: restricts the search up front to `safe_vertices`.
        let solitair_restricted = detect_solitair_cycles_within_safe_vertices(
            &epg,
            &incomplete,
            fresh_solution(),
            &silent_attractor_progress(),
        )
        .unwrap();
        let forced_restricted = detect_forced_cycles_within_safe_vertices(
            &epg,
            &incomplete,
            fresh_solution(),
            &silent_attractor_progress(),
        )
        .unwrap();
        let fatal_restricted = detect_fatal_attractors_within_safe_vertices(
            &epg,
            &incomplete,
            fresh_solution(),
            &silent_attractor_progress(),
        )
        .unwrap();

        for v in game.iter_vertices() {
            let vertex = manager.singleton(&cubes[*v]).unwrap();

            for (label, solitair, forced, fatal) in [
                ("safe", &solitair_safe, &forced_safe, &fatal_safe),
                (
                    "within_safe_vertices",
                    &solitair_restricted,
                    &forced_restricted,
                    &fatal_restricted,
                ),
            ] {
                if let Some(winner) = solitair.winner(manager, &vertex) {
                    assert_eq!(winner, expected_winner(*v), "solitair: vertex {v}, mode={label}");
                }
                if let Some(winner) = forced.winner(manager, &vertex) {
                    assert_eq!(winner, expected_winner(*v), "forced: vertex {v}, mode={label}");
                }
                for player in [Player::Even, Player::Odd] {
                    if manager.contains(&fatal.winning[player.to_index()], &cubes[*v]) {
                        assert_eq!(player, expected_winner(*v), "fatal: vertex {v}, mode={label}");
                    }
                }
            }
        }
    });
}

/// Validate that with incomplete vertices the safe attractors are sound.
fn check_partial_solving_is_sound_with_incomplete_vertices<B: LddBackend>(manager: &B) {
    random_test(100, |rng| {
        let game = random_parity_game(rng, true, 60, 5, 3);
        let (expected, _) = solve_zielonka(&game, false);
        let radix = rng.random_range(2..=5);
        let num_groups = rng.random_range(1..=3);
        let (symbolic, all_vertices, cubes) =
            encode_parity_game(manager, &game, rng, radix, num_groups, false).unwrap();

        let empty_sinks = symbolic.sinks(&all_vertices, &all_vertices).unwrap();
        let initial = manager.singleton(&cubes[0]).unwrap();
        let empty = manager.empty_set();

        // A random subset of vertices, treated as if their outgoing edges were not yet learned —
        // even though `symbolic` actually has all of them already. Every accelerator must stay
        // sound against the real game regardless.
        let incomplete_cubes: Vec<_> = cubes.iter().filter(|_| rng.random_bool(0.3)).collect();
        let incomplete = merc_symbolic::from_iter(manager, incomplete_cubes.into_iter()).unwrap();

        let epg = ExtendedParityGame::new(symbolic, initial, empty_sinks);
        let expected_winner = |v: usize| {
            if expected[Player::Even.to_index()][v] {
                Player::Even
            } else {
                Player::Odd
            }
        };
        let fresh_solution = || SymbolicSolution {
            winning: [empty.clone(), empty.clone()],
            strategy: [None, None],
        };

        let partial = partial_solve(
            &epg,
            &incomplete,
            fresh_solution(),
            &silent_recursion_progress(),
            &silent_attractor_progress(),
        )
        .unwrap();

        let solitair_safe =
            detect_solitair_cycles(&epg, &incomplete, fresh_solution(), &silent_attractor_progress()).unwrap();
        let solitair_restricted = detect_solitair_cycles_within_safe_vertices(
            &epg,
            &incomplete,
            fresh_solution(),
            &silent_attractor_progress(),
        )
        .unwrap();
        let forced_safe =
            detect_forced_cycles(&epg, &incomplete, fresh_solution(), &silent_attractor_progress()).unwrap();
        let forced_restricted = detect_forced_cycles_within_safe_vertices(
            &epg,
            &incomplete,
            fresh_solution(),
            &silent_attractor_progress(),
        )
        .unwrap();
        let fatal_safe =
            detect_fatal_attractors(&epg, &incomplete, fresh_solution(), &silent_attractor_progress()).unwrap();
        let fatal_restricted = detect_fatal_attractors_within_safe_vertices(
            &epg,
            &incomplete,
            fresh_solution(),
            &silent_attractor_progress(),
        )
        .unwrap();

        // `LDDFunction` has no `Debug` impl, so these can't be `assert_eq!`.
        assert!(
            solitair_safe.winning == solitair_restricted.winning,
            "detect_solitair_cycles: Safe and Restricted must agree exactly"
        );
        assert!(
            forced_safe.winning == forced_restricted.winning,
            "detect_forced_cycles: Safe and Restricted must agree exactly"
        );
        assert!(
            fatal_safe.winning == fatal_restricted.winning,
            "detect_fatal_attractors: Safe and Restricted must agree exactly"
        );

        for v in game.iter_vertices() {
            let vertex = manager.singleton(&cubes[*v]).unwrap();

            if let Some(winner) = partial.winner(manager, &vertex) {
                assert_eq!(winner, expected_winner(*v), "partial_solve: vertex {v}");
            }
            if let Some(winner) = solitair_safe.winner(manager, &vertex) {
                assert_eq!(winner, expected_winner(*v), "detect_solitair_cycles: vertex {v}");
            }
            if let Some(winner) = forced_safe.winner(manager, &vertex) {
                assert_eq!(winner, expected_winner(*v), "detect_forced_cycles: vertex {v}");
            }
            for player in [Player::Even, Player::Odd] {
                if manager.contains(&fatal_safe.winning[player.to_index()], &cubes[*v]) {
                    assert_eq!(player, expected_winner(*v), "detect_fatal_attractors: vertex {v}");
                }
            }
        }
    });
}

/// Exercises the strategy-computation code paths of [`partial_solve`], [`detect_solitair_cycles`],
/// [`detect_forced_cycles`] and [`detect_fatal_attractors`] (`compute_strategy = true`). Checks that
/// the moves of each player's strategy have pairwise disjoint sources inside that player's winning
/// set, each with an edge into its targets, and that the strategy wins that whole set: restricted to
/// it, the player still wins every vertex of the set.
fn check_partial_solving_computes_a_valid_strategy<B: LddBackend>(manager: &B) {
    random_test(100, |rng| {
        let game = random_parity_game(rng, true, 60, 5, 3);
        let radix = rng.random_range(2..=5);
        let num_groups = rng.random_range(1..=3);
        let (symbolic, all_vertices, cubes) = encode_parity_game(manager, &game, rng, radix, num_groups, true).unwrap();

        let empty_sinks = symbolic.sinks(&all_vertices, &all_vertices).unwrap();
        let incomplete = manager.empty_set();
        let initial = manager.singleton(&cubes[0]).unwrap();
        let empty = manager.empty_set();

        let fresh_solution = || SymbolicSolution {
            winning: [empty.clone(), empty.clone()],
            strategy: [Some(LayeredStrategy::new()), Some(LayeredStrategy::new())],
        };

        let algorithm = random_algorithm(rng);
        let epg = ExtendedParityGame::new(symbolic.with_attractor_algorithm(algorithm), initial, empty_sinks);

        let solutions = [
            (
                "partial_solve",
                partial_solve(
                    &epg,
                    &incomplete,
                    fresh_solution(),
                    &silent_recursion_progress(),
                    &silent_attractor_progress(),
                )
                .unwrap(),
            ),
            (
                "detect_solitair_cycles",
                detect_solitair_cycles(&epg, &incomplete, fresh_solution(), &silent_attractor_progress()).unwrap(),
            ),
            (
                "detect_forced_cycles",
                detect_forced_cycles(&epg, &incomplete, fresh_solution(), &silent_attractor_progress()).unwrap(),
            ),
            (
                "detect_fatal_attractors",
                detect_fatal_attractors(&epg, &incomplete, fresh_solution(), &silent_attractor_progress()).unwrap(),
            ),
            (
                "detect_fatal_attractors_within_safe_vertices",
                detect_fatal_attractors_within_safe_vertices(
                    &epg,
                    &incomplete,
                    fresh_solution(),
                    &silent_attractor_progress(),
                )
                .unwrap(),
            ),
        ];

        for (solver, solution) in solutions {
            for player in [Player::Even, Player::Odd] {
                let owned = epg.game.vertices_owned_by(player);
                let strategy = solution.strategy[player.to_index()]
                    .as_ref()
                    .expect("compute_strategy is set");

                assert!(
                    strategy.has_disjoint_sources(manager, owned).unwrap(),
                    "the sources of the moves of {player} must be pairwise disjoint ({solver})"
                );
                let covered = strategy.sources(manager, owned).unwrap();
                assert!(
                    manager.is_empty(
                        &manager
                            .difference(&covered, &solution.winning[player.to_index()])
                            .unwrap()
                    ),
                    "the moves of {player} must start in its winning set ({solver})"
                );

                // Every source must have at least one edge into its allowed targets, and restricted
                // to the strategy the player must still win its whole winning set.
                let restricted = epg.game.apply_strategy(player, strategy).unwrap();
                assert!(
                    restricted.predecessors(&covered, restricted.vertices()).unwrap() == covered,
                    "every source of a move of {player} must have an edge into its targets ({solver})"
                );
                let sinks = restricted.sinks(restricted.vertices(), restricted.vertices()).unwrap();
                let restricted_epg = ExtendedParityGame::new(restricted, epg.initial_vertex.clone(), sinks);
                let (_, restricted_solution) = solve_symbolic_zielonka(&restricted_epg, false).unwrap();
                assert!(
                    manager.is_empty(
                        &manager
                            .difference(
                                &solution.winning[player.to_index()],
                                &restricted_solution.winning[player.to_index()]
                            )
                            .unwrap()
                    ),
                    "the strategy of {player} must win its whole winning set ({solver})"
                );
            }
        }
    });
}

/// A tiny fixed game with a genuine solitair cycle: vertex 0 (Even-owned, priority 0, so
/// `Player::from_priority` maps it to Even — matching its owner, exactly the coincidence
/// [`detect_solitair_cycles`] needs) has a self-loop, alongside an edge into vertex 1 that
/// leads nowhere useful for Even. Even can simply always choose the self-loop, so vertex 0
/// (and, by attraction, vertex 1, since Odd's only move from 1 is back to 0) must be won by
/// Even — checks completeness where the random test above only checks soundness.
fn solitair_cycle_fixture() -> merc_vpg::ParityGame {
    let mut builder = ParityGameBuilder::new(VertexIndex::new(0));
    builder.add_vertex(VertexIndex::new(0), Player::Even, Priority::new(0));
    builder.add_vertex(VertexIndex::new(1), Player::Odd, Priority::new(1));
    builder.add_edge(VertexIndex::new(0), VertexIndex::new(0));
    builder.add_edge(VertexIndex::new(0), VertexIndex::new(1));
    builder.add_edge(VertexIndex::new(1), VertexIndex::new(0));
    builder.finish(false, true)
}

fn check_detect_solitair_cycles_finds_the_fixture_cycle<B: LddBackend>(manager: &B) {
    let files = DumpFiles::new("test_detect_solitair_cycles_finds_the_fixture_cycle");
    let game = solitair_cycle_fixture();
    files.dump("input.pg", |writer| write_pg(writer, &game)).unwrap();
    let mut rng = rand::rngs::SmallRng::seed_from_u64(0);
    let (symbolic, all_vertices, cubes) = encode_parity_game(manager, &game, &mut rng, 2, 1, false).unwrap();

    let empty_sinks = symbolic.sinks(&all_vertices, &all_vertices).unwrap();
    let empty = manager.empty_set();
    let incomplete = empty.clone();
    let initial = manager.singleton(&cubes[0]).unwrap();

    let partial_solution = SymbolicSolution {
        winning: [empty.clone(), empty],
        strategy: [None, None],
    };

    let epg = ExtendedParityGame::new(symbolic, initial, empty_sinks);
    let solution =
        detect_solitair_cycles_within_safe_vertices(&epg, &incomplete, partial_solution, &silent_attractor_progress())
            .unwrap();

    for v in [0usize, 1] {
        let vertex = manager.singleton(&cubes[v]).unwrap();
        assert_eq!(
            solution.winner(manager, &vertex),
            Some(Player::Even),
            "vertex {v} must be resolved (won by Even) by the solitair cycle at vertex 0"
        );
    }
}

/// A tiny fixed game with a genuine *forced* (but not solitair) cycle: vertex 0 is Odd-owned
/// with a *single* outgoing edge to vertex 1 (Even-owned), which has a single edge straight
/// back to vertex 0 — both at priority 0 (even). [`detect_forced_cycles`]'s seed is every
/// vertex sharing `alpha`'s own priority *parity*, regardless of owner, so both vertices seed
/// it; Odd has no choice at all (degree 1), so it is trivially "forced" to stay inside `{0,
/// 1}`, and the whole 2-cycle is won by Even (its only priority, 0, is even).
/// [`detect_solitair_cycles`] cannot find this: its seed is restricted to vertices `alpha`
/// itself *owns*, i.e. just `{1}` here, and `{1}` alone does not self-sustain (vertex 1's
/// only edge leaves it, to vertex 0) — only [`detect_forced_cycles`] can bring vertex 0's
/// forced, single-edge cooperation into the picture.
fn forced_cycle_fixture() -> merc_vpg::ParityGame {
    let mut builder = ParityGameBuilder::new(VertexIndex::new(0));
    builder.add_vertex(VertexIndex::new(0), Player::Odd, Priority::new(0));
    builder.add_vertex(VertexIndex::new(1), Player::Even, Priority::new(0));
    builder.add_edge(VertexIndex::new(0), VertexIndex::new(1));
    builder.add_edge(VertexIndex::new(1), VertexIndex::new(0));
    builder.finish(false, true)
}

fn check_detect_forced_cycles_finds_the_fixture_cycle<B: LddBackend>(manager: &B) {
    let files = DumpFiles::new("test_detect_forced_cycles_finds_the_fixture_cycle");
    let game = forced_cycle_fixture();
    files.dump("input.pg", |writer| write_pg(writer, &game)).unwrap();

    // Sanity check that this really is a forced-but-not-solitair cycle for the explicit
    // solver too, i.e. that the fixture tests what it claims to.
    let (expected, _) = solve_zielonka(&game, false);
    for v in [0usize, 1] {
        assert!(
            expected[Player::Even.to_index()][v],
            "fixture sanity check: vertex {v} should be Even's"
        );
    }
    let mut rng = rand::rngs::SmallRng::seed_from_u64(0);
    let (symbolic, all_vertices, cubes) = encode_parity_game(manager, &game, &mut rng, 2, 1, false).unwrap();

    let empty_sinks = symbolic.sinks(&all_vertices, &all_vertices).unwrap();
    let empty = manager.empty_set();
    let incomplete = empty.clone();
    let initial = manager.singleton(&cubes[0]).unwrap();
    let epg = ExtendedParityGame::new(symbolic, initial, empty_sinks);

    // The solitair detector must not resolve anything here: vertex 0 (the only vertex at an
    // even priority owned by anyone) is owned by Odd, so it never seeds the search.
    let solitair_partial_solution = SymbolicSolution {
        winning: [empty.clone(), empty.clone()],
        strategy: [None, None],
    };
    let solitair = detect_solitair_cycles_within_safe_vertices(
        &epg,
        &incomplete,
        solitair_partial_solution,
        &silent_attractor_progress(),
    )
    .unwrap();
    for v in [0usize, 1] {
        let vertex = manager.singleton(&cubes[v]).unwrap();
        assert_eq!(
            solitair.winner(manager, &vertex),
            None,
            "vertex {v} must NOT be resolved by the solitair detector (no vertex here owns its own escape)"
        );
    }

    let forced_partial_solution = SymbolicSolution {
        winning: [empty.clone(), empty],
        strategy: [None, None],
    };
    let forced = detect_forced_cycles_within_safe_vertices(
        &epg,
        &incomplete,
        forced_partial_solution,
        &silent_attractor_progress(),
    )
    .unwrap();
    for v in [0usize, 1] {
        let vertex = manager.singleton(&cubes[v]).unwrap();
        assert_eq!(
            forced.winner(manager, &vertex),
            Some(Player::Even),
            "vertex {v} must be resolved (won by Even) by the forced cycle {{0, 1}}"
        );
    }
}

/// The same [`forced_cycle_fixture`] game, this time checking [`detect_fatal_attractors`]:
/// both vertices share the one priority (0, even), and vertex 0 can always be returned to, so
/// `{0, 1}` is a textbook fatal attractor for Even.
fn check_detect_fatal_attractors_finds_the_fixture_cycle<B: LddBackend>(manager: &B) {
    let game = forced_cycle_fixture();
    let mut rng = rand::rngs::SmallRng::seed_from_u64(0);
    let (symbolic, all_vertices, cubes) = encode_parity_game(manager, &game, &mut rng, 2, 1, false).unwrap();

    let empty_sinks = symbolic.sinks(&all_vertices, &all_vertices).unwrap();
    let empty = manager.empty_set();
    let incomplete = empty.clone();
    let initial = manager.singleton(&cubes[0]).unwrap();
    let epg = ExtendedParityGame::new(symbolic, initial, empty_sinks);

    let partial_solution = SymbolicSolution {
        winning: [empty.clone(), empty],
        strategy: [None, None],
    };
    let winning =
        detect_fatal_attractors_within_safe_vertices(&epg, &incomplete, partial_solution, &silent_attractor_progress())
            .unwrap()
            .winning;

    for v in [0usize, 1] {
        assert!(
            manager.contains(&winning[Player::Even.to_index()], &cubes[v]),
            "vertex {v} must be won by Even via the fatal attractor {{0, 1}}"
        );
    }
}

/// Asserts the documented postconditions of a [`SymbolicSolution`] strategy for `player`: sources
/// pairwise disjoint and inside the winning set, every vertex of the player in its winning set is
/// a source unless it is a deadlock, and restricted to the strategy the player still wins its
/// whole winning set.
fn assert_strategy_certifies<B: LddBackend>(
    manager: &B,
    game: &SymbolicParityGame<B>,
    initial: &B::Ldd,
    solution: &SymbolicSolution<B>,
    player: Player,
    label: &str,
) {
    let i = player.to_index();
    let owned = game.vertices_owned_by(player);
    let strategy = solution.strategy[i].as_ref().expect("compute_strategy is set");

    assert!(
        strategy.has_disjoint_sources(manager, owned).unwrap(),
        "{label}: the sources of the moves of {player} must be pairwise disjoint"
    );
    let covered = strategy.sources(manager, owned).unwrap();
    assert!(
        manager.is_empty(&manager.difference(&covered, &solution.winning[i]).unwrap()),
        "{label}: the moves of {player} must start in its winning set"
    );

    let sinks = game.sinks(game.vertices(), game.vertices()).unwrap();
    let uncovered = manager
        .difference(&manager.intersection(&solution.winning[i], owned).unwrap(), &covered)
        .unwrap();
    assert!(
        manager.is_empty(&manager.difference(&uncovered, &sinks).unwrap()),
        "{label}: every vertex of {player} in its winning set must be a source of a move, unless it is a deadlock"
    );

    let restricted = game.apply_strategy(player, strategy).unwrap();
    let restricted_sinks = restricted.sinks(restricted.vertices(), restricted.vertices()).unwrap();
    let restricted_epg = ExtendedParityGame::new(restricted, initial.clone(), restricted_sinks);
    let (_, restricted_solution) = solve_symbolic_zielonka(&restricted_epg, false).unwrap();
    assert!(
        manager.is_empty(
            &manager
                .difference(&solution.winning[i], &restricted_solution.winning[i])
                .unwrap()
        ),
        "{label}: the strategy of {player} must win its whole winning set"
    );
}

/// The solvers are used incrementally (as `merc-pbes` does while exploring): each detector gets the
/// solution of the previous one, with a random set of vertices treated as not yet explored. The
/// accumulated solution must be sound against the explicit solver, and its strategies must still
/// satisfy the postconditions of [`SymbolicSolution`] and win the claimed sets.
fn check_chained_partial_solvers_keep_a_certified_strategy<B: LddBackend>(manager: &B) {
    random_test(60, |rng| {
        let game = random_parity_game(rng, true, 40, 5, 3);
        let (expected, _) = solve_zielonka(&game, false);
        let radix = rng.random_range(2..=5);
        let num_groups = rng.random_range(1..=3);
        let (symbolic, all_vertices, cubes) = encode_parity_game(manager, &game, rng, radix, num_groups, true).unwrap();
        let sinks = symbolic.sinks(&all_vertices, &all_vertices).unwrap();
        // Pick an initial vertex that is not the first so that the early exit fires less often.
        let initial = manager.singleton(&cubes[rng.random_range(0..cubes.len())]).unwrap();
        let singletons: Vec<B::Ldd> = cubes.iter().map(|cube| manager.singleton(cube).unwrap()).collect();

        let epg = ExtendedParityGame::new(symbolic.with_attractor_algorithm(random_algorithm(rng)), initial, sinks);

        let mut solution = SymbolicSolution {
            winning: [manager.empty_set(), manager.empty_set()],
            strategy: [Some(LayeredStrategy::new()), Some(LayeredStrategy::new())],
        };

        let progress = silent_attractor_progress();
        for step in 0..rng.random_range(1..=6) {
            let incomplete = random_subset(manager, &singletons, rng, 0.2);
            solution = match rng.random_range(0..7) {
                0 => detect_solitair_cycles(&epg, &incomplete, solution, &progress).unwrap(),
                1 => detect_solitair_cycles_within_safe_vertices(&epg, &incomplete, solution, &progress).unwrap(),
                2 => detect_forced_cycles(&epg, &incomplete, solution, &progress).unwrap(),
                3 => detect_forced_cycles_within_safe_vertices(&epg, &incomplete, solution, &progress).unwrap(),
                4 => detect_fatal_attractors(&epg, &incomplete, solution, &progress).unwrap(),
                5 => detect_fatal_attractors_within_safe_vertices(&epg, &incomplete, solution, &progress).unwrap(),
                _ => partial_solve(&epg, &incomplete, solution, &silent_recursion_progress(), &progress).unwrap(),
            };

            for v in game.iter_vertices() {
                if let Some(winner) = solution.winner(manager, &singletons[*v]) {
                    let expected_winner = if expected[Player::Even.to_index()][*v] {
                        Player::Even
                    } else {
                        Player::Odd
                    };
                    assert_eq!(winner, expected_winner, "step {step}: vertex {v}");
                }
            }
        }

        for player in [Player::Even, Player::Odd] {
            assert_strategy_certifies(
                manager,
                &epg.game,
                &epg.initial_vertex,
                &solution,
                player,
                "chained partial solvers",
            );
        }
    });
}

/// [`solve_symbolic_zielonka`] on games with deadlocks, and on local games, with every attractor
/// algorithm: the strategies satisfy the postconditions of [`SymbolicSolution`].
fn check_zielonka_strategy_covers_the_winning_vertices<B: LddBackend>(manager: &B) {
    random_test(60, |rng| {
        let (symbolic, all_vertices) = if rng.random_bool(0.5) {
            let game = random_parity_game(rng, false, 40, 5, 3);
            let radix = rng.random_range(2..=5);
            let num_groups = rng.random_range(1..=3);
            let (symbolic, all_vertices, _) = encode_parity_game(manager, &game, rng, radix, num_groups, true).unwrap();
            (symbolic, all_vertices)
        } else {
            let width = rng.random_range(2..=4);
            let domain = rng.random_range(2..=4);
            random_local_parity_game(manager, rng, width, domain, 4, true).unwrap()
        };
        let sinks = symbolic.sinks(&all_vertices, &all_vertices).unwrap();
        let initial = manager.singleton(&manager.vectors(&all_vertices)[0]).unwrap();
        let epg = ExtendedParityGame::new(symbolic.with_attractor_algorithm(random_algorithm(rng)), initial, sinks);

        let (_, solution) = solve_symbolic_zielonka(&epg, false).unwrap();
        for player in [Player::Even, Player::Odd] {
            assert_strategy_certifies(manager, &epg.game, &epg.initial_vertex, &solution, player, "zielonka");
        }
    });
}

merc_symbolic::backend_tests!(
    test_chained_partial_solvers_keep_a_certified_strategy => check_chained_partial_solvers_keep_a_certified_strategy,
    test_zielonka_strategy_covers_the_winning_vertices => check_zielonka_strategy_covers_the_winning_vertices,
    test_partial_solve_is_sound => check_partial_solve_is_sound,
    test_cycle_detectors_are_sound => check_cycle_detectors_are_sound,
    test_partial_solving_is_sound_with_incomplete_vertices => check_partial_solving_is_sound_with_incomplete_vertices,
    test_partial_solving_computes_a_valid_strategy => check_partial_solving_computes_a_valid_strategy,
    test_detect_solitair_cycles_finds_the_fixture_cycle => check_detect_solitair_cycles_finds_the_fixture_cycle,
    test_detect_forced_cycles_finds_the_fixture_cycle => check_detect_forced_cycles_finds_the_fixture_cycle,
    test_detect_fatal_attractors_finds_the_fixture_cycle => check_detect_fatal_attractors_finds_the_fixture_cycle,
);
