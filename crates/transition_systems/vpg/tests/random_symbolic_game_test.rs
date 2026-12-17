use rand::RngExt;
use rand::SeedableRng;
use rand::rngs::StdRng;

use merc_io::DumpFiles;
use merc_symbolic::LddBackend;
use merc_utilities::random_test;

use merc_vpg::AttractorAlgorithm;
use merc_vpg::AttractorLayers;
use merc_vpg::AttractorProgress;
use merc_vpg::ExtendedParityGame;
use merc_vpg::LayeredStrategy;
use merc_vpg::PG;
use merc_vpg::Player;
use merc_vpg::SymbolicParityGame;
use merc_vpg::VertexIndex;
use merc_vpg::convert_symbolic_parity_game;
use merc_vpg::encode_parity_game;
use merc_vpg::random_local_parity_game;
use merc_vpg::random_parity_game;
use merc_vpg::solve_symbolic_zielonka;
use merc_vpg::verify_symbolic_strategy;
use merc_vpg::write_pg;

/// A progress tracker that never actually prints (interval far longer than any test run), for
/// tests that need one to pass but have nothing useful to say about it.
fn silent_attractor_progress() -> AttractorProgress {
    AttractorProgress::new(|_| {}, 3600)
}

/// Round-trips a random explicit parity game through the symbolic encoding and the
/// [`merc_vpg::convert_symbolic_parity_game`] oracle, checking that owners,
/// priorities and edges all survive.
fn check_random_symbolic_game_round_trip<B: LddBackend>(manager: &B) {
    random_test(100, |rng| {
        let files = DumpFiles::new("test_random_symbolic_game_round_trip");
        let game = random_parity_game(rng, true, 40, 5, 3);
        files.dump("input.pg", |writer| write_pg(writer, &game)).unwrap();
        let radix = rng.random_range(2..=5);
        let num_groups = rng.random_range(1..=3);
        let (symbolic, all_vertices, cubes) =
            encode_parity_game(manager, &game, rng, radix, num_groups, false).unwrap();

        let (decoded, decoded_cubes) = convert_symbolic_parity_game(manager, &symbolic, &all_vertices).unwrap();

        assert_eq!(decoded.num_of_vertices(), game.num_of_vertices());
        assert_eq!(decoded.num_of_edges(), game.num_of_edges());

        for v in game.iter_vertices() {
            let decoded_index = decoded_cubes
                .iter()
                .position(|cube| *cube == cubes[*v])
                .expect("every encoded vertex must round-trip through the converter");
            let decoded_vertex = VertexIndex::new(decoded_index);

            assert_eq!(decoded.owner(decoded_vertex), game.owner(v), "vertex {v}");
            assert_eq!(decoded.priority(decoded_vertex), game.priority(v), "vertex {v}");

            let expected_successors: std::collections::HashSet<_> =
                game.outgoing_edges(v).map(|e| cubes[*e.to()].clone()).collect();
            let actual_successors: std::collections::HashSet<_> = decoded
                .outgoing_edges(decoded_vertex)
                .map(|e| decoded_cubes[*e.to()].clone())
                .collect();
            assert_eq!(actual_successors, expected_successors, "vertex {v}");
        }
    });
}

/// The vertices with no outgoing edge in a non-total random game are exactly the sinks
/// reported by [`merc_vpg::SymbolicParityGame::sinks`].
fn check_random_symbolic_game_sinks_match_explicit_deadlocks<B: LddBackend>(manager: &B) {
    random_test(100, |rng| {
        let game = random_parity_game(rng, false, 40, 5, 3);
        let radix = rng.random_range(2..=5);
        let num_groups = rng.random_range(1..=3);
        let (symbolic, all_vertices, cubes) =
            encode_parity_game(manager, &game, rng, radix, num_groups, false).unwrap();

        let sinks = symbolic.sinks(&all_vertices, &all_vertices).unwrap();

        for v in game.iter_vertices() {
            let is_explicit_deadlock = game.outgoing_edges(v).next().is_none();
            let is_symbolic_sink = manager.contains(&sinks, &cubes[*v]);
            assert_eq!(is_symbolic_sink, is_explicit_deadlock, "vertex {v}");
        }
    });
}

/// [`merc_vpg::SymbolicParityGame::attractor_naive`] drops the incremental `todo` frontier that
/// [`merc_vpg::SymbolicParityGame::attractor`] uses,
/// [`merc_vpg::SymbolicParityGame::attractor_chaining`] chains the transition groups within an
/// iteration, and [`merc_vpg::SymbolicParityGame::attractor_saturation`] saturates, but all four are
/// meant to compute exactly the same least fixpoint — this checks that holds across random games,
/// targets and owning players, not just that they terminate. The variants with layers must return
/// layers that satisfy [`check_attractor_layers`]; the layers themselves do not have to be identical.
fn check_attractor_variants_agree<B: LddBackend>(manager: &B) {
    random_test(100, |rng| {
        let game = random_parity_game(rng, true, 40, 5, 3);
        let radix = rng.random_range(2..=5);
        let num_groups = rng.random_range(1..=3);
        let compute_strategy = rng.random_bool(0.5);
        let (symbolic, all_vertices, _cubes) =
            encode_parity_game(manager, &game, rng, radix, num_groups, compute_strategy).unwrap();

        assert_attractor_variants_agree(manager, rng, &symbolic, &all_vertices, compute_strategy);
    });
}

/// Same as [`check_attractor_variants_agree`], on the games of [`random_local_parity_game`], whose
/// transition groups start below position 0. Saturation only differs from a fixed point over the whole
/// set on such groups.
fn check_attractor_variants_agree_on_local_groups<B: LddBackend>(manager: &B) {
    random_test(100, |rng| {
        let width = rng.random_range(2..=4);
        let domain = rng.random_range(2..=4);
        let compute_strategy = rng.random_bool(0.5);
        let (symbolic, all_vertices) =
            random_local_parity_game(manager, rng, width, domain, 4, compute_strategy).unwrap();

        assert_attractor_variants_agree(manager, rng, &symbolic, &all_vertices, compute_strategy);
    });
}

/// The assertions of [`check_attractor_variants_agree`] for one game, with as target its highest priority
/// block or a random set of vertices, for a random player and, half of the time, a random set of
/// unexplored vertices.
fn assert_attractor_variants_agree<B: LddBackend>(
    manager: &B,
    rng: &mut impl RngExt,
    symbolic: &SymbolicParityGame<B>,
    all_vertices: &B::Ldd,
    compute_strategy: bool,
) {
    let alpha = if rng.random_bool(0.5) {
        Player::Even
    } else {
        Player::Odd
    };
    let vplayer = symbolic.players(all_vertices).unwrap();

    // Half of the runs treat a random set of vertices as not yet explored.
    let singletons: Vec<B::Ldd> = manager
        .vectors(all_vertices)
        .iter()
        .map(|cube| manager.singleton(cube).unwrap())
        .collect();
    let incomplete = rng
        .random_bool(0.5)
        .then(|| random_subset(manager, &singletons, rng, 0.3));
    let incomplete = incomplete.as_ref();

    // Target the attractor at an arbitrary priority block rather than all of one player's
    // vertices, so most runs actually grow the set over several iterations instead of
    // converging in one step, or at a random set of vertices, which is not aligned with the
    // positions that decide owner and priority.
    let u = if rng.random_bool(0.5) {
        random_subset(manager, &singletons, rng, 0.3)
    } else {
        match symbolic.max_priority(all_vertices).unwrap() {
            Some((_priority, block)) => block,
            None => return, // an empty game has nothing to attract towards
        }
    };

    let progress = silent_attractor_progress();
    let (incremental, incremental_strategy) = symbolic
        .attractor_frontier(alpha, &u, all_vertices, &vplayer, incomplete, &progress)
        .unwrap();
    let (naive, naive_strategy) = symbolic
        .attractor_naive(alpha, &u, all_vertices, &vplayer, incomplete, &progress)
        .unwrap();

    let (chaining, chaining_strategy) = symbolic
        .attractor_chaining(alpha, &u, all_vertices, &vplayer, incomplete, &progress)
        .unwrap();
    let (saturation, saturation_strategy) = symbolic
        .attractor_saturation(alpha, &u, all_vertices, &vplayer, incomplete, &progress)
        .unwrap();

    // `LDDFunction` has no `Debug` impl, so this can't be an `assert_eq!`.
    assert!(
        incremental == naive,
        "attractor and attractor_naive must compute the same attractor set"
    );
    assert!(
        incremental == chaining,
        "attractor and attractor_chaining must compute the same attractor set"
    );
    assert!(
        incremental == saturation,
        "attractor and attractor_saturation must compute the same attractor set"
    );
    assert_eq!(
        incremental_strategy.is_some(),
        compute_strategy,
        "attractor must return layers exactly when compute_strategy is set"
    );
    assert_eq!(
        naive_strategy.is_some(),
        compute_strategy,
        "attractor_naive must return layers exactly when compute_strategy is set"
    );

    if let Some(layers) = &incremental_strategy {
        check_attractor_layers(manager, symbolic, alpha, &u, &incremental, &flat_layers(layers), true);
    }
    if let Some(layers) = &naive_strategy {
        check_attractor_layers(manager, symbolic, alpha, &u, &naive, &flat_layers(layers), false);
    }
    assert_eq!(
        chaining_strategy.is_some(),
        compute_strategy,
        "attractor_chaining must return layers exactly when compute_strategy is set"
    );
    if let Some(layers) = &chaining_strategy {
        check_attractor_layers(manager, symbolic, alpha, &u, &chaining, &flat_layers(layers), false);
    }
    assert_eq!(
        saturation_strategy.is_some(),
        compute_strategy,
        "attractor_saturation must return layers exactly when compute_strategy is set"
    );
    if let Some(layers) = &saturation_strategy {
        check_attractor_layers(manager, symbolic, alpha, &u, &saturation, &flat_layers(layers), false);
    }
}

/// Solving a game of [`random_local_parity_game`] with each [`AttractorAlgorithm`] gives the same
/// winning sets, and each strategy is certified by [`verify_symbolic_strategy`].
fn check_solve_agrees_across_attractor_algorithms<B: LddBackend>(manager: &B) {
    random_test(50, |rng| {
        let width = rng.random_range(2..=4);
        let domain = rng.random_range(2..=4);
        let seed = rng.random::<u64>();

        let mut solutions = Vec::new();
        for algorithm in [
            AttractorAlgorithm::Frontier,
            AttractorAlgorithm::Chaining,
            AttractorAlgorithm::Saturation,
        ] {
            // The same seed gives the same game for every algorithm.
            let mut game_rng = StdRng::seed_from_u64(seed);
            let (symbolic, all_vertices) =
                random_local_parity_game(manager, &mut game_rng, width, domain, 4, true).unwrap();
            let sinks = symbolic.sinks(&all_vertices, &all_vertices).unwrap();
            let initial = manager.singleton(&manager.vectors(&all_vertices)[0]).unwrap();
            let epg = ExtendedParityGame::new(symbolic.with_attractor_algorithm(algorithm), initial, sinks);

            let (_, solution) = solve_symbolic_zielonka(&epg, false).unwrap();
            verify_symbolic_strategy(&epg.game, &epg.initial_vertex, &solution).unwrap();
            solutions.push((algorithm, solution.winning));
        }

        for (algorithm, winning) in &solutions[1..] {
            assert!(
                *winning == solutions[0].1,
                "solving with {algorithm:?} must give the winning sets of {:?}",
                solutions[0].0
            );
        }
    });
}

/// Asserts the postconditions of the layers of [`SymbolicParityGame::attractor`] of `u` for
/// `alpha`, given as `[L₀, L₁, …, L_k]` (see [`flat_layers`]): `L₀ = u`, the layers are pairwise
/// disjoint and their union is `attractor`, every `alpha` vertex in layer `i ≥ 1` has an edge into
/// the layers before it, into layer `i - 1` itself when `previous_layer_only`, and every opponent
/// vertex in layer `i ≥ 1` has all its edges into the layers before it.
fn check_attractor_layers<B: LddBackend>(
    manager: &B,
    game: &SymbolicParityGame<B>,
    alpha: Player,
    u: &B::Ldd,
    attractor: &B::Ldd,
    layers: &[B::Ldd],
    previous_layer_only: bool,
) {
    assert!(
        layers[0] == *u,
        "the target of the layers must be the attractor's target"
    );

    let mut below = layers[0].clone();
    for (i, layer) in layers.iter().enumerate().skip(1) {
        assert!(
            manager.is_empty(&manager.intersection(layer, &below).unwrap()),
            "layer {i} must be disjoint from the layers before it"
        );

        let sources = manager.intersection(layer, game.vertices_owned_by(alpha)).unwrap();
        let targets = if previous_layer_only { &layers[i - 1] } else { &below };
        assert!(
            game.predecessors(&sources, targets).unwrap() == sources,
            "every vertex of {alpha} in layer {i} must have an edge into the layers before it"
        );
        let opponent = manager
            .intersection(layer, game.vertices_owned_by(alpha.opponent()))
            .unwrap();
        let escape = manager.difference(game.vertices(), &below).unwrap();
        assert!(
            manager.is_empty(&game.predecessors(&opponent, &escape).unwrap()),
            "every vertex of {} in layer {i} must have all its edges into the layers before it",
            alpha.opponent()
        );

        below = manager.union(&below, layer).unwrap();
    }

    assert!(below == *attractor, "the union of the layers must be the attractor set");
}

/// The moves of `pieces` for the vertices `owned`, expanded by the definition of
/// [`LayeredStrategy`]: `(L_i ∩ owned, L₀ ∪ … ∪ L_{i-1})` for every layer `L_i`, `i ≥ 1`.
fn expand_moves<B: LddBackend>(manager: &B, pieces: &[Vec<B::Ldd>], owned: &B::Ldd) -> Vec<(B::Ldd, B::Ldd)> {
    let mut moves = Vec::new();
    for piece in pieces {
        for i in 1..piece.len() {
            let mut targets = manager.empty_set();
            for layer in &piece[..i] {
                targets = manager.union(&targets, layer).unwrap();
            }
            moves.push((manager.intersection(&piece[i], owned).unwrap(), targets));
        }
    }
    moves
}

/// Returns the target and the layers of `layers` as one list `[L₀, L₁, …, L_k]`.
fn flat_layers<B: LddBackend>(layers: &AttractorLayers<B>) -> Vec<B::Ldd> {
    let mut result = vec![layers.target().clone()];
    result.extend(layers.layers().iter().cloned());
    result
}

/// Builds an [`AttractorLayers`] from a non-empty slice `[L₀, L₁, …, L_k]`, with target `L₀`.
fn attractor_layers_from_slice<B: LddBackend>(layers: &[B::Ldd]) -> AttractorLayers<B> {
    let mut result = AttractorLayers::new(layers[0].clone());
    for layer in &layers[1..] {
        result.push_layer(layer.clone());
    }
    result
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

/// The game returned by [`SymbolicParityGame::apply_strategy`] has exactly the edges the strategy
/// allows: a vertex of the player keeps the edges into the targets of the moves whose sources
/// contain it (none when there are no such moves), and every other vertex keeps all its edges.
/// Checks [`SymbolicParityGame::successors`] vertex by vertex, and
/// [`SymbolicParityGame::predecessors`] against those successors, for random strategies that need
/// not be winning.
fn check_apply_strategy_restricts_edges_to_moves<B: LddBackend>(manager: &B) {
    random_test(100, |rng| {
        let total = rng.random_bool(0.5);
        let game = random_parity_game(rng, total, 30, 5, 3);
        let radix = rng.random_range(2..=5);
        let num_groups = rng.random_range(1..=3);
        let (symbolic, _all_vertices, cubes) =
            encode_parity_game(manager, &game, rng, radix, num_groups, true).unwrap();

        let singletons: Vec<B::Ldd> = cubes.iter().map(|cube| manager.singleton(cube).unwrap()).collect();

        let alpha = if rng.random_bool(0.5) {
            Player::Even
        } else {
            Player::Odd
        };
        let mut strategy = LayeredStrategy::new();
        let mut raw_pieces = Vec::new();
        for _ in 0..rng.random_range(0..=3) {
            // Arbitrary layers, so a vertex can be in several layers of a piece.
            let layers: Vec<B::Ldd> = (0..rng.random_range(1..=4))
                .map(|_| random_subset(manager, &singletons, rng, 0.3))
                .collect();
            strategy.push_attractor(attractor_layers_from_slice(&layers));
            raw_pieces.push(layers);
        }

        let restricted = symbolic.apply_strategy(alpha, &strategy).unwrap();
        let moves = expand_moves(manager, &raw_pieces, symbolic.vertices_owned_by(alpha));

        let mut restricted_successors = Vec::new();
        for v in game.iter_vertices() {
            let unrestricted = symbolic.successors(&singletons[*v]).unwrap();
            let expected = if game.owner(v) == alpha {
                let mut allowed = manager.empty_set();
                for (sources, targets) in &moves {
                    if manager.contains(sources, &cubes[*v]) {
                        allowed = manager.union(&allowed, targets).unwrap();
                    }
                }
                manager.intersection(&unrestricted, &allowed).unwrap()
            } else {
                unrestricted
            };

            let actual = restricted.successors(&singletons[*v]).unwrap();
            assert!(
                actual == expected,
                "vertex {v} must keep exactly the edges allowed by the strategy"
            );
            restricted_successors.push(actual);
        }

        let u = random_subset(manager, &singletons, rng, 0.3);
        let v = random_subset(manager, &singletons, rng, 0.3);
        let mut expected = manager.empty_set();
        for vertex in game.iter_vertices() {
            if manager.contains(&u, &cubes[*vertex])
                && !manager.is_empty(&manager.intersection(&restricted_successors[*vertex], &v).unwrap())
            {
                expected = manager.union(&expected, &singletons[*vertex]).unwrap();
            }
        }
        assert!(
            restricted.predecessors(&u, &v).unwrap() == expected,
            "predecessors must agree with the restricted successors"
        );
    });
}

/// On a game restricted to a strategy with [`SymbolicParityGame::apply_strategy`], every attractor
/// variant (and [`SymbolicParityGame::attractor`] with saturation, which falls back to chaining)
/// computes the attractor of the restricted edges, checked against an explicit fixpoint over the
/// restricted successors, and its layers satisfy the layer contract on the restricted edges.
fn check_attractors_on_restricted_games_match_explicit_attractor<B: LddBackend>(manager: &B) {
    random_test(60, |rng| {
        let width = rng.random_range(2..=3);
        let domain = rng.random_range(2..=4);
        let compute_strategy = rng.random_bool(0.5);
        let (symbolic, all_vertices) =
            random_local_parity_game(manager, rng, width, domain, 4, compute_strategy).unwrap();
        let cubes = manager.vectors(&all_vertices);
        let singletons: Vec<B::Ldd> = cubes.iter().map(|cube| manager.singleton(cube).unwrap()).collect();

        let restricted_player = if rng.random_bool(0.5) {
            Player::Even
        } else {
            Player::Odd
        };
        let mut strategy = LayeredStrategy::new();
        for _ in 0..rng.random_range(0..=3) {
            let layers: Vec<B::Ldd> = (0..rng.random_range(1..=4))
                .map(|_| random_subset(manager, &singletons, rng, 0.4))
                .collect();
            strategy.push_attractor(attractor_layers_from_slice(&layers));
        }
        let restricted = symbolic
            .apply_strategy(restricted_player, &strategy)
            .unwrap()
            .with_attractor_algorithm(AttractorAlgorithm::Saturation);

        // Successors of every vertex in the restricted game.
        let successors: Vec<B::Ldd> = singletons.iter().map(|s| restricted.successors(s).unwrap()).collect();

        let alpha = if rng.random_bool(0.5) {
            Player::Even
        } else {
            Player::Odd
        };
        let v = random_subset(manager, &singletons, rng, 0.8);
        let u = manager
            .intersection(&random_subset(manager, &singletons, rng, 0.3), &v)
            .unwrap();
        let incomplete = rng
            .random_bool(0.5)
            .then(|| random_subset(manager, &singletons, rng, 0.3));
        let vplayer = restricted.players(&v).unwrap();

        // The explicit attractor.
        let mut expected = u.clone();
        loop {
            let mut grown = expected.clone();
            for (index, singleton) in singletons.iter().enumerate() {
                if !manager.contains(&v, &cubes[index]) || manager.contains(&expected, &cubes[index]) {
                    continue;
                }
                let into = manager.intersection(&successors[index], &expected).unwrap();
                let within = manager.intersection(&successors[index], &v).unwrap();
                let pulled = if manager.contains(restricted.vertices_owned_by(alpha), &cubes[index]) {
                    !manager.is_empty(&into)
                } else {
                    let unexplored = incomplete
                        .as_ref()
                        .is_some_and(|incomplete| manager.contains(incomplete, &cubes[index]));
                    !unexplored
                        && !manager.is_empty(&into)
                        && manager.is_empty(&manager.difference(&within, &expected).unwrap())
                };
                if pulled {
                    grown = manager.union(&grown, singleton).unwrap();
                }
            }
            if grown == expected {
                break;
            }
            expected = grown;
        }

        let progress = silent_attractor_progress();
        let incomplete = incomplete.as_ref();
        let results = [
            (
                "attractor_frontier",
                restricted
                    .attractor_frontier(alpha, &u, &v, &vplayer, incomplete, &progress)
                    .unwrap(),
            ),
            (
                "attractor_chaining",
                restricted
                    .attractor_chaining(alpha, &u, &v, &vplayer, incomplete, &progress)
                    .unwrap(),
            ),
            (
                "attractor_naive",
                restricted
                    .attractor_naive(alpha, &u, &v, &vplayer, incomplete, &progress)
                    .unwrap(),
            ),
            (
                "attractor (saturation on a restricted game)",
                restricted
                    .attractor(alpha, &u, &v, &vplayer, incomplete, &progress)
                    .unwrap(),
            ),
        ];

        for (label, (set, layers)) in results {
            assert!(
                set == expected,
                "{label}: must compute the attractor of the restricted edges"
            );
            assert_eq!(
                layers.is_some(),
                compute_strategy,
                "{label}: layers iff compute_strategy"
            );
            if let Some(layers) = layers {
                let layers = flat_layers(&layers);
                assert!(
                    layers[0] == u,
                    "{label}: the target of the layers must be the attractor's target"
                );
                let mut below = layers[0].clone();
                for (i, layer) in layers.iter().enumerate().skip(1) {
                    assert!(
                        manager.is_empty(&manager.intersection(layer, &below).unwrap()),
                        "{label}: layer {i} must be disjoint from the layers before it"
                    );
                    let sources = manager
                        .intersection(layer, restricted.vertices_owned_by(alpha))
                        .unwrap();
                    assert!(
                        restricted.predecessors(&sources, &below).unwrap() == sources,
                        "{label}: every vertex of {alpha} in layer {i} must have a restricted edge into the layers before it"
                    );
                    let opponent = manager
                        .intersection(layer, restricted.vertices_owned_by(alpha.opponent()))
                        .unwrap();
                    let escape = manager.difference(&v, &below).unwrap();
                    assert!(
                        manager.is_empty(&restricted.predecessors(&opponent, &escape).unwrap()),
                        "{label}: every opponent vertex in layer {i} must have all its restricted edges within V into the layers before it"
                    );
                    below = manager.union(&below, layer).unwrap();
                }
                assert!(below == set, "{label}: the union of the layers must be the attractor");
            }
        }
    });
}

merc_symbolic::backend_tests!(
    test_attractors_on_restricted_games_match_explicit_attractor => check_attractors_on_restricted_games_match_explicit_attractor,
    test_random_symbolic_game_round_trip => check_random_symbolic_game_round_trip,
    test_random_symbolic_game_sinks_match_explicit_deadlocks => check_random_symbolic_game_sinks_match_explicit_deadlocks,
    test_attractor_variants_agree => check_attractor_variants_agree,
    test_attractor_variants_agree_on_local_groups => check_attractor_variants_agree_on_local_groups,
    test_apply_strategy_restricts_edges_to_moves => check_apply_strategy_restricts_edges_to_moves,
    test_solve_agrees_across_attractor_algorithms => check_solve_agrees_across_attractor_algorithms,
);
