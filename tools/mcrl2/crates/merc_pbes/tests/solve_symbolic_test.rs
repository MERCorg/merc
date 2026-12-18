use std::time::Duration;

use mcrl2::Pbes;
use mcrl2::SrfPbes;
use merc_explore::CachingStrategy;
use merc_explore::ExplorationStrategy;
use merc_symbolic::ExplorationStrategy as SymbolicExplorationStrategy;
use merc_symbolic::LDD_CACHE_CAPACITY;
use merc_symbolic::LDD_NODE_CAPACITY;
use merc_symbolic::ReachabilityOptions;
use merc_symbolic::SymbolicLpsOptions;
use merc_utilities::Timing;
use merc_vpg::ExtendedParityGame;
use merc_vpg::PG;
use merc_vpg::ParityGameBuilder;
use merc_vpg::PartialSolver;
use merc_vpg::Player;
use merc_vpg::VertexIndex;
use merc_vpg::solve_symbolic_zielonka_from;
use merc_vpg::solve_zielonka;
use merc_vpg::verify_symbolic_strategy;

use mcrl2::DataRewriter;
use mcrl2::RewriteStrategy;
use merc_pbes::OnTheFlyOptions;
use merc_pbes::explore_pbes_symbolic_game;
use merc_pbes::explore_srf_pbes;

/// The reachability options to explore with: the default, and saturation in rounds without learning
/// time, which stops every pass right after it learned something.
fn reachability_options() -> [ReachabilityOptions; 2] {
    [
        ReachabilityOptions::default(),
        ReachabilityOptions {
            strategy: SymbolicExplorationStrategy::Saturation,
            saturation_rounds: Some(Duration::ZERO),
            ..ReachabilityOptions::default()
        },
    ]
}

/// Converts `pbes` to SRF form and unifies its parameter lists for the explicit path.
fn unified_srf(pbes: &Pbes) -> SrfPbes {
    let mut srf = SrfPbes::from(pbes).expect("Failed to convert to SRF");
    srf.unify_parameters(false, true).expect("Failed to unify parameters");
    srf
}

/// Converts `pbes` to SRF form and unifies its parameter lists for the symbolic path.
fn unified_symbolic_srf(pbes: &Pbes) -> SrfPbes {
    let mut srf = SrfPbes::from(pbes).expect("Failed to convert to SRF");
    srf.unify_parameters(true, false).expect("Failed to unify parameters");
    srf
}

/// Solves `pbes` both explicitly (SRF exploration + Zielonka) and symbolically (LDD reachability +
/// the symbolic Zielonka solver), and asserts the initial vertex has the same winner in both.
fn assert_symbolic_matches_explicit(pbes: &Pbes) {
    // Normalise to positive normal form so the SRF converter accepts it.
    let mut pbes = pbes.clone();
    pbes.normalize();
    let pbes = &pbes;

    let input_spec = unified_srf(pbes);
    let rewriter = DataRewriter::new(&input_spec.data_specification(), RewriteStrategy::default())
        .expect("the rewriter should be built");
    let game = explore_srf_pbes(
        input_spec,
        rewriter,
        ExplorationStrategy::Bfs,
        CachingStrategy::None,
        false,
        &Timing::new(),
        ParityGameBuilder::new(VertexIndex::new(0)),
    )
    .expect("SRF exploration failed");
    let (solution, _) = solve_zielonka(&game, false);
    let explicit_winner = if solution[Player::Even.to_index()][game.initial_vertex().value()] {
        Player::Even
    } else {
        Player::Odd
    };

    // Plain symbolic solving with every set of reachability options, and deciding vertices during
    // exploration with every partial solver, running it after every iteration so that it is exercised on these tiny games. Chaining only
    // differs from breadth-first in how pruned states are kept out of a step.
    let mut configurations: Vec<(ReachabilityOptions, Option<OnTheFlyOptions>)> = reachability_options()
        .into_iter()
        .map(|options| (options, None))
        .collect();
    for (strategy, prune_todo_set) in [
        (SymbolicExplorationStrategy::BreadthFirst, false),
        (SymbolicExplorationStrategy::BreadthFirst, true),
        (SymbolicExplorationStrategy::Chaining, true),
    ] {
        for solver in [
            PartialSolver::SolitairCycles,
            PartialSolver::ForcedCycles,
            PartialSolver::FatalAttractors,
            PartialSolver::Zielonka,
        ] {
            for within_safe_vertices in [false, true] {
                for complete_game in [false, true] {
                    configurations.push((
                        ReachabilityOptions {
                            strategy,
                            ..ReachabilityOptions::default()
                        },
                        Some(OnTheFlyOptions {
                            solver,
                            within_safe_vertices,
                            prune_todo_set,
                            min_interval: Duration::ZERO,
                            complete_game,
                        }),
                    ));
                }
            }
        }
    }

    for (options, on_the_fly) in configurations {
        // A strategy can only be verified on a complete game.
        let verify = on_the_fly.is_none_or(|on_the_fly| on_the_fly.complete_game);

        let storage = oxidd::ldd::new_manager(LDD_NODE_CAPACITY, LDD_CACHE_CAPACITY, 1);
        let input_spec = unified_symbolic_srf(pbes);
        let rewriter = DataRewriter::new(&input_spec.data_specification(), RewriteStrategy::default())
            .expect("the rewriter should be built");
        let symbolic = explore_pbes_symbolic_game(
            &storage,
            input_spec,
            rewriter,
            &SymbolicLpsOptions::default(),
            &options,
            verify,
            on_the_fly,
            &Timing::new(),
        )
        .expect("symbolic exploration failed");

        let Some(game) = symbolic.game else {
            // Aborted: the initial vertex was decided during exploration.
            assert!(
                on_the_fly.is_some_and(|on_the_fly| !on_the_fly.complete_game),
                "only an exploration that does not need the complete game is aborted"
            );
            let symbolic_winner = symbolic
                .decided
                .winner(&storage, &symbolic.initial_vertex)
                .expect("an aborted exploration decided the initial vertex");
            assert_eq!(
                explicit_winner, symbolic_winner,
                "explicit and on-the-fly solving disagree on the initial vertex's winner ({options:?}, {on_the_fly:?})"
            );
            continue;
        };

        let epg = ExtendedParityGame::new(game, symbolic.initial_vertex, symbolic.sinks);

        // Force a full solve (no early termination) when verifying.
        let (symbolic_winner, symbolic_solution) =
            solve_symbolic_zielonka_from(&epg, Some(&symbolic.unexpanded), symbolic.decided, !verify)
                .expect("symbolic solve failed");

        assert_eq!(
            explicit_winner, symbolic_winner,
            "explicit and symbolic solvers disagree on the initial vertex's winner ({options:?}, {on_the_fly:?})"
        );

        if verify {
            verify_symbolic_strategy(&epg.game, &epg.initial_vertex, &symbolic_solution).unwrap_or_else(|error| {
                panic!("native strategy certification failed ({options:?}, {on_the_fly:?}): {error}")
            });
        }
    }
}

fn assert_symbolic_matches_explicit_from_text(text: &str) {
    let pbes = Pbes::from_text(text).expect("Failed to parse PBES");
    assert_symbolic_matches_explicit(&pbes);
}

#[test]
#[cfg_attr(miri, ignore)] // Oxidd does not work with miri
fn test_simple_mu_true() {
    assert_symbolic_matches_explicit_from_text("pbes mu X = val(true); init X;");
}

#[test]
#[cfg_attr(miri, ignore)] // Oxidd does not work with miri
fn test_simple_mu_false() {
    assert_symbolic_matches_explicit_from_text("pbes mu X = val(false); init X;");
}

#[test]
#[cfg_attr(miri, ignore)] // Oxidd does not work with miri
fn test_simple_nu_true() {
    assert_symbolic_matches_explicit_from_text("pbes nu X = val(true); init X;");
}

#[test]
#[cfg_attr(miri, ignore)] // Oxidd does not work with miri
fn test_simple_nu_false() {
    assert_symbolic_matches_explicit_from_text("pbes nu X = val(false); init X;");
}

#[test]
#[cfg_attr(miri, ignore)] // Oxidd does not work with miri
fn test_symbolic_a_text_pbes() {
    assert_symbolic_matches_explicit_from_text(include_str!("../../../../../examples/pbes/a.text.pbes"));
}

#[test]
#[cfg_attr(miri, ignore)] // Oxidd does not work with miri
fn test_symbolic_b_text_pbes() {
    assert_symbolic_matches_explicit_from_text(include_str!("../../../../../examples/pbes/b.text.pbes"));
}

#[test]
#[cfg_attr(miri, ignore)] // Oxidd does not work with miri
fn test_symbolic_c_text_pbes() {
    assert_symbolic_matches_explicit_from_text(include_str!("../../../../../examples/pbes/c.text.pbes"));
}

#[test]
#[cfg_attr(miri, ignore)] // Oxidd does not work with miri
fn test_symbolic_random_pbes_seeds() {
    use merc_syntax::random_pbes;
    use rand::SeedableRng;

    for seed in 0u64..50 {
        let mut rng = rand::rngs::SmallRng::seed_from_u64(seed);

        // Propositional only (no quantifiers, no integers): the symbolic path enumerates every
        // parameter's domain when interning it into an LDD value, so it needs a finite one.
        let pbes_ast = random_pbes(&mut rng, 0, 0, 3, 2, 3, false, false);
        let text = pbes_ast.to_string();
        assert_symbolic_matches_explicit_from_text(&text);
    }
}
