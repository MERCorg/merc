use criterion::BenchmarkId;
use criterion::Criterion;
use criterion::criterion_group;
use criterion::criterion_main;
use rand::SeedableRng;
use rand::rngs::StdRng;

use oxidd::ldd::Value;

use benchmarks_vpg::chain_parity_game;
use benchmarks_vpg::encode_solve_case;
use benchmarks_vpg::local_solve_case;
use merc_symbolic::LDD_CACHE_CAPACITY;
use merc_symbolic::LDD_NODE_CAPACITY;
use merc_vpg::AttractorAlgorithm;
use merc_vpg::ParityGame;
use merc_vpg::random_parity_game;
use merc_vpg::solve_symbolic_zielonka;
use merc_vpg::verify_symbolic_strategy;

/// Fixed seed so every run solves the exact same synthetic games.
const SEED: u64 = 0x5017_e5ca_1e57_0a7e;

/// A game to solve, rebuilt for every algorithm and for solving with and without a strategy.
enum SolveCase {
    /// An explicit game, encoded by [`encode_solve_case`].
    Explicit(ParityGame),
    /// A [`local_solve_case`] with the given width and domain.
    Local(usize, Value),
}

/// Times solving without a strategy, solving with a strategy, and verifying that strategy, for every
/// [`AttractorAlgorithm`]. The difference between the first two is the cost of computing the
/// strategy. The frontier algorithm keeps the benchmark names without a suffix.
///
/// The random total games have attractors with few layers; the chains of [`chain_parity_game`]
/// have one attractor layer per vertex; the local games have transition groups that start below the
/// first position.
fn bench_solve_with_strategy(c: &mut Criterion) {
    let mut group = c.benchmark_group("solve_with_strategy");

    const NUM_PRIORITIES: usize = 6;
    let mut cases: Vec<(String, SolveCase)> = Vec::new();
    for (num_vertices, out_degree) in [(1_000, 2), (5_000, 2), (20_000, 2), (5_000, 4), (20_000, 4)] {
        let mut rng = StdRng::seed_from_u64(SEED);
        cases.push((
            format!("{num_vertices}v_{out_degree}d"),
            SolveCase::Explicit(random_parity_game(
                &mut rng,
                true,
                num_vertices,
                NUM_PRIORITIES,
                out_degree,
            )),
        ));
    }
    for num_vertices in [500, 2_000] {
        let mut rng = StdRng::seed_from_u64(SEED);
        cases.push((
            format!("{num_vertices}v_chain"),
            SolveCase::Explicit(chain_parity_game(&mut rng, num_vertices, NUM_PRIORITIES)),
        ));
    }
    for width in [6, 8] {
        cases.push((format!("local_w{width}"), SolveCase::Local(width, 4)));
    }

    for (parameter, case) in &cases {
        for algorithm in [
            AttractorAlgorithm::Frontier,
            AttractorAlgorithm::Chaining,
            AttractorAlgorithm::Saturation,
        ] {
            let suffix = match algorithm {
                AttractorAlgorithm::Frontier => "",
                AttractorAlgorithm::Chaining => "_chaining",
                AttractorAlgorithm::Saturation => "_saturation",
            };
            let manager = oxidd::ldd::new_manager(LDD_NODE_CAPACITY, LDD_CACHE_CAPACITY, 1);
            let encode = |compute_strategy| {
                let mut rng = StdRng::seed_from_u64(SEED);
                match case {
                    SolveCase::Explicit(explicit) => {
                        encode_solve_case(&manager, &mut rng, explicit, compute_strategy, algorithm)
                    }
                    SolveCase::Local(width, domain) => {
                        local_solve_case(&manager, &mut rng, *width, *domain, compute_strategy, algorithm)
                    }
                }
                .unwrap()
            };
            let without = encode(false);
            let with = encode(true);

            group.bench_function(BenchmarkId::new(format!("solve{suffix}"), parameter), |b| {
                b.iter(|| solve_symbolic_zielonka(&without, false).unwrap());
            });

            // Building the strategy can exhaust the LDD node table; report that instead of timing it.
            let solution = match solve_symbolic_zielonka(&with, false) {
                Ok((_, solution)) => solution,
                Err(error) => {
                    eprintln!("  [{parameter}{suffix}] solving with a strategy failed: {error}");
                    continue;
                }
            };

            for (player, strategy) in ["Even", "Odd"].iter().zip(&solution.strategy) {
                let strategy = strategy.as_ref().expect("compute_strategy is set");
                eprintln!(
                    "  [{parameter}{suffix}] {player}'s strategy: {} pieces, {} layers",
                    strategy.num_pieces(),
                    strategy.num_layers()
                );
            }

            group.bench_function(BenchmarkId::new(format!("solve_strategy{suffix}"), parameter), |b| {
                b.iter(|| solve_symbolic_zielonka(&with, false).unwrap());
            });

            group.bench_function(BenchmarkId::new(format!("verify{suffix}"), parameter), |b| {
                b.iter(|| verify_symbolic_strategy(&with.game, &with.initial_vertex, &solution).unwrap());
            });
        }
    }

    group.finish();
}

criterion_group!(
    name = benches;
    config = Criterion::default().sample_size(10);
    targets = bench_solve_with_strategy,
);
criterion_main!(benches);
