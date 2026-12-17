#![forbid(unsafe_code)]

//! Shared helpers for benchmarking [`merc_vpg::SymbolicParityGame::attractor`] against
//! [`merc_vpg::SymbolicParityGame::attractor_naive`] and
//! [`merc_vpg::SymbolicParityGame::attractor_chaining`]: the incremental `todo`-frontier attractor,
//! the naive one that recomputes control predecessors of the whole set every round instead of only
//! its newest layer, and the one that chains the transition groups within a round (see their doc
//! comments for why they agree on the result), and for solving with and without a strategy.
//! `crates/vpg/tests/random_symbolic_game_test.rs` checks that agreement; these benchmarks only
//! compare how much work each spends getting there.

use rand::RngExt;
use rand::rngs::StdRng;

use oxidd::ldd::LDDFunction;
use oxidd::ldd::LDDManagerRef;
use oxidd::ldd::Value;

use merc_symbolic::fix_element;
use merc_utilities::MercError;
use merc_vpg::AttractorAlgorithm;
use merc_vpg::AttractorProgress;
use merc_vpg::ExtendedParityGame;
use merc_vpg::ParityGame;
use merc_vpg::ParityGameBuilder;
use merc_vpg::Player;
use merc_vpg::Priority;
use merc_vpg::SymbolicParityGame;
use merc_vpg::VertexIndex;
use merc_vpg::encode_parity_game;
use merc_vpg::random_local_parity_game;
use merc_vpg::random_parity_game;

/// A synthetic symbolic parity game together with the target (`alpha`, `u`) an attractor
/// benchmark runs against: the vertices at the game's own highest priority, so the attractor
/// actually grows over several iterations instead of converging immediately.
pub struct AttractorCase {
    pub game: SymbolicParityGame,
    pub alpha: Player,
    pub u: LDDFunction,
}

/// A progress tracker that never actually prints (interval far longer than any benchmark run) —
/// [`merc_vpg::SymbolicParityGame::attractor`]/`attractor_naive` require one, but a benchmark has
/// nothing useful for it to say.
pub fn silent_attractor_progress() -> AttractorProgress {
    AttractorProgress::new(|_| {}, 3600)
}

/// Builds a random explicit parity game (`num_vertices` vertices, `num_priorities` priorities, up
/// to `out_degree` outgoing edges per vertex, always total) and encodes it symbolically with a
/// `radix`-ary state vector split over `num_groups` transition relations per owner — see
/// [`merc_vpg::random_parity_game`] and [`merc_vpg::encode_parity_game`] for the generators this
/// wraps.
///
/// Never asks for a strategy: these benchmarks are about the attractor *set* computation, and
/// computing a strategy alongside it would fold a second, unrelated cost into the comparison.
pub fn generate_attractor_case(
    manager: &LDDManagerRef,
    rng: &mut StdRng,
    num_vertices: usize,
    num_priorities: usize,
    out_degree: usize,
    radix: Value,
    num_groups: usize,
) -> Result<AttractorCase, MercError> {
    let explicit = random_parity_game(rng, true, num_vertices, num_priorities, out_degree);
    let (game, all_vertices, _cubes) = encode_parity_game(manager, &explicit, rng, radix, num_groups, false)?;

    let (priority, u) = game
        .max_priority(&all_vertices)?
        .expect("a non-empty game has at least one priority");
    let alpha = Player::from_priority(priority);

    Ok(AttractorCase { game, alpha, u })
}

/// Builds a [`merc_vpg::random_local_parity_game`] of `width` positions with values below `domain`,
/// with as target the vertices whose last position is 0 for Even: only groups below position 0 can
/// pull vertices into that target.
pub fn generate_local_attractor_case(
    manager: &LDDManagerRef,
    rng: &mut StdRng,
    width: usize,
    domain: Value,
) -> Result<AttractorCase, MercError> {
    let (game, all_vertices) = random_local_parity_game(manager, rng, width, domain, 4, false)?;
    let u = fix_element(manager, &all_vertices, width - 1, 0)?;
    Ok(AttractorCase {
        game,
        alpha: Player::Even,
        u,
    })
}

/// Encodes `explicit` like [`generate_attractor_case`], but with `compute_strategy`, and wraps it
/// as an [`ExtendedParityGame`] whose initial vertex is the first vertex of `explicit`.
pub fn encode_solve_case(
    manager: &LDDManagerRef,
    rng: &mut StdRng,
    explicit: &ParityGame,
    compute_strategy: bool,
    algorithm: AttractorAlgorithm,
) -> Result<ExtendedParityGame, MercError> {
    let (game, all_vertices, cubes) = encode_parity_game(manager, explicit, rng, 3, 2, compute_strategy)?;

    let sinks = game.sinks(&all_vertices, &all_vertices)?;
    let initial = merc_symbolic::LddOps::singleton(manager, &cubes[0])?;
    Ok(ExtendedParityGame::new(
        game.with_attractor_algorithm(algorithm),
        initial,
        sinks,
    ))
}

/// A [`merc_vpg::random_local_parity_game`] of `width` positions with values below `domain` and four
/// priorities, solved from its first vertex.
pub fn local_solve_case(
    manager: &LDDManagerRef,
    rng: &mut StdRng,
    width: usize,
    domain: Value,
    compute_strategy: bool,
    algorithm: AttractorAlgorithm,
) -> Result<ExtendedParityGame, MercError> {
    let (game, all_vertices) = random_local_parity_game(manager, rng, width, domain, 4, compute_strategy)?;

    let sinks = game.sinks(&all_vertices, &all_vertices)?;
    let first = merc_symbolic::LddOps::vectors(manager, &all_vertices)
        .into_iter()
        .next()
        .expect("the game has at least one vertex");
    let initial = merc_symbolic::LddOps::singleton(manager, &first)?;
    Ok(ExtendedParityGame::new(
        game.with_attractor_algorithm(algorithm),
        initial,
        sinks,
    ))
}

/// A chain of `num_vertices` vertices with random owners and priorities below `num_priorities`, in
/// which vertex `i` only moves to `i - 1` and vertex 0, the only one with the highest priority,
/// loops. The attractor of vertex 0 has one layer per vertex, the worst case for a
/// [`merc_vpg::LayeredStrategy`].
pub fn chain_parity_game(rng: &mut StdRng, num_vertices: usize, num_priorities: usize) -> ParityGame {
    let mut builder = ParityGameBuilder::new(VertexIndex::new(0));
    builder.add_vertex(VertexIndex::new(0), Player::Even, Priority::new(2 * num_priorities));
    for v in 1..num_vertices {
        let owner = Player::from_index(rng.random_range(0..2));
        builder.add_vertex(
            VertexIndex::new(v),
            owner,
            Priority::new(rng.random_range(0..num_priorities)),
        );
    }

    builder.add_edge(VertexIndex::new(0), VertexIndex::new(0));
    for v in 1..num_vertices {
        builder.add_edge(VertexIndex::new(v), VertexIndex::new(v - 1));
    }
    builder.finish(false, true)
}
