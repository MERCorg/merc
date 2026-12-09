use log::debug;
use mcrl2::DataRewriter;
use mcrl2::SrfPbes;
use merc_symbolic::LddBackend;
use merc_symbolic::OxiddBackend;
use merc_symbolic::ReachabilityOptions;
use merc_symbolic::SymbolicLPS;
use merc_symbolic::SymbolicLps;
use merc_symbolic::SymbolicLpsOptions;
use merc_symbolic::Value;
use merc_symbolic::VariableOrder;
use merc_symbolic::reachability_with_options;
use merc_utilities::MercError;
use merc_utilities::Timing;
use merc_vpg::Player;
use merc_vpg::Priority;
use merc_vpg::SymbolicParityGame;

use crate::explore_srf::PbesSrfLps;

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
    pub game: SymbolicParityGame<B>,
}

/// Explores a PBES in SRF normal form into a symbolic parity game, using LDD-based reachability.
///
/// State vectors have layout `[equation_index, param_0, …, param_{n-1}]`. The summand machinery
/// (equation-index gating via `prepare`, condition enumeration, read/write positions) is reused
/// from the explicit [`PbesSrfLps`] through the generic [`SymbolicLps`] adapter, shared with LPS
/// symbolic exploration.
///
/// The `encoding` decides how the equations are distributed over the transition groups and in
/// which order their parameters are stored, mirroring the `--groups` and `--reorder` options of
/// mCRL2's `pbessolvesymbolic`, and [`ReachabilityOptions::cached`] its `--cached` option: every
/// group then remembers the parameter values it has already learned successors for, instead of
/// re-enumerating them. `options` selects how the transition groups are applied, as for LPS symbolic
/// exploration.
///
/// Without an explicit variable order ([`VariableOrder::None`]) the equation index is stored at the
/// last level. Every summand reads the equation index, so at the first level it would be the top
/// position of every transition group, and saturation would then fire all groups at the root and
/// lose its locality. Any other order is used as given.
///
/// Deadlock detection is always requested internally, regardless of
/// [`ReachabilityOptions::detect_deadlocks`], since the resulting sinks are needed to build the game;
/// there is no `--detect-deadlocks` flag here, unlike `merc-sym`/`merc-lps`.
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
    timing: &Timing,
) -> Result<SymbolicPbes<B>, MercError> {
    debug_assert!(
        srf_pbes.is_unified(),
        "explore_pbes_symbolic requires a PBES whose equations share one parameter vector; \
         call `SrfPbes::unify_parameters` on it first"
    );
    let lps = PbesSrfLps::new(srf_pbes, rewriter)?;
    let encoding = srf_encoding(&lps, encoding);
    let symbolic = SymbolicLps::with_options(storage, lps, &encoding)?;
    debug!("{symbolic:?}");

    // `with_options` wraps the LPS in a `PermutedLps` to realise `--reorder`, so the equation
    // index (position 0 of the unpermuted state vector) is not necessarily at level 0.
    let level = symbolic.lps().position_of(0);

    let options = ReachabilityOptions {
        detect_deadlocks: true,
        ..*options
    };
    let result = reachability_with_options(storage, &symbolic, &options, timing)?;
    let sinks = result
        .deadlocks
        .expect("detect_deadlocks was requested, so deadlocks must be Some");

    let info = symbolic.lps().inner().equation_info();
    let blocks: Vec<(Value, Player, Priority)> = symbolic
        .interning()
        .values(level)
        .into_iter()
        .enumerate()
        .map(|(value, equation)| (value as Value, info[equation].player, info[equation].priority))
        .collect();

    let game = SymbolicParityGame::from_block_index(
        storage,
        &result.groups,
        result.states.clone(),
        level,
        &blocks,
        compute_strategy,
    )?;

    Ok(SymbolicPbes {
        vertices: result.states,
        initial_vertex: symbolic.initial_state().clone(),
        sinks,
        game,
    })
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
    debug_assert!(
        srf_pbes.is_unified(),
        "explore_pbes_symbolic requires a PBES whose equations share one parameter vector; \
         call `SrfPbes::unify_parameters` on it first"
    );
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
