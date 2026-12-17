use std::ops::ControlFlow;

use log::debug;

use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_lts::LtsAction;
use merc_lts::LtsMultiAction;
use merc_rewriter::InnerDataRewriter;
use merc_symbolic::LddBackend;
use merc_symbolic::OxiddBackend;
use merc_symbolic::ReachabilityOptions;
use merc_symbolic::ReachabilityResult;
use merc_symbolic::SummandGroup;
use merc_symbolic::SymbolicLPS;
use merc_symbolic::SymbolicLps;
use merc_symbolic::SymbolicLpsOptions;
use merc_symbolic::SymbolicLts;
use merc_symbolic::TransitionGroup;
use merc_symbolic::reachability_with_callback;
use merc_utilities::MercError;
use merc_utilities::Timing;

use crate::explore_explicit::ExplicitLinearProcessSpecification;
use crate::linear_process::LinearProcessSpecification;
use crate::transformations::LpsTransformation;

/// Explore the linear process specification using symbolic reachability.
///
/// The summand machinery (read/write positions, condition enumeration) is reused
/// from the explicit [`ExplicitLinearProcessSpecification`] via the generic
/// [`SymbolicLps`] adapter, so LPS and PBES symbolic exploration share one
/// implementation. The `encoding` decides how the summands are distributed over
/// the transition groups and in which order their parameters are stored,
/// mirroring the `--groups` and `--reorder` options of mCRL2's `lpsreach`.
///
/// The `transformations` are applied to the LPS first, and `rewriter` evaluates its data expressions,
/// see [`ExplicitLinearProcessSpecification::new`] for the requirements on both.
///
/// This only reports the reachable state (and, when requested, deadlock)
/// count; it does not retain the transition relation or action labels
/// discovered along the way. Use [`explore_lps_symbolic_to_sym`] to keep those
/// and write a real symbolic LTS.
///
/// `storage` is the decision diagram library that explores, see [`LddBackend`].
///
/// `on_iteration` is called after every iteration of the exploration with the number of iterations that
/// have completed and the states found so far, and stops the exploration early by returning
/// [`ControlFlow::Break`], see [`merc_symbolic::reachability_with_callback`].
#[allow(clippy::too_many_arguments)]
pub fn explore_lps_symbolic<B: LddBackend, F: FnMut(usize, &B::Ldd) -> ControlFlow<()>>(
    storage: &B,
    lps: &LinearProcessSpecification,
    rewriter: &InnerDataRewriter,
    transformations: &[LpsTransformation],
    encoding: &SymbolicLpsOptions,
    options: &ReachabilityOptions,
    timing: &Timing,
    on_iteration: F,
) -> Result<ReachabilityResult<B>, MercError> {
    let lps = ExplicitLinearProcessSpecification::new(lps, rewriter, transformations)?;
    let symbolic = SymbolicLps::with_options(storage, lps, encoding)?;
    debug!("{symbolic:?}");

    reachability_with_callback(storage, &symbolic, options, timing, on_iteration)
}

/// Explore the linear process specification using symbolic reachability and
/// assemble the result into a [`SymbolicLts`] carrying the real data
/// specification, process parameters, parameter values, action labels and
/// transition relation — suitable for [`merc_symbolic::write_symbolic_lts`].
///
/// `on_iteration` is called after every iteration of the exploration with the number of iterations that
/// have completed and the states found so far, and stops the exploration early by returning
/// [`ControlFlow::Break`], see [`merc_symbolic::reachability_with_callback`].
#[allow(clippy::too_many_arguments)]
pub fn explore_lps_symbolic_to_sym<B: LddBackend, F: FnMut(usize, &B::Ldd) -> ControlFlow<()>>(
    storage: &B,
    lps: &LinearProcessSpecification,
    rewriter: &InnerDataRewriter,
    transformations: &[LpsTransformation],
    encoding: &SymbolicLpsOptions,
    options: &ReachabilityOptions,
    timing: &Timing,
    on_iteration: F,
) -> Result<ExploredSymbolicLts<B>, MercError> {
    let lps = ExplicitLinearProcessSpecification::new(lps, rewriter, transformations)?;
    let symbolic = SymbolicLps::with_options(storage, lps, encoding)?;
    debug!("{symbolic:?}");

    let result = reachability_with_callback(storage, &symbolic, options, timing, on_iteration)?;

    let permuted = symbolic.lps();
    let inner = permuted.inner();

    // The data specification never changes during exploration, so it is only
    // converted once here rather than tracked incrementally.
    let data_specification = inner.transformed().lps().data_specification.clone();

    // The process parameters in the order of the diagram levels.
    let process_parameters = permuted.permute(inner.parameters());

    // The values observed for each process parameter, in the dense order the
    // diagrams use, i.e. matching the LDD values stored at that position.
    let interning = symbolic.interning();
    let mut parameter_values: Vec<Vec<DataExpression>> = Vec::with_capacity(process_parameters.len());
    for position in 0..interning.num_positions() {
        let values = interning
            .values(position)
            .into_iter()
            .map(|index| inner.value(index))
            .collect();
        parameter_values.push(values);
    }

    // The action labels observed during exploration, again in dense order.
    let action_labels = interning
        .labels()
        .iter()
        .map(|label| label.to_lts_multi_action())
        .collect::<Result<Vec<LtsMultiAction<LtsAction>>, _>>()?;

    // Every transition group, translated from diagram positions to the
    // process parameters they read/write.
    let mut summand_groups = Vec::with_capacity(result.groups.len());
    for group in &result.groups {
        let read_parameters: Vec<DataVariable> = group
            .read_indices()
            .iter()
            .map(|&position| process_parameters[position as usize].clone())
            .collect();
        let write_parameters: Vec<DataVariable> = group
            .write_indices()
            .iter()
            .map(|&position| process_parameters[position as usize].clone())
            .collect();

        summand_groups.push(SummandGroup::new(
            storage,
            &process_parameters,
            read_parameters,
            write_parameters,
            group.relation().clone(),
        )?);
    }

    let lts = SymbolicLts::new(
        data_specification,
        process_parameters,
        result.states,
        symbolic.initial_state().clone(),
        summand_groups,
        action_labels,
        parameter_values,
    );

    Ok(ExploredSymbolicLts {
        lts,
        deadlocks: result.deadlocks,
        complete: result.complete,
    })
}

/// The result of [`explore_lps_symbolic_to_sym`].
pub struct ExploredSymbolicLts<B: LddBackend = OxiddBackend> {
    /// The explored symbolic LTS.
    pub lts: SymbolicLts<LtsMultiAction<LtsAction>, B>,

    /// The deadlock states, when they were requested.
    pub deadlocks: Option<B::Ldd>,

    /// Whether the fixpoint was reached, see [`ReachabilityResult::complete`].
    pub complete: bool,
}
