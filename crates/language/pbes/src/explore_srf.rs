use std::collections::HashMap;
use std::ops::ControlFlow;
use std::ops::Range;
use std::sync::Arc;

use merc_aterm::ConcurrentTermSet;
use merc_aterm::Term;
use merc_data::DataExpression;
use merc_data::is_bool_literal;
use merc_data::mark_occurrences;
use merc_enumerate::EnumerationError;
use merc_enumerate::EnumerationPlans;
use merc_explore::LPS;
use merc_explore::StateEffect;
use merc_explore::Summand;
use merc_rewriter::DataRewriterContext;
use merc_rewriter::InnerDataRewriter;
use merc_sabre::InnerRewriter;
use merc_sabre::utilities::Shadowed;
use merc_sabre::utilities::VecSubstitution;
use merc_utilities::MercError;
use merc_vpg::Player;
use merc_vpg::Priority;

use crate::FixpointSymbol;
use crate::PropositionalVariableInstantiation;
use crate::SrfPbes;
use crate::SrfSummand;
use crate::explore::compute_priorities;

/// Instantiates a PBES in standard recursive form into a parity game, as an [LPS] whose states are
/// the instantiations and whose transitions are the dependencies between them. [LPS::state_info]
/// gives the owner and the priority of a state: a conjunctive equation belongs to [Player::Odd], and
/// a disjunctive one to [Player::Even].
///
/// Every state is `[equation, v₁, …, vₙ]`, where `v₁, …, vₙ` are the indices of the values of the
/// parameters. The equations all have the same parameters, see
/// [unify_parameters](crate::unify_parameters), so every summand has a [StateEffect::Positions].
/// Symbolic exploration needs that. The states of a [PbesExplorer](crate::PbesExplorer), of which
/// the equations can have different parameters, have different shapes.
///
/// An instantiation without successors is won by the player that does not own it: it is an empty
/// conjunction or disjunction.
///
/// The explorer is [Sync]. The threads share its rewriter and the table of values, and each has an
/// [SrfContext] of its own.
pub struct SrfExplorer<'a> {
    rewriter: &'a InnerDataRewriter,
    summands: Vec<SrfExplorerSummand<'a>>,
    equations: Vec<Equation>,
    /// The values of the parameters, in normal form.
    values: Arc<ConcurrentTermSet>,
    initial_state: Vec<usize>,
}

/// What the explorer needs to know about an equation.
struct Equation {
    owner: Player,
    priority: Priority,
    /// The indices of its summands.
    summands: Range<usize>,
}

/// The per-thread context of an [SrfExplorer].
pub struct SrfContext {
    rewriter: DataRewriterContext,
    /// For every summand, its substitution with the current values, see [SrfExplorerSummand::sigma].
    substitutions: Vec<VecSubstitution>,
    values: Arc<ConcurrentTermSet>,
    /// The buffer in which a successor is reported.
    next_state: Vec<usize>,
}

/// A summand of one of the equations of an [SrfExplorer]. It only applies to the states of that
/// equation.
pub struct SrfExplorerSummand<'a> {
    index: usize,
    equation: usize,
    target: usize,
    condition: DataExpression,
    /// The variables of the summand, followed by the parameters that are read, with placeholders for
    /// their values.
    sigma: VecSubstitution,
    num_summation_variables: usize,
    /// The equation, followed by the positions of the parameters that are read.
    read_positions: Vec<usize>,
    /// The positions that can change.
    write_positions: Vec<usize>,
    /// The positions of the parameters that can change, with their new values.
    writes: Vec<(usize, DataExpression)>,
    rewriter: &'a InnerDataRewriter,
}

impl<'a> SrfExplorer<'a> {
    /// Creates the explorer for `pbes`. The `rewriter` evaluates the data expressions, also during the
    /// exploration.
    ///
    /// # Preconditions
    ///
    /// - `pbes` was made from a PBES whose sorts are normalised and whose data specification is
    ///   complete, see [Pbes](crate::Pbes).
    /// - `rewriter` was built from the data specification of `pbes`.
    /// - Every condition that is reached has finitely many solutions; otherwise the exploration does
    ///   not terminate.
    ///
    /// # Errors
    ///
    /// Fails when:
    ///
    /// - the equations do not all have the same parameters, which
    ///   [unify_parameters](crate::unify_parameters) establishes;
    /// - `pbes` has global variables;
    /// - a condition contains a propositional variable, which only
    ///   [pbes_to_pre_srf](crate::pbes_to_pre_srf) produces.
    pub fn new(pbes: &SrfPbes, rewriter: &'a InnerDataRewriter) -> Result<Self, MercError> {
        if let Some(variable) = pbes.global_variables().first() {
            return Err(format!("The global variable {variable} must be instantiated before the exploration").into());
        }
        let parameters = pbes.true_equation().variable().parameters().to_vec();
        if let Some(equation) = pbes
            .equations()
            .find(|equation| equation.variable().parameters().to_vec() != parameters)
        {
            return Err(format!(
                "The parameters of {} are not those of the other equations, so these must be unified first",
                equation.variable().name()
            )
            .into());
        }
        let indices: HashMap<String, usize> = pbes
            .equations()
            .enumerate()
            .map(|(index, equation)| (equation.variable().name().value().to_string(), index))
            .collect();
        let index_of = |variable: &PropositionalVariableInstantiation| -> Result<usize, MercError> {
            let name = variable.name();
            let index = indices.get(name.value());
            Ok(*index.ok_or_else(|| format!("The propositional variable {name} has no equation"))?)
        };

        let symbols: Vec<FixpointSymbol> = pbes.equations().map(|equation| equation.symbol()).collect();
        let plans = EnumerationPlans::build(pbes.data_specification());
        let mut cache = HashMap::new();
        let mut prepare = |index: usize, source: usize, summand: &SrfSummand| -> Result<_, MercError> {
            debug_assert!(
                summand
                    .parameters()
                    .iter()
                    .all(|variable| !parameters.contains(variable)),
                "a variable of a summand shadows a parameter"
            );
            let condition = summand
                .condition()
                .copy()
                .to_data_expression(&mut cache)
                .ok_or_else(|| {
                    let condition = summand.condition();
                    format!("The condition {condition} of a summand contains a propositional variable")
                })?;
            let target = index_of(summand.variable())?;

            // An argument `d` for the parameter `d` leaves it unchanged.
            let writes: Vec<(usize, DataExpression)> = (1..)
                .zip(summand.variable().arguments().iter())
                .filter(|(position, argument)| *argument != parameters[position - 1].clone().into())
                .collect();
            let mut write_positions: Vec<usize> = writes.iter().map(|(position, _)| *position).collect();
            if source != target {
                write_positions.insert(0, 0);
            }

            let mut occurs = vec![false; parameters.len()];
            mark_occurrences(&condition, &parameters, &mut occurs);
            for (_, value) in &writes {
                mark_occurrences(value, &parameters, &mut occurs);
            }

            let mut variables = summand.parameters().to_vec();
            plans.order_for_enumeration(&mut variables);
            let num_summation_variables = variables.len();
            let mut read_positions = vec![0];
            for (index, parameter) in parameters.iter().enumerate().filter(|(index, _)| occurs[*index]) {
                read_positions.push(index + 1);
                variables.push(parameter.clone());
            }

            let placeholder = DataExpression::bool_literal(false);
            Ok(SrfExplorerSummand {
                index,
                equation: source,
                target,
                condition,
                sigma: variables
                    .into_iter()
                    .map(|variable| (variable, placeholder.clone()))
                    .collect(),
                num_summation_variables,
                read_positions,
                write_positions,
                writes,
                rewriter,
            })
        };

        let mut summands = Vec::new();
        let mut equations = Vec::with_capacity(symbols.len());
        for (source, (equation, priority)) in pbes.equations().zip(compute_priorities(&symbols)).enumerate() {
            let first = summands.len();
            for summand in equation.summands() {
                summands.push(prepare(summands.len(), source, summand)?);
            }
            equations.push(Equation {
                owner: if equation.is_conjunctive() {
                    Player::Odd
                } else {
                    Player::Even
                },
                priority: Priority::new(priority),
                summands: first..summands.len(),
            });
        }

        let values = Arc::new(ConcurrentTermSet::new());
        let mut initial_state = vec![index_of(pbes.initial_state())?];
        let mut context = rewriter.create_context();
        for argument in pbes.initial_state().arguments().iter() {
            initial_state.push(values.insert(&rewriter.rewrite(&mut context, &argument)));
        }

        Ok(SrfExplorer {
            rewriter,
            summands,
            equations,
            values,
            initial_state,
        })
    }

    /// The owner and the priority of the states of the equation with the given index, which is the first
    /// value of these states.
    pub fn equation_info(&self, equation: usize) -> (Player, Priority) {
        let equation = &self.equations[equation];
        (equation.owner, equation.priority)
    }
}

impl<'a> LPS for SrfExplorer<'a> {
    type Value = usize;
    type Label = ();
    type StateInfo = (Player, Priority);
    // A PBES has no notion of an action.
    const HAS_LABELS: bool = false;
    type Summand = SrfExplorerSummand<'a>;

    fn initial_state(&self) -> Vec<usize> {
        self.initial_state.clone()
    }

    fn summands(&self) -> &[Self::Summand] {
        &self.summands
    }

    fn create_context(&self) -> SrfContext {
        SrfContext {
            rewriter: self.rewriter.create_context(),
            substitutions: self.summands.iter().map(|summand| summand.sigma.clone()).collect(),
            values: self.values.clone(),
            next_state: Vec::new(),
        }
    }

    fn prepare<'b>(&'b self, _context: &mut SrfContext, state: &'b [usize]) -> impl Iterator<Item = usize> + 'b {
        self.equations[state[0]].summands.clone()
    }

    fn state_info(&self, state: &[usize], _context: &SrfContext) -> (Player, Priority) {
        self.equation_info(state[0])
    }
}

impl Summand for SrfExplorerSummand<'_> {
    type Value = usize;
    type Label = ();
    type Context = SrfContext;

    fn read_positions(&self) -> &[usize] {
        &self.read_positions
    }

    fn effect(&self) -> StateEffect<'_> {
        StateEffect::Positions(&self.write_positions)
    }

    fn enumerate<F>(&self, context: &mut SrfContext, state: &[usize], mut report: F) -> Result<(), MercError>
    where
        F: FnMut(&(), &[usize]) -> Result<(), MercError>,
    {
        debug_assert_eq!(state[0], self.equation, "the state belongs to another equation");
        let SrfContext {
            rewriter: rewriter_context,
            substitutions,
            values,
            next_state,
        } = context;
        let sigma = &mut substitutions[self.index];
        let summation_variables = &self.sigma.variables()[..self.num_summation_variables];

        {
            let values = values.read();
            // The first position is the equation, which is not a variable.
            for (value, &position) in sigma.values_mut()[self.num_summation_variables..]
                .iter_mut()
                .zip(&self.read_positions[1..])
            {
                *value = values
                    .get_by_index(state[position])
                    .expect("a state has indices of values")
                    .protect()
                    .into();
            }
        }

        let condition = self.rewriter.rewrite_with(
            rewriter_context,
            &self.condition,
            &Shadowed::new(&*sigma, summation_variables),
        );
        if is_bool_literal(&condition, false) {
            return Ok(());
        }

        next_state.clear();
        next_state.extend_from_slice(state);
        next_state[0] = self.target;

        if summation_variables.is_empty() {
            if !is_bool_literal(&condition, true) {
                return Err(enumeration_error(&EnumerationError::Undecided(condition)));
            }
            self.write(rewriter_context, sigma, values, next_state);
            return report(&(), next_state);
        }

        let outcome = self.rewriter.enumerate_normalized(
            rewriter_context,
            summation_variables,
            condition,
            |context, solution| {
                sigma.values_mut()[..self.num_summation_variables].clone_from_slice(solution.values());
                self.write(context, sigma, values, next_state);
                match report(&(), next_state) {
                    Ok(()) => ControlFlow::Continue(()),
                    Err(error) => ControlFlow::Break(error),
                }
            },
        );
        match outcome.into_result() {
            Ok(None) => Ok(()),
            Ok(Some(error)) => Err(error),
            Err(error) => Err(enumeration_error(&error)),
        }
    }
}

impl SrfExplorerSummand<'_> {
    /// Writes the new values of the parameters under `sigma` to `next_state`.
    fn write(
        &self,
        context: &mut DataRewriterContext,
        sigma: &VecSubstitution,
        values: &ConcurrentTermSet,
        next_state: &mut [usize],
    ) {
        for (position, value) in &self.writes {
            next_state[*position] = values.insert(&self.rewriter.rewrite_with(context, value, sigma));
        }
    }
}

/// The error when not all solutions of the condition of a summand are known.
fn enumeration_error(error: &EnumerationError) -> MercError {
    format!("Failed to enumerate the solutions of a summand: {error}").into()
}
