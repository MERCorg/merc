use std::cell::RefCell;
use std::collections::HashMap;
use std::collections::HashSet;
use std::iter;
use std::ops::ControlFlow;
use std::rc::Rc;

use ahash::AHashSet;
use merc_collections::IndexedSet;
use merc_data::DataExpression;
use merc_data::DataExpressionRef;
use merc_data::DataVariable;
use merc_data::DataVariableRef;
use merc_data::collect_variables;
use merc_enumerate::EnumerationPlans;
use merc_enumerate::Enumerator;
use merc_enumerate::EnumeratorContext;
use merc_enumerate::EnumeratorFrame;
use merc_enumerate::FreshVariableGenerator;
use merc_enumerate::Outcome;
use merc_explore::ExplorationStrategy;
use merc_explore::LPS;
use merc_explore::StateEffect;
use merc_explore::Summand;
use merc_explore::explore;
use merc_sabre::BoundRewriter;
use merc_sabre::InnerRewriter;
use merc_sabre::InnermostContext;
use merc_sabre::InnermostRewriter;
use merc_sabre::RewriteSpecification;
use merc_sabre::utilities::RewriteSubstitution;
use merc_sabre::utilities::VecSubstitution;
use merc_syntax::Quantifier;
use merc_unsafety::NoCloneArc;
use merc_utilities::Boolean;
use merc_utilities::MercError;
use merc_utilities::TermTraverse;
use merc_utilities::Timing;
use merc_utilities::optimized_and;
use merc_utilities::optimized_conjunction;
use merc_utilities::optimized_disjunction;
use merc_utilities::optimized_implies;
use merc_utilities::optimized_not;
use merc_utilities::optimized_or;
use merc_vpg::ParityGame;
use merc_vpg::ParityGameBuilder;
use merc_vpg::Player;
use merc_vpg::Priority;
use merc_vpg::VertexIndex;

use crate::FixpointSymbol;
use crate::Pbes;
use crate::PbesConnective;
use crate::PbesEquation;
use crate::PbesExpression;
use crate::PbesExpressionRef;
use crate::PbesFold;
use crate::PbesKind;
use crate::PrepareOptions;
use crate::PropositionalVariableInstantiation;
use crate::TransformedPbes;
use crate::fold_pbes_expr;
use crate::split_and;
use crate::split_or;

/// What a vertex of a parity game explored from a PBES stands for.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PbesVertexLabel {
    /// A propositional variable instantiation `X(e)`, i.e. one BES equation.
    Instantiation(PropositionalVariableInstantiation),

    /// A nested and/or subformula that needs a vertex of its own, because a
    /// vertex has a single owner.
    Subformula,

    /// The `true` or `false` sink.
    Sink(bool),
}

/// A parity game explored from a PBES, with a [PbesVertexLabel] for every vertex.
pub type PbesGame = ParityGame<Vec<PbesVertexLabel>>;

/// The owner, priority and label of a vertex, reported by [PbesExplorer] as its
/// [LPS::StateInfo].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PbesVertex {
    pub owner: Player,
    pub priority: Priority,
    pub label: PbesVertexLabel,
}

impl PbesVertex {
    /// The vertex of `instantiation`, whose equation has the given priority and whose instantiated
    /// right-hand side is `psi`.
    fn instantiation(
        instantiation: PropositionalVariableInstantiation,
        psi: &PbesExpression,
        priority: Priority,
    ) -> Self {
        PbesVertex {
            owner: owner(psi),
            priority,
            label: PbesVertexLabel::Instantiation(instantiation),
        }
    }

    /// The vertex of the subformula `psi`, where `priority` is the lowest priority of an equation.
    ///
    /// Every cycle through a subformula vertex passes an instantiation, since the operands of a
    /// subformula are strict subterms of it. So this priority is never the only highest one on a
    /// cycle, and does not influence the winner.
    fn subformula(psi: &PbesExpression, priority: Priority) -> Self {
        PbesVertex {
            owner: owner(psi),
            priority,
            label: PbesVertexLabel::Subformula,
        }
    }

    /// The vertex of the constant `value`, whose only edge is a self-loop.
    fn sink(value: bool) -> Self {
        PbesVertex {
            owner: if value { Player::Even } else { Player::Odd },
            priority: Priority::new(usize::from(!value)),
            label: PbesVertexLabel::Sink(value),
        }
    }
}

/// The player that chooses between the operands of `psi`: odd for a conjunction, and even for a
/// disjunction. There is no choice for other expressions.
fn owner(psi: &PbesExpression) -> Player {
    if matches!(psi.kind(), PbesKind::And(..)) {
        Player::Odd
    } else {
        Player::Even
    }
}

/// Transforms the instantiated right-hand side of an instantiation before it is
/// turned into vertices, see [PbesExplorer::new].
pub type RhsTransform<'a> = &'a dyn Fn(&PropositionalVariableInstantiation, PbesExpression) -> PbesExpression;

/// The values of the variables that are in scope while a right-hand side is instantiated. A later
/// binding shadows the earlier ones of the same variable.
///
/// A variable that is bound to itself is free. Every other value is closed and in normal form.
#[derive(Default)]
struct Environment {
    bindings: Vec<(DataVariable, DataExpression)>,
}

impl Environment {
    /// Adds a binding for every variable.
    fn bind<'a, V, E>(&mut self, variables: V, values: E)
    where
        V: IntoIterator<Item = &'a DataVariable>,
        E: IntoIterator<Item = DataExpression>,
    {
        self.bindings.extend(variables.into_iter().cloned().zip(values));
    }

    /// Adds bindings that make the variables free.
    fn bind_free(&mut self, variables: &[DataVariable]) {
        self.bind(variables, variables.iter().cloned().map(DataExpression::from));
    }
}

impl RewriteSubstitution for Environment {
    fn is_empty(&self) -> bool {
        self.bindings.is_empty()
    }

    fn get<'a>(&'a self, variable: &DataVariableRef<'_>) -> Option<DataExpressionRef<'a>> {
        self.bindings
            .iter()
            .rev()
            .find(|(bound, _)| bound.copy() == *variable)
            .map(|(_, value)| value.copy())
    }

    fn for_each_binding(&self, f: &mut dyn FnMut(&DataVariableRef<'_>, &DataExpressionRef<'_>)) {
        for (variable, value) in &self.bindings {
            f(&variable.copy(), &value.copy());
        }
    }
}

/// A right-hand side in the form in which it is instantiated. Nested conjunctions and disjunctions
/// are a single [Rhs::Chain], and the data guard of every quantifier is separated from the rest.
enum Rhs {
    Data(DataExpression),
    /// The name of the propositional variable and the arguments.
    Instantiation(String, Vec<DataExpression>),
    Not(Rc<Rhs>),
    Imp(Rc<Rhs>, Rc<Rhs>),
    Chain(PbesConnective, Vec<Rc<Rhs>>),
    /// `exists variables . guard && rest`, or `forall variables . !guard || rest`.
    Quantifier {
        quantifier: Quantifier,
        variables: Vec<DataVariable>,
        guard: DataExpression,
        rest: Rc<Rhs>,
    },
}

impl Rhs {
    /// Compiles `formula`. The result has the sharing of `formula`, through `cache`, which can be
    /// used for several formulas.
    fn new(formula: &PbesExpression, cache: &mut HashMap<PbesExpression, Rc<Rhs>>) -> Rc<Rhs> {
        fold_pbes_expr(&formula.copy(), cache, |_, node| {
            Rc::new(match node {
                PbesFold::True => Rhs::Data(DataExpression::bool_literal(true)),
                PbesFold::False => Rhs::Data(DataExpression::bool_literal(false)),
                PbesFold::Data(data) => Rhs::Data(data.protect()),
                PbesFold::Instantiation(instantiation) => Rhs::Instantiation(
                    instantiation.name().value().to_string(),
                    instantiation.arguments().iter().collect(),
                ),
                PbesFold::Not(body) => Rhs::Not(body),
                PbesFold::Imp(lhs, rhs) => Rhs::Imp(lhs, rhs),
                PbesFold::And(lhs, rhs) => Rhs::chain(PbesConnective::And, &lhs, &rhs),
                PbesFold::Or(lhs, rhs) => Rhs::chain(PbesConnective::Or, &lhs, &rhs),
                PbesFold::Exists(variables, body) => Rhs::quantifier(Quantifier::Exists, variables.to_vec(), &body),
                PbesFold::Forall(variables, body) => Rhs::quantifier(Quantifier::Forall, variables.to_vec(), &body),
            })
        })
    }

    /// The operands of the chain of `connective` at the root, which is `self` for other shapes.
    fn operands(self: &Rc<Rhs>, connective: PbesConnective) -> Vec<Rc<Rhs>> {
        match &**self {
            Rhs::Chain(own, operands) if *own == connective => operands.clone(),
            _ => vec![self.clone()],
        }
    }

    /// Combines the chains of `lhs` and `rhs`, keeping the first occurrence of a shared operand.
    fn chain(connective: PbesConnective, lhs: &Rc<Rhs>, rhs: &Rc<Rhs>) -> Rhs {
        let mut seen = HashSet::new();
        let mut operands = lhs.operands(connective);
        operands.extend(rhs.operands(connective));
        operands.retain(|operand| seen.insert(Rc::as_ptr(operand)));
        Rhs::Chain(connective, operands)
    }

    /// Separates the data operands of `body` from the others.
    fn quantifier(quantifier: Quantifier, variables: Vec<DataVariable>, body: &Rc<Rhs>) -> Rhs {
        let connective = match quantifier {
            Quantifier::Exists => PbesConnective::And,
            Quantifier::Forall => PbesConnective::Or,
        };
        let mut data = Vec::new();
        let mut rest = Vec::new();
        for operand in body.operands(connective) {
            match &*operand {
                Rhs::Data(expression) => data.push(expression.clone()),
                _ => rest.push(operand),
            }
        }
        Rhs::Quantifier {
            quantifier,
            variables,
            guard: match quantifier {
                Quantifier::Exists => optimized_conjunction(data),
                Quantifier::Forall => optimized_not(optimized_disjunction(data)),
            },
            rest: Rc::new(Rhs::Chain(connective, rest)),
        }
    }
}

/// Instantiates a PBES into a parity game, as an [LPS] whose states are its vertices and whose
/// transitions are its edges. [LPS::state_info] gives the [PbesVertex] of a state.
///
/// The first value of a state is the index of the [PbesSummand] that expands it, which is the index
/// of the equation for an instantiation. The other values depend on the kind of vertex:
///
/// | Vertex | State |
/// |---|---|
/// | `X(v₁, …, vₙ)` | `[equation of X, index of v₁, …, index of vₙ]` |
/// | `true` or `false` | `[summand]` |
/// | nested `&&` or `\|\|` | `[summand, index of the subformula]` |
///
/// The right-hand side of an instantiation is instantiated with the innermost rewriter, and its
/// quantifiers are eliminated by enumerating the solutions of their data guard: the data conjuncts
/// of the body of an `exists`, or the negated data disjuncts of the body of a `forall`. The
/// variables are enumerated in the order in which the quantifier lists them.
///
/// The explorer first prepares its input, see [TransformedPbes::new], and
/// [PbesExplorer::transformed] gives the result.
///
/// # Preconditions
///
/// - The preconditions of [TransformedPbes::new].
/// - Every guard that is reached has finitely many solutions; otherwise the exploration does not
///   terminate. For example, the guard `n < m && m < 3` restricts both variables, but not when
///   they are bound by nested quantifiers, until [quantifiers_inside](crate::quantifiers_inside)
///   merges these.
///
/// The other requirements are checked by [PbesExplorer::new].
///
/// The indices are shared through `&self`, so the explorer is not `Sync` and only supports
/// sequential exploration.
pub struct PbesExplorer<'a> {
    transformed: TransformedPbes,
    /// The equations in order, followed by [SummandKind::Sink] for `true` and for `false`, and
    /// [SummandKind::Subformula].
    summands: Vec<PbesSummand>,
    initial_state: Vec<usize>,
    rewrite_specification: RewriteSpecification,
    transform: Option<RhsTransform<'a>>,
    states: Rc<States>,
    /// The lowest priority of an equation.
    lowest_priority: Priority,
}

/// Translates closed expressions to the states of [PbesExplorer].
struct States {
    /// The index and the number of parameters of the equation of every propositional variable.
    equations: HashMap<String, (usize, usize)>,
    values: RefCell<IndexedSet<DataExpression>>,
    subformulas: RefCell<IndexedSet<PbesExpression>>,
}

impl States {
    /// Writes the state of the vertex for the closed expression `expr`, which is the instantiated
    /// right-hand side of an equation or an operand of it, to `state`.
    fn write(&self, expr: &PbesExpressionRef<'_>, state: &mut Vec<usize>) -> Result<(), MercError> {
        state.clear();
        match expr.kind() {
            PbesKind::True => state.push(self.equations.len()),
            PbesKind::False => state.push(self.equations.len() + 1),
            PbesKind::And(..) | PbesKind::Or(..) => {
                let (index, _) = self.subformulas.borrow_mut().insert(expr.protect());
                state.extend([self.equations.len() + 2, *index]);
            }
            PbesKind::Instantiation(instantiation) => {
                let name = instantiation.name();
                let &(equation, parameters) = self
                    .equations
                    .get(name.value())
                    .ok_or_else(|| format!("The propositional variable {name} has no equation"))?;
                let mut values = self.values.borrow_mut();
                state.push(equation);
                state.extend(instantiation.arguments().iter().map(|value| *values.insert(value).0));
                if state.len() != parameters + 1 {
                    return Err(
                        format!("The instantiation {expr} does not match the parameters of its equation").into(),
                    );
                }
            }
            PbesKind::Data(_) | PbesKind::Not(_) | PbesKind::Imp(..) | PbesKind::Forall(..) | PbesKind::Exists(..) => {
                return Err(format!("The expression {expr} is not an instantiated right-hand side").into());
            }
        }
        Ok(())
    }
}

/// The per-thread context of a [PbesExplorer].
pub struct PbesContext {
    /// Rewrites the data expressions, and decides the quantifiers inside them.
    rewriter: InnermostRewriter<Enumerator>,
    /// The context of `rewriter`.
    rewriter_context: InnermostContext<Enumerator>,
    /// Enumerates the solutions of the guards of PBES quantifiers, separately from the
    /// enumerator of the data quantifiers inside the rewriter.
    enumerator: Enumerator,
    /// The context of `enumerator`.
    enumerator_context: EnumeratorContext,
    /// The buffers of `enumerator`.
    frame: EnumeratorFrame,
    /// The variables in scope of the right-hand side that is instantiated.
    environment: Environment,
    /// What [LPS::prepare] computed for the current state: its vertex, and the expression whose
    /// operands are its successors.
    prepared: Option<Result<(PbesVertex, PbesExpression), MercError>>,
    /// The translation of expressions to states, shared with the explorer.
    states: Rc<States>,
    /// The buffer in which a successor is reported.
    successor: Vec<usize>,
}

/// A summand of a [PbesExplorer]: there is one for every equation and every other kind of vertex, and
/// exactly one applies to every state.
///
/// A summand reads the whole state, so the explorer must not be wrapped in a
/// [merc_explore::CacheLPS].
pub struct PbesSummand {
    kind: SummandKind,
}

/// The vertices that a [PbesSummand] expands.
enum SummandKind {
    /// The instantiations of an equation.
    Equation(Equation),
    /// The vertex of a constant.
    Sink(bool),
    /// The nested conjunctions and disjunctions.
    Subformula,
}

/// An equation of the explored PBES.
struct Equation {
    name: String,
    parameters: Vec<DataVariable>,
    /// The values of the variables of [TransformedPbes::sigma] that occur in the right-hand side.
    constants: VecSubstitution,
    rhs: Rc<Rhs>,
    priority: Priority,
}

impl<'a> PbesExplorer<'a> {
    /// Creates the explorer for `pbes`, which is prepared as `options` says, see
    /// [TransformedPbes::new]. When `transform` is given, the instantiated right-hand side of every
    /// instantiation is passed through it before it is turned into vertices; at that point it is
    /// closed and has no quantifiers.
    ///
    /// # Errors
    ///
    /// Fails when:
    ///
    /// - [TransformedPbes::new] fails, for example because `pbes` has global variables;
    /// - an instantiation occurs under a `!` or on the left of a `=>`, even if the solution is
    ///   well defined since it occurs under an even number of them.
    pub fn new(pbes: &Pbes, options: &PrepareOptions, transform: Option<RhsTransform<'a>>) -> Result<Self, MercError> {
        check_normalised(pbes)?;
        let transformed = TransformedPbes::new(pbes, options)?;
        let pbes = transformed.pbes();

        let mut cache = HashMap::new();
        let priorities = compute_priorities(&pbes.equations);
        let lowest_priority = Priority::new(priorities.iter().copied().min().unwrap_or(0));
        let states = States {
            equations: pbes
                .equations
                .iter()
                .enumerate()
                .map(|(index, equation)| {
                    let name = equation.variable.name().value().to_string();
                    (name, (index, equation.variable.parameters().iter().count()))
                })
                .collect(),
            values: RefCell::new(IndexedSet::new()),
            subformulas: RefCell::new(IndexedSet::new()),
        };
        let summands = pbes
            .equations
            .iter()
            .zip(priorities)
            .map(|(equation, priority)| {
                SummandKind::Equation(Equation {
                    name: equation.variable.name().value().to_string(),
                    parameters: equation.variable.parameters().iter().collect(),
                    constants: occurring_constants(&equation.formula, transformed.sigma()),
                    rhs: Rhs::new(&equation.formula, &mut cache),
                    priority: Priority::new(priority),
                })
            })
            .chain([
                SummandKind::Sink(true),
                SummandKind::Sink(false),
                SummandKind::Subformula,
            ])
            .map(|kind| PbesSummand { kind })
            .collect();

        let rewrite_specification = RewriteSpecification::from_data_specification(transformed.data_specification());
        let rewriter = InnermostRewriter::new(&rewrite_specification);
        let mut context = rewriter.create_context();
        let arguments: Vec<DataExpression> = pbes
            .initial_state
            .arguments()
            .iter()
            .map(|argument| rewriter.rewrite(&mut context, &argument))
            .collect();
        let initial = PropositionalVariableInstantiation::new(pbes.initial_state.name().value(), &arguments);
        let mut initial_state = Vec::new();
        states.write(&PbesExpression::from(initial).copy(), &mut initial_state)?;

        Ok(PbesExplorer {
            transformed,
            summands,
            initial_state,
            rewrite_specification,
            transform,
            states: Rc::new(states),
            lowest_priority,
        })
    }

    /// The PBES that is explored, with the values of its constants.
    pub fn transformed(&self) -> &TransformedPbes {
        &self.transformed
    }

    /// Computes the vertex of `state`, and the expression whose operands are its successors.
    fn expand(&self, context: &mut PbesContext, state: &[usize]) -> Result<(PbesVertex, PbesExpression), MercError> {
        match &self.summands[state[0]].kind {
            SummandKind::Equation(equation) => {
                let arguments: Vec<DataExpression> = {
                    let values = self.states.values.borrow();
                    state[1..]
                        .iter()
                        .map(|&index| {
                            values
                                .get_by_index(index)
                                .expect("a state has indices of values")
                                .clone()
                        })
                        .collect()
                };
                let instantiation = PropositionalVariableInstantiation::new(&equation.name, &arguments);

                context.environment.bindings.clear();
                let constants = &equation.constants;
                context
                    .environment
                    .bind(constants.variables(), constants.values().iter().cloned());
                context.environment.bind(&equation.parameters, arguments);
                let mut psi = instantiate(&equation.rhs, context)?;
                if let Some(transform) = self.transform {
                    psi = transform(&instantiation, psi);
                }
                Ok((PbesVertex::instantiation(instantiation, &psi, equation.priority), psi))
            }
            SummandKind::Sink(value) => Ok((PbesVertex::sink(*value), constant(*value))),
            SummandKind::Subformula => {
                let subformulas = self.states.subformulas.borrow();
                let psi = subformulas
                    .get_by_index(state[1])
                    .expect("a state has the index of a subformula")
                    .clone();
                Ok((PbesVertex::subformula(&psi, self.lowest_priority), psi))
            }
        }
    }
}

/// The bindings of `sigma` whose variable occurs in `formula`.
fn occurring_constants(formula: &PbesExpression, sigma: &VecSubstitution) -> VecSubstitution {
    if sigma.is_empty() {
        return VecSubstitution::default();
    }

    let mut occurring = AHashSet::new();
    let _: Option<()> = formula.copy().visit_distinct(&mut HashSet::new(), |_, kind| {
        match kind {
            PbesKind::Data(data) => collect_variables(&data, &mut occurring),
            PbesKind::Instantiation(instantiation) => {
                for argument in instantiation.arguments().iter() {
                    collect_variables(&argument, &mut occurring);
                }
            }
            _ => {}
        }
        ControlFlow::Continue(())
    });
    sigma
        .iter()
        .filter(|(variable, _)| occurring.contains(*variable))
        .map(|(variable, value)| (variable.clone(), value.clone()))
        .collect()
}

/// The constant `value`.
fn constant(value: bool) -> PbesExpression {
    if value {
        PbesExpression::true_constant()
    } else {
        PbesExpression::false_constant()
    }
}

/// Replaces the variables of `rhs` by their values in the environment, rewrites its data
/// expressions to normal form, and eliminates its quantifiers.
///
/// The environment is the same afterwards, unless an error is returned.
fn instantiate(rhs: &Rhs, context: &mut PbesContext) -> Result<PbesExpression, MercError> {
    match rhs {
        Rhs::Data(data) => {
            let result = context
                .rewriter
                .rewrite_with(&mut context.rewriter_context, data, &context.environment);
            if result.is_true() || result.is_false() {
                Ok(result.into())
            } else {
                Err(format!("The data expression {data} rewrites to {result}, which is not true or false").into())
            }
        }
        Rhs::Instantiation(name, arguments) => {
            let arguments: Vec<DataExpression> = arguments
                .iter()
                .map(|argument| {
                    context
                        .rewriter
                        .rewrite_with(&mut context.rewriter_context, argument, &context.environment)
                })
                .collect();
            Ok(PropositionalVariableInstantiation::new(name, &arguments).into())
        }
        Rhs::Not(body) => Ok(optimized_not(instantiate(body, context)?)),
        Rhs::Imp(lhs, rhs) => Ok(optimized_implies(
            instantiate(lhs, context)?,
            instantiate(rhs, context)?,
        )),
        Rhs::Chain(connective, operands) => {
            let mut result = constant(*connective == PbesConnective::And);
            for operand in operands {
                let operand = instantiate(operand, context)?;
                if combine(*connective, &mut result, operand).is_break() {
                    break;
                }
            }
            Ok(result)
        }
        Rhs::Quantifier {
            quantifier,
            variables,
            guard,
            rest,
        } => {
            // `exists` is the disjunction over the solutions of the guard, `forall` the conjunction.
            let connective = match quantifier {
                Quantifier::Exists => PbesConnective::Or,
                Quantifier::Forall => PbesConnective::And,
            };
            let mut result = constant(connective == PbesConnective::And);
            let scope = context.environment.bindings.len();
            for values in solutions(variables, guard, context)? {
                context.environment.bind(variables, values);
                let instance = instantiate(rest, context)?;
                context.environment.bindings.truncate(scope);
                if combine(connective, &mut result, instance).is_break() {
                    break;
                }
            }
            Ok(result)
        }
    }
}

/// Adds `operand` to the conjunction or disjunction `result`. Breaks when that decides it, so that
/// the other operands do not matter.
fn combine(connective: PbesConnective, result: &mut PbesExpression, operand: PbesExpression) -> ControlFlow<()> {
    let previous = std::mem::replace(result, PbesExpression::true_constant());
    let is_decided;
    (*result, is_decided) = match connective {
        PbesConnective::And => {
            let combined = optimized_and(previous, operand);
            let is_decided = combined.is_false();
            (combined, is_decided)
        }
        PbesConnective::Or => {
            let combined = optimized_or(previous, operand);
            let is_decided = combined.is_true();
            (combined, is_decided)
        }
    };
    if is_decided {
        ControlFlow::Break(())
    } else {
        ControlFlow::Continue(())
    }
}

/// The values of `variables` for which `guard` is true in the environment.
fn solutions(
    variables: &[DataVariable],
    guard: &DataExpression,
    context: &mut PbesContext,
) -> Result<Vec<Vec<DataExpression>>, MercError> {
    let scope = context.environment.bindings.len();
    context.environment.bind_free(variables);
    let guard = context
        .rewriter
        .rewrite_with(&mut context.rewriter_context, guard, &context.environment);
    context.environment.bindings.truncate(scope);

    let mut solutions = Vec::new();
    let outcome = context.enumerator.enumerate_normalized(
        &context.enumerator_context,
        &mut context.frame,
        &mut BoundRewriter::new(&context.rewriter, &mut context.rewriter_context),
        variables,
        guard,
        |_, solution| {
            solutions.push(solution.values().to_vec());
            ControlFlow::<()>::Continue(())
        },
    );
    match outcome {
        Outcome::Exhausted => Ok(solutions),
        Outcome::Stopped(()) => unreachable!("the consumer never stops the enumeration"),
        Outcome::LimitReached => unreachable!("enumerate is never bounded by limits"),
        Outcome::Undecided(expr) => {
            Err(format!("The guard of a quantifier rewrites to {expr}, which is not true or false").into())
        }
        Outcome::NotEnumerable(variable, reason) => {
            Err(format!("Cannot enumerate the values of {variable}: {reason:?}").into())
        }
    }
}

impl LPS for PbesExplorer<'_> {
    type Value = usize;
    type Label = ();
    type StateInfo = PbesVertex;
    // A PBES has no notion of an action.
    const HAS_LABELS: bool = false;
    type Summand = PbesSummand;

    fn initial_state(&self) -> Vec<usize> {
        self.initial_state.clone()
    }

    fn summands(&self) -> &[PbesSummand] {
        &self.summands
    }

    fn create_context(&self) -> PbesContext {
        let used = || {
            self.summands.iter().flat_map(|summand| match &summand.kind {
                SummandKind::Equation(equation) => equation.parameters.as_slice(),
                SummandKind::Sink(_) | SummandKind::Subformula => &[],
            })
        };
        let names = || used().map(|parameter| parameter.name().to_string());
        let mut plans = NoCloneArc::new(EnumerationPlans::build(self.transformed.data_specification()));
        let quantifiers = Enumerator::new(plans.share(), FreshVariableGenerator::new("@d", names()));
        let enumerator = Enumerator::new(plans, FreshVariableGenerator::new("@p", names()));
        let rewriter = InnermostRewriter::with_enumerator(&self.rewrite_specification, quantifiers);
        PbesContext {
            rewriter_context: rewriter.create_context(),
            rewriter,
            enumerator_context: enumerator.create_context(),
            enumerator,
            frame: EnumeratorFrame::default(),
            environment: Environment::default(),
            prepared: None,
            states: self.states.clone(),
            successor: Vec::new(),
        }
    }

    fn prepare<'a>(&'a self, context: &mut PbesContext, state: &'a [usize]) -> impl Iterator<Item = usize> + 'a {
        // An error is returned by the summand, since `prepare` cannot fail.
        context.prepared = Some(self.expand(context, state));
        iter::once(state[0])
    }

    fn state_info(&self, _state: &[usize], context: &PbesContext) -> PbesVertex {
        match context.prepared.as_ref().expect("prepare is called before state_info") {
            Ok((vertex, _)) => vertex.clone(),
            // The exploration fails when it enumerates the summand, so this vertex is not used.
            Err(_) => PbesVertex::sink(false),
        }
    }
}

impl Summand for PbesSummand {
    type Value = usize;
    type Label = ();
    type Context = PbesContext;

    /// Reports the operands of the expression that [LPS::prepare] computed. Chains of the same
    /// operator are flattened, so only a change of operator introduces a subformula vertex.
    fn enumerate<F>(&self, context: &mut PbesContext, _state: &[usize], mut report: F) -> Result<(), MercError>
    where
        F: FnMut(&(), &[usize]) -> Result<(), MercError>,
    {
        let (_, psi) = context.prepared.take().expect("prepare is called before enumerate")?;
        let operands = match psi.kind() {
            PbesKind::And(..) => split_and(&psi.copy()),
            PbesKind::Or(..) => split_or(&psi.copy()),
            _ => vec![psi.copy()],
        };
        for operand in operands {
            context.states.write(&operand, &mut context.successor)?;
            report(&(), &context.successor)?;
        }
        Ok(())
    }

    fn read_positions(&self) -> &[usize] {
        &[]
    }

    fn effect(&self) -> StateEffect<'_> {
        StateEffect::Opaque
    }
}

/// Checks that no instantiation of `pbes` occurs under a `!` or on the left of a `=>`.
fn check_normalised(pbes: &Pbes) -> Result<(), MercError> {
    let mut visited = HashSet::new();
    let mut visited_negated = HashSet::new();
    for equation in &pbes.equations {
        let negated = equation.formula.copy().visit_distinct(&mut visited, |_, kind| {
            let operand = match kind {
                PbesKind::Not(body) => body,
                PbesKind::Imp(lhs, _) => lhs,
                _ => return ControlFlow::Continue(()),
            };
            let found = operand
                .clone()
                .visit_distinct(&mut visited_negated, |_, kind| match kind {
                    PbesKind::Instantiation(instantiation) => ControlFlow::Break(instantiation.to_string()),
                    _ => ControlFlow::Continue(()),
                });
            found.map_or(ControlFlow::Continue(()), ControlFlow::Break)
        });
        if let Some(instantiation) = negated {
            return Err(format!(
                "The equation of {} is not normalised: {instantiation} occurs under a negation or on the left of an implication",
                equation.variable.name()
            )
            .into());
        }
    }
    Ok(())
}

/// Assigns every equation a priority from its alternation depth, so that the
/// first equation has the highest priority, a `nu` equation an even and a `mu`
/// equation an odd one, as in `merc-pbes`.
fn compute_priorities(equations: &[PbesEquation]) -> Vec<usize> {
    let mut depths = Vec::with_capacity(equations.len());
    let mut depth: usize = 0;
    for (index, equation) in equations.iter().enumerate() {
        if index > 0 && equation.symbol != equations[index - 1].symbol {
            depth += 1;
        }
        depths.push(depth);
    }

    // The outermost equation gets the highest priority, shifted by one if its parity does not
    // match its fixpoint symbol.
    let shift = usize::from(
        equations
            .first()
            .is_some_and(|equation| (equation.symbol == FixpointSymbol::Mu) == depth.is_multiple_of(2)),
    );
    depths.iter().map(|&depth_of| depth - depth_of + shift).collect()
}

/// Instantiates `pbes` into a parity game, see [PbesExplorer]. The initial vertex is the initial
/// instantiation, and `options` and `transform` are passed to [PbesExplorer::new].
pub fn explore_pbes(
    pbes: &Pbes,
    options: &PrepareOptions,
    transform: Option<RhsTransform<'_>>,
    strategy: ExplorationStrategy,
    timing: &Timing,
) -> Result<PbesGame, MercError> {
    struct Builder {
        game: ParityGameBuilder,
        labels: Vec<Option<PbesVertexLabel>>,
    }

    let explorer = PbesExplorer::new(pbes, options, transform)?;
    let mut builder = Builder {
        game: ParityGameBuilder::new(VertexIndex::new(0)),
        labels: Vec::new(),
    };
    let initial = explore(
        &explorer,
        strategy,
        timing,
        &mut builder,
        |builder, state, vertex| {
            // States are reported in exploration order, which for depth-first exploration is not
            // the order in which indices were assigned.
            let index = state.value();
            if builder.labels.len() <= index {
                builder.labels.resize(index + 1, None);
            }
            builder.labels[index] = Some(vertex.label.clone());
            builder
                .game
                .add_vertex(VertexIndex::new(index), vertex.owner, vertex.priority);
            Ok(())
        },
        |builder, from, _label, to| {
            builder
                .game
                .add_edge(VertexIndex::new(from.value()), VertexIndex::new(to.value()));
            Ok(())
        },
    )?;
    debug_assert_eq!(initial.value(), 0, "the initial state is the first one discovered");

    let labels = builder
        .labels
        .into_iter()
        .map(|label| label.expect("every discovered state is explored"))
        .collect();
    Ok(builder.game.finish(true, true).with_vertex_labels(labels))
}

#[cfg(test)]
mod tests {
    use crate::FixpointSymbol;
    use crate::PbesEquation;
    use crate::PbesExpression;
    use crate::PropositionalVariable;

    use super::compute_priorities;

    #[test]
    fn test_compute_priorities() {
        let priorities = |symbols: &[FixpointSymbol]| {
            let equations: Vec<PbesEquation> = symbols
                .iter()
                .map(|&symbol| {
                    PbesEquation::new(
                        symbol,
                        PropositionalVariable::new("X", &[]),
                        PbesExpression::true_constant(),
                    )
                })
                .collect();
            compute_priorities(&equations)
        };

        let (mu, nu) = (FixpointSymbol::Mu, FixpointSymbol::Nu);
        assert_eq!(priorities(&[nu, mu, mu, nu]), [2, 1, 1, 0]);
        assert_eq!(priorities(&[mu, nu]), [1, 0]);
        assert_eq!(priorities(&[mu]), [1]);
        assert!(priorities(&[]).is_empty());
    }
}
