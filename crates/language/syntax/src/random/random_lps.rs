use rand::Rng;
use rand::RngExt;
use rand::seq::IndexedRandom;

use merc_utilities::Span;

use super::random_data_expression::declare;
use super::random_data_specification::random_finite_data_specification;
use super::random_process_specification::binary;
use super::random_scope::BOUND;
use super::random_scope::random_bounded_sort;
use super::random_scope::random_bounded_value;
use super::random_scope::random_finite_sort;
use crate::ActDecl;
use crate::Assignment;
use crate::DataExpr;
use crate::DataExprBinaryOp;
use crate::IdDecl;
use crate::ProcDecl;
use crate::ProcExprBinaryOp;
use crate::ProcessExpr;
use crate::ProcessExprKind;
use crate::Sort;
use crate::SortExpression;
use crate::SortExpressionKind;
use crate::UntypedDataSpecification;
use crate::UntypedProcessSpecification;
use crate::random_value_expression;

/// The name of the process.
const PROCESS: &str = "P";

/// A random linear process specification with finitely many states. The names in `variables` are both
/// names of parameters and of summation variables, so that a summation variable can shadow a
/// parameter, also one of another sort.
///
/// # Postconditions
///
/// - It type checks, and is linear: a single process whose body is a choice between one to `summands`
///   summands `sum e. c -> α . P(…)` or `sum e. c -> delta`, where the sum and the condition can be
///   absent.
/// - The parameters have sort `Bool`, `Nat`, or a finite structured sort, and those of sort `Nat` are
///   less than three. A summation variable of sort `Nat` has that bound in the condition.
/// - `α` is `tau`, or a multi-action of at most two actions, which can have data arguments.
/// - The summands assign some of the parameters. The values are often constants or the parameter
///   itself, so that parameters are constant or only feed themselves. The first parameter often acts
///   as a program counter: the condition compares it to a constant. A parameter that a summation variable
///   shadows is always assigned, since mCRL2 assigns it that variable otherwise.
/// - The initial process has closed arguments, and there are no global variables.
///
/// # Panics
///
/// If `summands` is zero, or `variables` has a name of the generated declarations: the process `P`,
/// the actions `step`, `send`, `count` and `pick`, or the names of [random_data_specification].
///
/// [random_data_specification]: crate::random_data_specification
pub fn random_lps<R: Rng>(rng: &mut R, variables: &[&str], summands: usize) -> UntypedProcessSpecification {
    assert!(summands > 0, "there is at least one summand");

    let data_specification = random_finite_data_specification(rng);
    let nat = || SortExpression::from(SortExpressionKind::Simple(Sort::Nat));
    let bool = || SortExpression::from(SortExpressionKind::Simple(Sort::Bool));
    let structured = random_finite_sort(rng, &data_specification);
    let actions: Vec<ActDecl> = [
        ("step", vec![]),
        ("send", vec![bool()]),
        ("count", vec![nat()]),
        ("pick", vec![structured, bool()]),
    ]
    .into_iter()
    .map(|(name, args)| ActDecl {
        identifier: name.to_string().into(),
        args,
        span: Span::default(),
    })
    .collect();

    let generator = Generator {
        data: &data_specification,
        actions: &actions,
        names: variables,
        parameters: random_variables(rng, &data_specification, variables, 0.7),
    };
    assert!(
        !variables.iter().any(|name| {
            *name == PROCESS
                || actions.iter().any(|action| action.identifier.node == *name)
                || data_specification
                    .map_declarations
                    .iter()
                    .any(|mapping| mapping.identifier.node == *name)
        }),
        "the names of the variables are not used otherwise"
    );

    let body = (0..rng.random_range(1..=summands))
        .map(|_| generator.summand(rng))
        .reduce(|lhs, rhs| binary(ProcExprBinaryOp::Choice, lhs, rhs))
        .expect("there is at least one summand");
    let initial = generator
        .parameters
        .iter()
        .map(|parameter| random_bounded_value(rng, &data_specification, &parameter.sort, &[], 0))
        .collect();

    let parameters = generator.parameters;
    UntypedProcessSpecification {
        data_specification,
        global_variables: Vec::new(),
        action_declarations: actions,
        process_declarations: vec![ProcDecl {
            identifier: PROCESS.to_string().into(),
            params: parameters,
            body,
            span: Span::default(),
        }],
        init: Some(ProcessExprKind::Action(PROCESS.to_string().into(), initial).into()),
    }
}

/// Declares every name of `names` with the given probability, with a random sort.
fn random_variables<R: Rng>(
    rng: &mut R,
    data: &UntypedDataSpecification,
    names: &[&str],
    probability: f64,
) -> Vec<IdDecl> {
    let mut variables = Vec::new();
    for name in names {
        if rng.random_bool(probability) {
            variables.push(declare(*name, random_bounded_sort(rng, data)));
        }
    }
    variables
}

fn is_nat(variable: &IdDecl) -> bool {
    variable.sort.node == SortExpressionKind::Simple(Sort::Nat)
}

struct Generator<'a> {
    data: &'a UntypedDataSpecification,
    actions: &'a [ActDecl],
    /// The names of the summation variables.
    names: &'a [&'a str],
    parameters: Vec<IdDecl>,
}

impl Generator<'_> {
    fn summand<R: Rng>(&self, rng: &mut R) -> ProcessExpr {
        let summation = random_variables(rng, self.data, self.names, 0.25);
        let scope: Vec<IdDecl> = self
            .parameters
            .iter()
            .filter(|parameter| {
                !summation
                    .iter()
                    .any(|variable| variable.identifier == parameter.identifier)
            })
            .chain(&summation)
            .cloned()
            .collect();

        let mut conjuncts: Vec<DataExpr> = summation
            .iter()
            .filter(|variable| is_nat(variable))
            .map(|variable| {
                DataExpr::binary(
                    DataExprBinaryOp::LessThan,
                    DataExpr::id(variable.identifier.as_str()),
                    DataExpr::number(BOUND),
                )
            })
            .collect();
        if let Some(counter) = self.parameters.first()
            && scope.contains(counter)
            && rng.random_bool(0.5)
        {
            conjuncts.push(DataExpr::binary(
                DataExprBinaryOp::Equal,
                DataExpr::id(counter.identifier.as_str()),
                random_bounded_value(rng, self.data, &counter.sort, &[], 0),
            ));
        }
        if rng.random_bool(0.6) {
            let sort = SortExpressionKind::Simple(Sort::Bool).into();
            conjuncts.push(random_value_expression(rng, self.data, &sort, &scope, 2));
        }

        let mut summand = if rng.random_bool(0.15) {
            ProcessExprKind::Delta.into()
        } else {
            let action = self.multi_action(rng, &scope);
            binary(
                ProcExprBinaryOp::Sequence,
                action,
                self.instance(rng, &scope, &summation),
            )
        };
        let condition = conjuncts
            .into_iter()
            .reduce(|lhs, rhs| DataExpr::binary(DataExprBinaryOp::Conj, lhs, rhs));
        if let Some(condition) = condition {
            summand = ProcessExprKind::Condition {
                condition,
                then: Box::new(summand),
                else_: None,
            }
            .into();
        }
        if !summation.is_empty() {
            summand = ProcessExprKind::Sum {
                variables: summation,
                operand: Box::new(summand),
            }
            .into();
        }
        summand
    }

    /// The process with new values for some of the parameters.
    fn instance<R: Rng>(&self, rng: &mut R, scope: &[IdDecl], summation: &[IdDecl]) -> ProcessExpr {
        let mut assignments = Vec::new();
        for (index, parameter) in self.parameters.iter().enumerate() {
            let is_shadowed = summation
                .iter()
                .any(|variable| variable.identifier == parameter.identifier);
            let value = match rng.random_range(0..5) {
                0 if !is_shadowed => continue,
                // The program counter mostly gets constants.
                1..=3 if index == 0 => random_bounded_value(rng, self.data, &parameter.sort, &[], 0),
                1 => random_bounded_value(rng, self.data, &parameter.sort, &[], 0),
                2 if scope.contains(parameter) => DataExpr::id(parameter.identifier.as_str()),
                _ => random_bounded_value(rng, self.data, &parameter.sort, scope, 2),
            };
            assignments.push(Assignment::new(parameter.identifier.node.clone(), value));
        }
        ProcessExprKind::Id(PROCESS.to_string().into(), assignments).into()
    }

    /// `tau`, an action, or a multi-action of two actions, over the variables in `scope`.
    fn multi_action<R: Rng>(&self, rng: &mut R, scope: &[IdDecl]) -> ProcessExpr {
        let action = |rng: &mut R| -> ProcessExpr {
            let action = self.actions.choose(rng).expect("there are actions");
            let arguments = action
                .args
                .iter()
                .map(|sort| random_value_expression(rng, self.data, sort, scope, 1))
                .collect();
            ProcessExprKind::Action(action.identifier.clone(), arguments).into()
        };
        match rng.random_range(0..8) {
            0 => ProcessExprKind::Tau.into(),
            1 => binary(ProcExprBinaryOp::CommMerge, action(rng), action(rng)),
            _ => action(rng),
        }
    }
}
