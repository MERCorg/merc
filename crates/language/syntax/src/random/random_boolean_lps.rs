use rand::Rng;
use rand::RngExt;

use merc_utilities::Span;

use crate::ActDecl;
use crate::Assignment;
use crate::DataExpr;
use crate::DataExprBinaryOp;
use crate::DataExprKind;
use crate::DataExprUnaryOp;
use crate::IdDecl;
use crate::ProcDecl;
use crate::ProcExprBinaryOp;
use crate::ProcessExpr;
use crate::ProcessExprKind;
use crate::Sort;
use crate::SortExpression;
use crate::SortExpressionKind;
use crate::UntypedProcessSpecification;

/// The action label `send: Bool` of the generated LPSs.
const ACTION_WITH_ARGUMENT: &str = "send";
/// The action label `step` of the generated LPSs, without arguments.
const ACTION: &str = "step";
const PROCESS: &str = "P";

/// A random LPS without a data specification, whose parameters and summation variables are Booleans
/// named by `variables`, so that it has at most `2^variables.len()` states. The names are both
/// parameters and summation variables, so that a summation variable can shadow a parameter.
///
/// # Postconditions
///
/// - it type checks against the empty data specification, and is linear: a single process whose body
///   is a choice between one to `summands` summands `sum e. c -> α . P(…)` or `sum e. c -> delta`,
///   where the sum and the condition can be absent;
/// - `α` is `tau`, or a multi-action of at most two actions `send(b)` and `step`;
/// - the summands assign some of the parameters. The values are often constants or the parameter
///   itself, so that parameters are constant or only feed themselves;
/// - the initial process has the literals `true` and `false` as arguments.
///
/// # Panics
///
/// If `summands` is zero, or `variables` has a name of an action or the process.
pub fn random_boolean_lps<R: Rng>(rng: &mut R, variables: &[&str], summands: usize) -> UntypedProcessSpecification {
    assert!(summands > 0, "there is at least one summand");
    assert!(
        !variables
            .iter()
            .any(|name| [ACTION_WITH_ARGUMENT, ACTION, PROCESS].contains(name)),
        "the names of the variables are not used otherwise"
    );

    let parameters = random_names(rng, variables, 0.7);
    let body = (0..rng.random_range(1..=summands))
        .map(|_| random_summand(rng, variables, &parameters))
        .reduce(|lhs, rhs| binary(ProcExprBinaryOp::Choice, lhs, rhs))
        .expect("there is at least one summand");
    let initial = parameters.iter().map(|_| literal(rng.random_bool(0.5))).collect();

    let action = |name: &str, args: Vec<SortExpression>| ActDecl {
        identifier: name.to_string().into(),
        args,
        span: Span::default(),
    };
    UntypedProcessSpecification {
        data_specification: Default::default(),
        global_variables: Vec::new(),
        action_declarations: vec![
            action(
                ACTION_WITH_ARGUMENT,
                vec![SortExpressionKind::Simple(Sort::Bool).into()],
            ),
            action(ACTION, Vec::new()),
        ],
        process_declarations: vec![ProcDecl {
            identifier: PROCESS.to_string().into(),
            params: declarations(&parameters),
            body,
            span: Span::default(),
        }],
        init: Some(ProcessExprKind::Action(PROCESS.to_string().into(), initial).into()),
    }
}

/// A random summand of the process with the given `parameters`.
fn random_summand<R: Rng>(rng: &mut R, variables: &[&str], parameters: &[&str]) -> ProcessExpr {
    let summation = random_names(rng, variables, 0.25);
    let scope = [parameters, &summation].concat();

    let mut summand = if rng.random_bool(0.15) {
        ProcessExprKind::Delta.into()
    } else {
        let action = random_multi_action(rng, &scope);
        let assignments = parameters
            .iter()
            .filter_map(|parameter| {
                let value = match rng.random_range(0..5) {
                    0 => return None,
                    1 => literal(rng.random_bool(0.8)),
                    2 => DataExpr::id(*parameter),
                    _ => random_data(rng, &scope),
                };
                Some(Assignment::new(parameter.to_string(), value))
            })
            .collect();
        let instance = ProcessExprKind::Id(PROCESS.to_string().into(), assignments).into();
        binary(ProcExprBinaryOp::Sequence, action, instance)
    };

    if rng.random_bool(0.8) {
        summand = ProcessExprKind::Condition {
            condition: random_data(rng, &scope),
            then: Box::new(summand),
            else_: None,
        }
        .into();
    }
    if !summation.is_empty() {
        summand = ProcessExprKind::Sum {
            variables: declarations(&summation),
            operand: Box::new(summand),
        }
        .into();
    }
    summand
}

/// `tau`, an action, or a multi-action of two actions, over the variables in `scope`.
fn random_multi_action<R: Rng>(rng: &mut R, scope: &[&str]) -> ProcessExpr {
    let action = |rng: &mut R| -> ProcessExpr {
        if rng.random_bool(0.5) {
            ProcessExprKind::Action(ACTION_WITH_ARGUMENT.to_string().into(), vec![random_data(rng, scope)]).into()
        } else {
            ProcessExprKind::Action(ACTION.to_string().into(), Vec::new()).into()
        }
    };
    match rng.random_range(0..8) {
        0 => ProcessExprKind::Tau.into(),
        1 => binary(ProcExprBinaryOp::CommMerge, action(rng), action(rng)),
        _ => action(rng),
    }
}

/// A random Boolean data expression over the variables in `scope`.
fn random_data<R: Rng>(rng: &mut R, scope: &[&str]) -> DataExpr {
    let atom = |rng: &mut R| -> DataExpr {
        if scope.is_empty() || rng.random_bool(0.3) {
            literal(rng.random_bool(0.5))
        } else {
            DataExpr::id(scope[rng.random_range(0..scope.len())])
        }
    };
    match rng.random_range(0..6) {
        0 => DataExpr::unary(DataExprUnaryOp::Negation, atom(rng)),
        1 => DataExpr::binary(DataExprBinaryOp::Conj, atom(rng), atom(rng)),
        2 => DataExpr::binary(DataExprBinaryOp::Disj, atom(rng), atom(rng)),
        3 => DataExpr::binary(DataExprBinaryOp::Equal, atom(rng), atom(rng)),
        _ => atom(rng),
    }
}

/// Every name of `variables` with the given probability.
fn random_names<'a, R: Rng>(rng: &mut R, variables: &[&'a str], probability: f64) -> Vec<&'a str> {
    variables
        .iter()
        .copied()
        .filter(|_| rng.random_bool(probability))
        .collect()
}

/// The declarations `name: Bool` of `names`.
fn declarations(names: &[&str]) -> Vec<IdDecl> {
    names
        .iter()
        .map(|name| {
            IdDecl::new(
                name.to_string(),
                SortExpressionKind::Simple(Sort::Bool).into(),
                Span::default(),
            )
        })
        .collect()
}

fn literal(value: bool) -> DataExpr {
    DataExprKind::Bool(value).into()
}

fn binary(op: ProcExprBinaryOp, lhs: ProcessExpr, rhs: ProcessExpr) -> ProcessExpr {
    ProcessExprKind::Binary {
        op,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
    }
    .into()
}
