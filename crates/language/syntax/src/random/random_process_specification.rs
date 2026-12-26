use rand::Rng;
use rand::RngExt;
use rand::seq::IndexedRandom;
use rand::seq::SliceRandom;

use merc_utilities::Span;

use super::random_scope::random_declared_sort;
use super::random_scope::random_finite_sort;
use super::random_scope::random_global_variables;
use super::random_scope::random_parameters;
use super::random_scope::unused_name;
use crate::ActDecl;
use crate::ActionName;
use crate::Assignment;
use crate::CommExpr;
use crate::DataExpr;
use crate::IdDecl;
use crate::MultiActionLabel;
use crate::ProcDecl;
use crate::ProcExprBinaryOp;
use crate::ProcessExpr;
use crate::ProcessExprKind;
use crate::Rename;
use crate::Sort;
use crate::SortExpression;
use crate::SortExpressionKind;
use crate::UntypedDataSpecification;
use crate::UntypedProcessSpecification;
use crate::random_data_specification;
use crate::random_value_expression;

/// The names of the actions, which are not names of variables: `(b || b) -> P` with an action `b` reads
/// as the process `b || (b -> P)`.
const ACTIONS: &[&str] = &["a", "b", "c", "d"];
const PROCESSES: &[&str] = &["P", "Q", "R"];

/// The names of the summation variables, which are not names of parameters.
const SUMMATION_VARIABLES: &[&str] = &["s1", "s2", "s3"];

/// A random process specification over a [random_data_specification] with the given `sort_count` and
/// `max_sort_depth`. It has at most three processes, `equation_count`, whose bodies nest at most
/// `depth` operators, and an initial process that puts these in parallel below operators such as
/// `allow` and `comm`.
///
/// The actions have data arguments, and occur in multi-actions. The processes have Boolean
/// parameters, natural numbers if `use_integers` is set, and a parameter of a declared sort.
///
/// # Postconditions
///
/// - It type checks. In particular `rename` and `comm` only relate actions with the same sorts.
/// - Every process instance in the body of a process comes after an action.
pub fn random_process_specification<R: Rng>(
    rng: &mut R,
    sort_count: usize,
    max_sort_depth: usize,
    equation_count: usize,
    depth: usize,
    use_integers: bool,
) -> UntypedProcessSpecification {
    let data_specification = random_data_specification(rng, sort_count, max_sort_depth);
    let global_variables = random_global_variables(rng, &data_specification);

    // The actions share two lists of arguments, so that some can be renamed or communicate.
    let arguments = [
        random_arguments(rng, &data_specification, use_integers),
        random_arguments(rng, &data_specification, use_integers),
    ];
    let action_declarations: Vec<ActDecl> = ACTIONS
        .iter()
        .map(|name| ActDecl {
            identifier: name.to_string().into(),
            args: arguments.choose(rng).expect("there are two lists").clone(),
            span: Span::default(),
        })
        .collect();

    let mut pool = vec![("p", Sort::Bool), ("q", Sort::Bool)];
    if use_integers {
        pool.extend([("m", Sort::Nat), ("n", Sort::Nat)]);
    }
    let processes: Vec<Process> = PROCESSES
        .iter()
        .take(equation_count)
        .enumerate()
        .map(|(index, name)| Process {
            name,
            parameters: random_parameters(rng, &data_specification, &pool, &format!("rich{index}")),
        })
        .collect();

    let generator = Generator {
        data: &data_specification,
        actions: &action_declarations,
        processes: &processes,
        use_integers,
    };
    let process_declarations = processes
        .iter()
        .map(|process| {
            let scope = [global_variables.as_slice(), &process.parameters].concat();
            ProcDecl {
                identifier: process.name.to_string().into(),
                params: process.parameters.clone(),
                body: generator.process(rng, depth, &scope, true),
                span: Span::default(),
            }
        })
        .collect();
    let init = generator.initial_process(rng, &global_variables);

    UntypedProcessSpecification {
        global_variables,
        process_declarations,
        init: Some(init),
        action_declarations,
        data_specification,
    }
}

/// The sorts of at most two arguments of an action.
fn random_arguments<R: Rng>(rng: &mut R, data: &UntypedDataSpecification, use_integers: bool) -> Vec<SortExpression> {
    (0..rng.random_range(0..=2))
        .map(|_| match random_declared_sort(rng, data) {
            Some(sort) if rng.random_bool(0.5) => sort,
            _ if use_integers && rng.random_bool(0.5) => SortExpressionKind::Simple(Sort::Nat).into(),
            _ => SortExpressionKind::Simple(Sort::Bool).into(),
        })
        .collect()
}

/// `lhs op rhs`.
pub(super) fn binary(op: ProcExprBinaryOp, lhs: ProcessExpr, rhs: ProcessExpr) -> ProcessExpr {
    ProcessExprKind::Binary {
        op,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
    }
    .into()
}

struct Process {
    name: &'static str,
    parameters: Vec<IdDecl>,
}

struct Generator<'a> {
    data: &'a UntypedDataSpecification,
    actions: &'a [ActDecl],
    processes: &'a [Process],
    use_integers: bool,
}

impl Generator<'_> {
    /// A random Boolean expression over the variables in `scope`.
    fn condition<R: Rng>(&self, rng: &mut R, scope: &[IdDecl]) -> DataExpr {
        random_value_expression(rng, self.data, &SortExpressionKind::Simple(Sort::Bool).into(), scope, 2)
    }

    fn action<R: Rng>(&self, rng: &mut R, scope: &[IdDecl]) -> ProcessExpr {
        let action = self.actions.choose(rng).expect("there are actions");
        let arguments = action
            .args
            .iter()
            .map(|sort| random_value_expression(rng, self.data, sort, scope, 2))
            .collect();
        ProcessExprKind::Action(action.identifier.clone(), arguments).into()
    }

    /// An action, or a multi-action of two actions.
    fn multi_action<R: Rng>(&self, rng: &mut R, scope: &[IdDecl]) -> ProcessExpr {
        let action = self.action(rng, scope);
        if rng.random_bool(0.2) {
            return binary(ProcExprBinaryOp::CommMerge, action, self.action(rng, scope));
        }
        action
    }

    /// An instance of `process`, by assignments or with a list of arguments.
    fn instance<R: Rng>(&self, rng: &mut R, process: &Process, scope: &[IdDecl]) -> ProcessExpr {
        let mut values = Vec::new();
        for parameter in &process.parameters {
            values.push(random_value_expression(rng, self.data, &parameter.sort, scope, 2));
        }
        let name = process.name.to_string();
        if rng.random_bool(0.3) {
            return ProcessExprKind::Action(name.into(), values).into();
        }
        let assignments = process
            .parameters
            .iter()
            .zip(values)
            .map(|(parameter, value)| Assignment::new(parameter.identifier.node.clone(), value))
            .collect();
        ProcessExprKind::Id(name.into(), assignments).into()
    }

    /// `delta`, `tau`, a multi-action, or an instance of a process if this is not `guarded`.
    fn leaf<R: Rng>(&self, rng: &mut R, scope: &[IdDecl], guarded: bool) -> ProcessExpr {
        match rng.random_range(0..12) {
            0 => ProcessExprKind::Delta.into(),
            1 => ProcessExprKind::Tau.into(),
            2..=4 if !guarded => {
                let process = self.processes.choose(rng).expect("this is the body of a process");
                self.instance(rng, process, scope)
            }
            _ => self.multi_action(rng, scope),
        }
    }

    /// A random process over the variables in `scope`, in which an instance of a process comes after
    /// an action if this is `guarded`.
    fn process<R: Rng>(&self, rng: &mut R, depth: usize, scope: &[IdDecl], guarded: bool) -> ProcessExpr {
        if depth == 0 {
            return self.leaf(rng, scope, guarded);
        }
        match rng.random_range(0..10) {
            0 | 1 => self.leaf(rng, scope, guarded),
            2 => {
                let Some(name) = unused_name(SUMMATION_VARIABLES, scope) else {
                    return self.leaf(rng, scope, guarded);
                };
                let sort = if self.use_integers && rng.random_bool(0.3) {
                    SortExpressionKind::Simple(Sort::Nat).into()
                } else {
                    random_finite_sort(rng, self.data)
                };
                let variable = IdDecl::new(name.to_string(), sort, Span::default());
                let scope = [scope, std::slice::from_ref(&variable)].concat();
                ProcessExprKind::Sum {
                    variables: vec![variable],
                    operand: Box::new(self.process(rng, depth - 1, &scope, guarded)),
                }
                .into()
            }
            operator @ (3 | 4) => ProcessExprKind::Condition {
                condition: self.condition(rng, scope),
                then: Box::new(self.process(rng, depth - 1, scope, guarded)),
                else_: (operator == 4).then(|| Box::new(self.process(rng, depth - 1, scope, guarded))),
            }
            .into(),
            5 | 6 => binary(
                ProcExprBinaryOp::Choice,
                self.process(rng, depth - 1, scope, guarded),
                self.process(rng, depth - 1, scope, guarded),
            ),
            _ => binary(
                ProcExprBinaryOp::Sequence,
                self.multi_action(rng, scope),
                self.process(rng, depth - 1, scope, false),
            ),
        }
    }

    /// The processes in parallel, in a random order and grouping, below at most five operators.
    fn initial_process<R: Rng>(&self, rng: &mut R, global_variables: &[IdDecl]) -> ProcessExpr {
        let mut processes: Vec<ProcessExpr> = self
            .processes
            .iter()
            .map(|process| self.instance(rng, process, global_variables))
            .collect();
        while processes.len() > 1 {
            let rhs = processes.swap_remove(rng.random_range(0..processes.len()));
            let lhs = processes.swap_remove(rng.random_range(0..processes.len()));
            processes.push(binary(ProcExprBinaryOp::Parallel, lhs, rhs));
        }
        let Some(mut result) = processes.pop() else {
            return ProcessExprKind::Delta.into();
        };
        for _ in 0..rng.random_range(0..=5) {
            result = self.wrapped(rng, result);
        }
        result
    }

    /// Applies one of `hide`, `block`, `rename`, `comm` and `allow` to `operand`.
    fn wrapped<R: Rng>(&self, rng: &mut R, operand: ProcessExpr) -> ProcessExpr {
        let operand = Box::new(operand);
        // Random actions with the same sorts, among which at least the first.
        let mut related: Vec<&ActDecl> = self.actions.iter().collect();
        related.shuffle(rng);
        let sorts = &related[0].args;
        let related: Vec<ActionName> = related
            .iter()
            .filter(|action| action.args == *sorts)
            .map(|action| action.identifier.clone())
            .collect();

        match (rng.random_range(0..5), related.as_slice()) {
            (0, [action, ..]) => ProcessExprKind::Hide {
                actions: vec![action.clone()],
                operand,
            },
            (1, [action, ..]) => ProcessExprKind::Block {
                actions: vec![action.clone()],
                operand,
            },
            (2, [from, to, ..]) => ProcessExprKind::Rename {
                renames: vec![Rename {
                    from: from.clone(),
                    to: to.clone(),
                }],
                operand,
            },
            (3, [lhs, rhs, to, ..]) => ProcessExprKind::Comm {
                comm: vec![CommExpr::new(
                    MultiActionLabel::new(vec![lhs.clone(), rhs.clone()]),
                    to.clone(),
                )],
                operand,
            },
            _ => {
                let mut labels: Vec<MultiActionLabel> = (0..5)
                    .map(|_| {
                        let size = rng.random_range(1..=2);
                        let mut actions: Vec<ActionName> = self
                            .actions
                            .sample(rng, size)
                            .map(|action| action.identifier.clone())
                            .collect();
                        actions.sort();
                        MultiActionLabel::new(actions)
                    })
                    .collect();
                labels.sort();
                labels.dedup();
                ProcessExprKind::Allow {
                    actions: labels,
                    operand,
                }
            }
        }
        .into()
    }
}
