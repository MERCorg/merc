//! Lowering a type checked linear process specification to its term representation.

use itertools::Itertools;
use merc_aterm::ATermString;
use merc_data::DataExpression;
use merc_data::DataVariable;
#[cfg(doc)]
use merc_data::Mcrl2DataSpecification;
use merc_lowering::lower_data_specification;
use merc_lowering::lower_expression;
use merc_lowering::lower_resolved_sort;
use merc_process::Declaration;
use merc_process::ProcessSpecification;
use merc_process::ProcessTyping;
use merc_syntax::DataExpr;
use merc_syntax::IdDecl;
use merc_syntax::ProcExprBinaryOp;
use merc_syntax::ProcessExpr;
use merc_syntax::ProcessExprKind;
use merc_syntax::Span;
use merc_syntax::UntypedProcessSpecification;
use merc_typecheck::DataSpecification;
use merc_utilities::MercError;

use crate::Action;
use crate::ActionLabel;
use crate::ActionSummand;
use crate::DeadlockSummand;
use crate::LinearProcessSpecification;
use crate::MultiAction;
use crate::transformations::normalise_sorts;

/// Why a process specification is not linear, see [LinearProcessSpecification::from_specification].
#[non_exhaustive]
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum NotLinearError {
    #[error("a linear process specification has one process equation, and not {count}")]
    NumberOfProcesses { count: usize },
    #[error("a linear process specification has an initial process")]
    MissingInit,
    #[error(
        "a summand has to be an action followed by the process, or 'delta', optionally below one sum and one condition without '<>'"
    )]
    Summand { span: Span },
    #[error("the action of a summand has to be 'tau' or a multi-action")]
    MultiAction { span: Span },
    #[error("an instance of the process is expected here")]
    Instance { span: Span },
    #[error("the summation variable '{name}' is declared more than once in a summand")]
    DuplicateSummationVariable { name: String, span: Span },
}

impl LinearProcessSpecification {
    /// Lowers the type checked process specification `spec`, which has to be in linear form, to
    /// terms. The linear form is a single process equation `P(d: D) = s₁ + … + sₙ` with the initial
    /// process `P(h)`, where every summand is one of
    ///
    /// - `sum e: E . c -> α @ t . P(g)`, where `α` is `tau` or a multi-action `a₁(f₁) | … | aₙ(fₙ)`;
    /// - `sum e: E . c -> delta @ t`.
    ///
    /// The sum, the condition and the time may each be absent, and an instance of `P` is either
    /// positional or a list of assignments. This is the form in which an LPS is printed.
    ///
    /// # Postconditions
    ///
    /// - The global variables, action labels, process parameters and summation variables are those
    ///   of `spec`, in the same order. The action summands are in the order of `spec`, and so are
    ///   the deadlock summands. Nothing is renamed, so a summation variable can shadow a parameter.
    /// - An absent condition is `true`, and a parameter that an instance does not assign is `None`
    ///   in [ActionSummand::next_state]. A `tau` in a multi-action is left out.
    /// - Every data expression is the image of the text, widened to the sort that its position
    ///   requires (see [lower_expression]): nothing is simplified.
    /// - The [user defined part](Mcrl2DataSpecification::user_defined) of the data specification
    ///   is that of `spec`, and its system defined part covers every sort that the process uses,
    ///   so a rewriter can be built from it.
    /// - The sorts are normalised and the result is
    ///   [well typed](LinearProcessSpecification::check_well_typed).
    ///
    /// # Errors
    ///
    /// When `spec` is not in linear form, or a sum declares two variables of the same name. It is not
    /// linearised.
    ///
    /// # Panics
    ///
    /// When lowering does not support a construct that type checking accepted, which is a bug.
    pub fn from_specification(spec: &ProcessSpecification) -> Result<Self, NotLinearError> {
        let data = spec.data_specification();
        let typing = spec.process_typing();
        let [process] = spec.process_declarations() else {
            return Err(NotLinearError::NumberOfProcesses {
                count: spec.process_declarations().len(),
            });
        };
        let Some(init) = spec.init() else {
            return Err(NotLinearError::MissingInit);
        };

        let variables = |declarations: &[IdDecl]| -> Vec<DataVariable> {
            declarations
                .iter()
                .map(|declaration| lower_variable(data, typing, declaration))
                .collect()
        };
        let process_parameters = variables(&process.params);
        let action_labels: Vec<ActionLabel> = typing
            .actions()
            .iter()
            .map(|action| {
                let sorts = action
                    .domain
                    .iter()
                    .map(|&sort| lower_resolved_sort(data, sort))
                    .collect();
                ActionLabel::new(ATermString::new(&action.name), sorts)
            })
            .collect();

        let lowering = Lowering {
            data,
            typing,
            action_labels: &action_labels,
            parameters: &process_parameters,
        };
        let mut action_summands = Vec::new();
        let mut deadlock_summands = Vec::new();
        // The operands of the choice that are not lowered yet, the leftmost on top. A choice between
        // many summands is a deep syntax tree, so it is not traversed by recursion.
        let mut pending = vec![&process.body];
        while let Some(expr) = pending.pop() {
            if let ProcessExprKind::Binary {
                op: ProcExprBinaryOp::Choice,
                lhs,
                rhs,
            } = &expr.node
            {
                pending.extend([&**rhs, &**lhs]);
            } else {
                match lowering.summand(expr)? {
                    Summand::Action(summand) => action_summands.push(summand),
                    Summand::Deadlock(summand) => deadlock_summands.push(summand),
                }
            }
        }

        let initial_state = lowering
            .instance(init)?
            .into_iter()
            .map(|value| value.expect("type checking requires that the initial process assigns every parameter"))
            .collect();

        let lps = normalise_sorts(&LinearProcessSpecification {
            data_specification: lower_data_specification(data),
            global_variables: variables(spec.global_variables()),
            action_labels,
            process_parameters,
            action_summands,
            deadlock_summands,
            initial_state,
        });
        debug_assert!(
            lps.check_well_typed().is_ok(),
            "a lowered LPS is well typed: {:?}",
            lps.check_well_typed()
        );
        Ok(lps)
    }

    /// Parses, type checks and lowers the linear process specification `text`, see
    /// [LinearProcessSpecification::from_specification].
    ///
    /// # Errors
    ///
    /// When `text` does not parse, does not type check or is not in linear form.
    pub fn from_text(text: &str) -> Result<Self, MercError> {
        let untyped = UntypedProcessSpecification::parse(text)?;
        let spec = ProcessSpecification::from_untyped(untyped)?;
        Ok(LinearProcessSpecification::from_specification(&spec)?)
    }
}

/// The variable that `declaration` declares.
fn lower_variable(data: &DataSpecification, typing: &ProcessTyping, declaration: &IdDecl) -> DataVariable {
    DataVariable::with_sort(
        declaration.identifier.as_str(),
        lower_resolved_sort(data, typing.variable_sort(declaration)).copy(),
    )
}

/// A lowered summand of the process.
enum Summand {
    Action(ActionSummand),
    Deadlock(DeadlockSummand),
}

/// Lowers the parts of a process body and of the initial process.
struct Lowering<'a> {
    data: &'a DataSpecification,
    typing: &'a ProcessTyping,
    action_labels: &'a [ActionLabel],
    parameters: &'a [DataVariable],
}

impl Lowering<'_> {
    /// Lowers a data expression of the process.
    fn expression(&self, expr: &DataExpr) -> DataExpression {
        lower_expression(self.data, self.typing.expression(expr))
    }

    /// Lowers a summand `sum e: E . c -> α @ t . P(g)` or `sum e: E . c -> delta @ t`.
    fn summand(&self, mut expr: &ProcessExpr) -> Result<Summand, NotLinearError> {
        let mut summation_variables = Vec::new();
        if let ProcessExprKind::Sum { variables, operand } = &expr.node {
            if let Some(declaration) = variables
                .iter()
                .duplicates_by(|declaration| declaration.identifier.as_str())
                .next()
            {
                return Err(NotLinearError::DuplicateSummationVariable {
                    name: declaration.identifier.node.clone(),
                    span: declaration.identifier.span.clone(),
                });
            }
            summation_variables = variables
                .iter()
                .map(|declaration| lower_variable(self.data, self.typing, declaration))
                .collect();
            expr = operand;
        }

        let mut condition = DataExpression::bool_literal(true);
        if let ProcessExprKind::Condition {
            condition: source,
            then,
            else_: None,
        } = &expr.node
        {
            condition = self.expression(source);
            expr = then;
        }

        if let ProcessExprKind::Binary {
            op: ProcExprBinaryOp::Sequence,
            lhs,
            rhs,
        } = &expr.node
        {
            let action = self.multi_action(lhs)?;
            let next_state = self.instance(rhs)?;
            return Ok(Summand::Action(ActionSummand::new(
                summation_variables,
                condition,
                action,
                next_state,
            )));
        }

        let (expr, time) = self.time(expr);
        if !matches!(expr.node, ProcessExprKind::Delta) {
            return Err(NotLinearError::Summand {
                span: expr.span.clone(),
            });
        }
        Ok(Summand::Deadlock(DeadlockSummand {
            summation_variables,
            condition,
            time,
        }))
    }

    /// Splits `p @ t` into `p` and the lowered `t`. The time of any other expression is absent.
    fn time<'e>(&self, expr: &'e ProcessExpr) -> (&'e ProcessExpr, Option<DataExpression>) {
        match &expr.node {
            ProcessExprKind::At { expr, operand } => (expr, Some(self.expression(operand))),
            _ => (expr, None),
        }
    }

    /// Lowers `a₁(f₁) | … | aₙ(fₙ) @ t`, in which an operand can also be `tau`.
    fn multi_action(&self, expr: &ProcessExpr) -> Result<MultiAction, NotLinearError> {
        let (expr, time) = self.time(expr);
        let mut actions = Vec::new();
        // The operands that are not lowered yet, the leftmost on top.
        let mut pending = vec![expr];
        while let Some(expr) = pending.pop() {
            match (&expr.node, self.typing.declaration(expr)) {
                (ProcessExprKind::Tau, _) => {}
                (
                    ProcessExprKind::Binary {
                        op: ProcExprBinaryOp::CommMerge,
                        lhs,
                        rhs,
                    },
                    _,
                ) => pending.extend([&**rhs, &**lhs]),
                (ProcessExprKind::Action(_, arguments), Some(Declaration::Action(action))) => {
                    let arguments = arguments.iter().map(|argument| self.expression(argument)).collect();
                    actions.push(Action::new(self.action_labels[action].clone(), arguments));
                }
                _ => {
                    return Err(NotLinearError::MultiAction {
                        span: expr.span.clone(),
                    });
                }
            }
        }
        Ok(MultiAction::new(actions, time))
    }

    /// Lowers an instance of the process to the value of every parameter that it assigns.
    fn instance(&self, expr: &ProcessExpr) -> Result<Vec<Option<DataExpression>>, NotLinearError> {
        match (&expr.node, self.typing.declaration(expr)) {
            (ProcessExprKind::Action(_, arguments), Some(Declaration::Process(_))) => Ok(arguments
                .iter()
                .map(|argument| Some(self.expression(argument)))
                .collect()),
            (ProcessExprKind::Id(_, assignments), _) => Ok(self
                .parameters
                .iter()
                .map(|parameter| {
                    assignments
                        .iter()
                        .find(|assignment| assignment.identifier == parameter.name())
                        .map(|assignment| self.expression(&assignment.expr))
                })
                .collect()),
            _ => Err(NotLinearError::Instance {
                span: expr.span.clone(),
            }),
        }
    }
}
