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
use merc_process::BodyTyping;
use merc_process::NodeTyping;
use merc_process::ProcessSpecification;
use merc_syntax::IdDecl;
use merc_syntax::ProcExprBinaryOp;
use merc_syntax::ProcessExpr;
use merc_syntax::ProcessExprKind;
use merc_syntax::Span;
use merc_syntax::UntypedProcessSpecification;
use merc_typecheck::DataSpecification;
use merc_typecheck::internal::ResolvedSortId;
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
        let ([process], [parameter_sorts], [body_typing]) = (
            spec.process_declarations(),
            typing.parameter_sorts.as_slice(),
            typing.bodies.as_slice(),
        ) else {
            return Err(NotLinearError::NumberOfProcesses {
                count: spec.process_declarations().len(),
            });
        };
        let (Some(init), Some(init_typing)) = (spec.init(), &typing.init) else {
            return Err(NotLinearError::MissingInit);
        };

        let variables = |declarations: &[IdDecl], sorts: &[ResolvedSortId]| -> Vec<DataVariable> {
            declarations
                .iter()
                .zip(sorts)
                .map(|(declaration, &sort)| lower_variable(data, declaration, sort))
                .collect()
        };
        let process_parameters = variables(&process.params, parameter_sorts);
        let action_labels: Vec<ActionLabel> = typing
            .actions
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

        let mut lowering = BodyLowering::new(data, body_typing, &action_labels, &process_parameters);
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
                lowering.next_node();
                pending.extend([&**rhs, &**lhs]);
            } else {
                match lowering.summand(expr)? {
                    Summand::Action(summand) => action_summands.push(summand),
                    Summand::Deadlock(summand) => deadlock_summands.push(summand),
                }
            }
        }
        lowering.finish();

        let mut lowering = BodyLowering::new(data, init_typing, &action_labels, &process_parameters);
        let initial_state = lowering
            .instance(init)?
            .into_iter()
            .map(|value| value.expect("type checking requires that the initial process assigns every parameter"))
            .collect();
        lowering.finish();

        let lps = normalise_sorts(&LinearProcessSpecification {
            data_specification: lower_data_specification(data),
            global_variables: variables(spec.global_variables(), &typing.global_sorts),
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

/// The variable of `declaration`, whose sort was resolved to `sort`.
fn lower_variable(data: &DataSpecification, declaration: &IdDecl, sort: ResolvedSortId) -> DataVariable {
    DataVariable::with_sort(declaration.identifier.as_str(), lower_resolved_sort(data, sort).copy())
}

/// A lowered summand of the process.
enum Summand {
    Action(ActionSummand),
    Deadlock(DeadlockSummand),
}

/// Lowers the parts of a process body, or of the initial process, alongside its [BodyTyping].
///
/// Every method takes the typing of the nodes it lowers from `nodes`, which are in pre-order, so the
/// parts have to be lowered in written order.
struct BodyLowering<'a> {
    data: &'a DataSpecification,
    typing: &'a BodyTyping,
    /// The typing of the nodes that are not lowered yet.
    nodes: std::slice::Iter<'a, NodeTyping>,
    action_labels: &'a [ActionLabel],
    parameters: &'a [DataVariable],
}

impl<'a> BodyLowering<'a> {
    fn new(
        data: &'a DataSpecification,
        typing: &'a BodyTyping,
        action_labels: &'a [ActionLabel],
        parameters: &'a [DataVariable],
    ) -> Self {
        BodyLowering {
            data,
            typing,
            nodes: typing.nodes.iter(),
            action_labels,
            parameters,
        }
    }

    /// Takes the typing of the next node.
    fn next_node(&mut self) -> &'a NodeTyping {
        self.nodes.next().expect("type checking visited every node of the body")
    }

    /// Takes the typing of the next node, which has a single data expression, and lowers that.
    fn next_expression(&mut self) -> DataExpression {
        match self.next_node() {
            NodeTyping::Expression(expression) => lower_expression(self.data, expression),
            _ => unreachable!("type checking recorded the condition or time of the node"),
        }
    }

    /// Checks that every node was lowered.
    fn finish(self) {
        assert!(self.nodes.as_slice().is_empty(), "every node of the body is lowered");
    }

    /// Lowers a summand `sum e: E . c -> α @ t . P(g)` or `sum e: E . c -> delta @ t`.
    fn summand(&mut self, mut expr: &ProcessExpr) -> Result<Summand, NotLinearError> {
        let mut summation_variables = Vec::new();
        if let ProcessExprKind::Sum { variables, operand } = &expr.node {
            self.next_node();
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
                .map(|declaration| {
                    let id = declaration
                        .var_id
                        .expect("variable resolution assigned every declaration a VarId");
                    lower_variable(self.data, declaration, self.typing.variable_sorts[&id])
                })
                .collect();
            expr = operand;
        }

        let mut condition = DataExpression::bool_literal(true);
        if let ProcessExprKind::Condition { then, else_: None, .. } = &expr.node {
            condition = self.next_expression();
            expr = then;
        }

        if let ProcessExprKind::Binary {
            op: ProcExprBinaryOp::Sequence,
            lhs,
            rhs,
        } = &expr.node
        {
            self.next_node();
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
        self.next_node();
        Ok(Summand::Deadlock(DeadlockSummand {
            summation_variables,
            condition,
            time,
        }))
    }

    /// Splits `p @ t` into `p` and the lowered `t`. The time of any other expression is absent.
    fn time<'e>(&mut self, expr: &'e ProcessExpr) -> (&'e ProcessExpr, Option<DataExpression>) {
        match &expr.node {
            ProcessExprKind::At { expr, .. } => (expr, Some(self.next_expression())),
            _ => (expr, None),
        }
    }

    /// Lowers `a₁(f₁) | … | aₙ(fₙ) @ t`, in which an operand can also be `tau`.
    fn multi_action(&mut self, expr: &ProcessExpr) -> Result<MultiAction, NotLinearError> {
        let (expr, time) = self.time(expr);
        let mut actions = Vec::new();
        // The operands that are not lowered yet, the leftmost on top.
        let mut pending = vec![expr];
        while let Some(expr) = pending.pop() {
            match (&expr.node, self.next_node()) {
                (ProcessExprKind::Tau, _) => {}
                (
                    ProcessExprKind::Binary {
                        op: ProcExprBinaryOp::CommMerge,
                        lhs,
                        rhs,
                    },
                    _,
                ) => pending.extend([&**rhs, &**lhs]),
                (_, NodeTyping::Action { action, arguments }) => {
                    let arguments = arguments
                        .iter()
                        .map(|argument| lower_expression(self.data, argument))
                        .collect();
                    actions.push(Action::new(self.action_labels[*action].clone(), arguments));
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
    fn instance(&mut self, expr: &ProcessExpr) -> Result<Vec<Option<DataExpression>>, NotLinearError> {
        match (&expr.node, self.next_node()) {
            (ProcessExprKind::Action(..), NodeTyping::Instance { arguments, .. }) => Ok(arguments
                .iter()
                .map(|argument| Some(lower_expression(self.data, argument)))
                .collect()),
            (ProcessExprKind::Id(_, assignments), NodeTyping::Assignments { values, .. }) => Ok(self
                .parameters
                .iter()
                .map(|parameter| {
                    assignments
                        .iter()
                        .zip(values)
                        .find(|(assignment, _)| assignment.identifier == parameter.name())
                        .map(|(_, value)| lower_expression(self.data, value))
                })
                .collect()),
            _ => Err(NotLinearError::Instance {
                span: expr.span.clone(),
            }),
        }
    }
}
