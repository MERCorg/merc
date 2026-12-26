use rand::Rng;
use rand::RngExt;

use super::random_data_expression::declare;
use crate::DataExpr;
use crate::DataExprBinaryOp;
use crate::DataExprKind;
use crate::PbesExpr;
use crate::PbesExprKind;
use crate::PresExpr;
use crate::PresExprKind;
use crate::ProcessExpr;
use crate::ProcessExprKind;
use crate::PropVarInst;
use crate::Quantifier;
use crate::Sort;
use crate::SortExpressionKind;
use crate::StandardFunction;
use crate::Traverse;
use crate::UntypedDataSpecification;
use crate::UntypedPbes;
use crate::UntypedPres;
use crate::UntypedProcessSpecification;

/// The most subexpressions that a mutated group of expressions has. The time to reject an ill-typed
/// expression is exponential in its size, since every sort of its numerals and every overload of its
/// operators is tried.
const MAX_SIZE: usize = 7;

/// The specifications that contain data expressions.
pub trait EmbeddedDataExpressions {
    /// Calls `function` on every group of data expressions whose sorts are inferred together: the condition
    /// and the sides of an equation, and otherwise a single expression that is not part of another one. The
    /// order is always the same.
    fn for_each_group(&mut self, function: &mut dyn FnMut(&mut [&mut DataExpr]));
}

impl EmbeddedDataExpressions for UntypedDataSpecification {
    fn for_each_group(&mut self, function: &mut dyn FnMut(&mut [&mut DataExpr])) {
        for block in &mut self.equation_declarations {
            for equation in &mut block.equations {
                let mut group: Vec<&mut DataExpr> = equation.condition.iter_mut().collect();
                group.push(&mut equation.lhs);
                group.push(&mut equation.rhs);
                function(&mut group);
            }
        }
    }
}

impl EmbeddedDataExpressions for UntypedProcessSpecification {
    fn for_each_group(&mut self, function: &mut dyn FnMut(&mut [&mut DataExpr])) {
        self.data_specification.for_each_group(function);
        let bodies = self.process_declarations.iter_mut().map(|process| &mut process.body);
        for body in bodies.chain(&mut self.init) {
            body.transform(|node: &mut ProcessExpr| match &mut node.node {
                ProcessExprKind::Action(_, arguments) => {
                    arguments.iter_mut().for_each(|argument| function(&mut [argument]));
                }
                ProcessExprKind::Id(_, assignments) => assignments
                    .iter_mut()
                    .for_each(|assignment| function(&mut [&mut assignment.expr])),
                ProcessExprKind::Condition { condition, .. } => function(&mut [condition]),
                ProcessExprKind::Dist { expr, .. } | ProcessExprKind::At { operand: expr, .. } => function(&mut [expr]),
                _ => {}
            });
        }
    }
}

impl EmbeddedDataExpressions for UntypedPbes {
    fn for_each_group(&mut self, function: &mut dyn FnMut(&mut [&mut DataExpr])) {
        self.data_specification.for_each_group(function);
        for equation in &mut self.equations {
            equation.formula.transform(|node: &mut PbesExpr| match &mut node.node {
                PbesExprKind::DataValExpr(expression) => function(&mut [expression]),
                PbesExprKind::PropVarInst(instantiation) => for_each_argument(instantiation, function),
                _ => {}
            });
        }
        for_each_argument(&mut self.init, function);
    }
}

impl EmbeddedDataExpressions for UntypedPres {
    fn for_each_group(&mut self, function: &mut dyn FnMut(&mut [&mut DataExpr])) {
        self.data_specification.for_each_group(function);
        for equation in &mut self.equations {
            equation.formula.transform(|node: &mut PresExpr| match &mut node.node {
                PresExprKind::DataValExpr(expression) => function(&mut [expression]),
                PresExprKind::PropVarInst(instantiation) => for_each_argument(instantiation, function),
                PresExprKind::LeftConstantMultiply { constant, .. }
                | PresExprKind::RightConstantMultiply { constant, .. } => function(&mut [constant]),
                _ => {}
            });
        }
        for_each_argument(&mut self.init, function);
    }
}

fn for_each_argument(instantiation: &mut PropVarInst, function: &mut dyn FnMut(&mut [&mut DataExpr])) {
    for argument in &mut instantiation.arguments {
        function(&mut [argument]);
    }
}

/// Replaces a random subexpression of a small data expression of `specification` by an expression that has
/// no type, whatever its context.
///
/// # Postconditions
///
/// If the result is true, a type checker rejects the specification. It is false, and the specification is
/// unchanged, when that contains no small data expression.
pub fn insert_ill_typed_expression<R: Rng, S: EmbeddedDataExpressions>(rng: &mut R, specification: &mut S) -> bool {
    let count = count_subexpressions(specification);
    if count == 0 {
        return false;
    }
    let position = rng.random_range(0..count);
    replace_at(specification, position, |expression| {
        random_ill_typed_expression(rng, expression)
    });
    true
}

/// Replaces a random subexpression of a small data expression of `specification` by a copy of another one.
/// The result can be well typed or not. When there is no small data expression, the specification is
/// unchanged.
pub fn replace_random_expression<R: Rng, S: EmbeddedDataExpressions>(rng: &mut R, specification: &mut S) {
    let count = count_subexpressions(specification);
    if count == 0 {
        return;
    }
    let mut copy = DataExpr::default();
    replace_at(specification, rng.random_range(0..count), |expression| {
        copy = expression.clone();
        expression
    });
    replace_at(specification, rng.random_range(0..count), |_| copy);
}

/// Calls `function` on every subexpression of the groups of `specification` with at most [MAX_SIZE] of them.
fn for_each_small_subexpression<S, F>(specification: &mut S, mut function: F)
where
    S: EmbeddedDataExpressions,
    F: FnMut(&mut DataExpr),
{
    specification.for_each_group(&mut |group| {
        let mut size = 0;
        for expression in group.iter_mut() {
            expression.transform(|_| size += 1);
        }
        if size <= MAX_SIZE {
            for expression in group {
                expression.transform(&mut function);
            }
        }
    });
}

/// The number of subexpressions that [replace_at] can replace.
fn count_subexpressions<S: EmbeddedDataExpressions>(specification: &mut S) -> usize {
    let mut count = 0;
    for_each_small_subexpression(specification, |_| count += 1);
    count
}

/// Replaces the subexpression that `position` others precede by its image under `replacement`.
fn replace_at<S, F>(specification: &mut S, position: usize, replacement: F)
where
    S: EmbeddedDataExpressions,
    F: FnOnce(DataExpr) -> DataExpr,
{
    let mut replacement = Some(replacement);
    let mut index = 0;
    for_each_small_subexpression(specification, |node| {
        if index == position
            && let Some(replacement) = replacement.take()
        {
            *node = replacement(std::mem::take(node));
        }
        index += 1;
    });
}

/// An expression without a type, that has `expression` as a subexpression if possible.
fn random_ill_typed_expression<R: Rng>(rng: &mut R, expression: DataExpr) -> DataExpr {
    let boolean = || DataExprKind::Bool(true).into();
    match rng.random_range(0..8) {
        0 => DataExpr::id("undeclared"),
        // There is no overload of `if` for two arguments.
        1 => DataExpr::standard(StandardFunction::If, vec![boolean(), expression]),
        2 => DataExpr::binary(DataExprBinaryOp::Conj, expression, DataExpr::number(1)),
        3 => DataExpr::binary(DataExprBinaryOp::Add, expression, boolean()),
        4 => DataExprKind::List(vec![boolean(), DataExpr::number(1), expression]).into(),
        5 => DataExpr::apply(boolean(), vec![expression]),
        6 => DataExprKind::Lambda {
            variables: vec![declare(
                "v",
                SortExpressionKind::Reference("Undeclared".to_string()).into(),
            )],
            body: Box::new(expression),
        }
        .into(),
        _ => DataExprKind::Quantifier {
            op: Quantifier::Forall,
            variables: vec![declare("v", SortExpressionKind::Simple(Sort::Nat).into())],
            body: Box::new(DataExpr::number(1)),
        }
        .into(),
    }
}
