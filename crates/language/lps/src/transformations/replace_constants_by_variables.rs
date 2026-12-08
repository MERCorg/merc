use std::collections::HashMap;

use merc_data::DataApplication;
use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_data::is_closed;
use merc_data::is_data_application;
use merc_enumerate::FreshVariableGenerator;
use merc_sabre::DataRewriter;
use merc_sabre::RewriteEngine;
use merc_sabre::utilities::VecSubstitution;

use crate::LinearProcessSpecification;
use crate::transformations::map_summand::map_action_summand;
use crate::transformations::map_summand::map_deadlock_summand;

/// Replaces every maximal closed application in the summands by a variable that does not occur in
/// `lps` yet, returning the normal forms of these variables.
pub fn replace_constants_by_variables(
    mut lps: LinearProcessSpecification,
    rewriter: &mut DataRewriter,
) -> (LinearProcessSpecification, VecSubstitution) {
    let mut replacer = ConstantReplacer {
        rewriter,
        generator: FreshVariableGenerator::new("@rewr_var", lps.variable_names()),
        substitutions: HashMap::new(),
        assignments: VecSubstitution::default(),
        replaced: HashMap::new(),
    };

    for summand in &mut lps.action_summands {
        map_action_summand(summand, |_, expression| replacer.replace(expression));
    }
    for summand in &mut lps.deadlock_summands {
        map_deadlock_summand(summand, |_, expression| replacer.replace(expression));
    }

    let assignments = replacer.assignments;
    (lps, assignments)
}

/// Replaces maximal closed applications by variables.
struct ConstantReplacer<'a> {
    rewriter: &'a mut DataRewriter,
    generator: FreshVariableGenerator,
    substitutions: HashMap<DataExpression, DataVariable>,
    assignments: VecSubstitution,
    /// The subexpressions seen so far, which the summands share.
    replaced: HashMap<DataExpression, Replaced>,
}

/// A subexpression is either closed, and replaced by a variable only when its context is open, or
/// open and replaced by the given expression.
#[derive(Clone)]
enum Replaced {
    Closed,
    Open(DataExpression),
}

impl ConstantReplacer<'_> {
    /// Replaces the maximal closed applications in `expression`, which are those whose
    /// enclosing application is open. The head of an application is kept as it is.
    fn replace(&mut self, expression: &DataExpression) -> DataExpression {
        // Post-order, with the subexpressions that have been seen before skipped, so that the work
        // is linear in the number of distinct subexpressions.
        let mut stack = vec![(expression.clone(), false)];
        while let Some((expr, arguments_done)) = stack.pop() {
            if self.replaced.contains_key(&expr) {
                continue;
            }

            if !is_data_application(&expr) {
                let replaced = if is_closed(&expr) {
                    Replaced::Closed
                } else {
                    Replaced::Open(expr.clone())
                };
                self.replaced.insert(expr, replaced);
                continue;
            }

            let head = expr.data_head().protect();
            let arguments: Vec<DataExpression> = expr.data_arguments().map(|argument| argument.protect()).collect();
            if !arguments_done {
                stack.push((expr.clone(), true));
                // Reversed, so that the arguments are replaced from left to right.
                for subexpression in arguments.into_iter().rev().chain([head]) {
                    if !self.replaced.contains_key(&subexpression) {
                        stack.push((subexpression, false));
                    }
                }
                continue;
            }

            let closed = std::iter::once(&head)
                .chain(&arguments)
                .all(|subexpression| matches!(self.replaced[subexpression], Replaced::Closed));
            let replaced = if closed {
                Replaced::Closed
            } else {
                let arguments: Vec<DataExpression> =
                    arguments.iter().map(|argument| self.replacement(argument)).collect();
                Replaced::Open(DataApplication::with_args(&head, &arguments).into())
            };
            self.replaced.insert(expr, replaced);
        }

        self.replacement(expression)
    }

    /// The replacement of `expression`, whose subexpressions have all been seen, in an open
    /// context: a closed application becomes a variable for its normal form.
    fn replacement(&mut self, expression: &DataExpression) -> DataExpression {
        match &self.replaced[expression] {
            Replaced::Open(replacement) => replacement.clone(),
            Replaced::Closed if !is_data_application(expression) => expression.clone(),
            Replaced::Closed => {
                if let Some(variable) = self.substitutions.get(expression) {
                    return variable.clone().into();
                }
                let variable = self.generator.generate(expression.data_sort().copy());
                let value = self.rewriter.rewrite(expression);
                self.substitutions.insert(expression.clone(), variable.clone());
                self.assignments.push(variable.clone(), value);
                variable.into()
            }
        }
    }
}
