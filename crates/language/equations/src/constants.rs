use std::collections::HashMap;

use log::info;
use merc_aterm::ATerm;
use merc_aterm::ApplyContext;
use merc_aterm::apply_with;
use merc_aterm::storage::THREAD_TERM_POOL;
use merc_data::DataApplication;
use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_data::is_closed;
use merc_data::is_data_application;
use merc_enumerate::FreshVariableGenerator;
use merc_sabre::RewriteEngine;
use merc_sabre::utilities::VecSubstitution;

use crate::EquationIndex;
use crate::ParameterisedSystem;

/// Replaces every maximal closed application in the right-hand sides of `system` by a variable, so
/// that it is rewritten once instead of every time that a right-hand side is evaluated. Returns the
/// substitution that maps these variables to the normal forms of the applications. The initial
/// instantiation is left as it is, and so are the applications inside a binder or where clause of a
/// data expression.
///
/// The variables occur free in the result, which therefore only has a meaning together with the
/// substitution.
///
/// # Preconditions
///
/// - `names` contains the name of every variable that occurs in `system`, free or bound.
/// - `rewriter` supports every closed data expression of `system`, and terminates on it. A closed
///   expression is also rewritten when evaluating `system` never reaches it.
///
/// # Postconditions
///
/// - The variables of the substitution are distinct, and their names are not in `names`.
/// - The values of the substitution are closed and in normal form.
/// - [restore_constants] gives `system` again, with these closed applications in normal form.
pub fn replace_constants_by_variables<S, R, I>(system: &mut S, names: I, rewriter: &mut R) -> VecSubstitution
where
    S: ParameterisedSystem,
    R: RewriteEngine,
    I: IntoIterator<Item = String>,
{
    let mut replacer = ConstantReplacer {
        rewriter,
        generator: FreshVariableGenerator::new("@rewr_var", names),
        substitutions: HashMap::new(),
        assignments: VecSubstitution::default(),
        replaced: HashMap::new(),
    };
    for equation in 0..system.num_equations() {
        system.map_data(EquationIndex::new(equation), &mut |_, expression| {
            replacer.replace(expression)
        });
    }

    info!("Replaced {} constant(s) by variables", replacer.assignments.len());
    replacer.assignments
}

/// Replaces the variables of `sigma` in the right-hand sides of `system` by their values, which is
/// the inverse of [replace_constants_by_variables].
///
/// # Preconditions
///
/// - The values of `sigma` are closed, so no binder captures a variable in them.
/// - No parameter of `system` and no binder in it binds a variable of `sigma`.
pub fn restore_constants<S: ParameterisedSystem>(system: &mut S, sigma: &VecSubstitution) {
    if sigma.is_empty() {
        return;
    }

    // Since no variable of `sigma` is bound or captured, it can be replaced in every term.
    let values: HashMap<ATerm, ATerm> = sigma
        .iter()
        .map(|(variable, value)| (variable.clone().into(), value.clone().into()))
        .collect();
    let mut context = ApplyContext::new();
    for equation in 0..system.num_equations() {
        system.map_data(EquationIndex::new(equation), &mut |_, expression| {
            THREAD_TERM_POOL
                .with(|tp| {
                    apply_with(&mut context, tp, &expression.clone().into(), &|_, term| {
                        values.get(term).cloned()
                    })
                })
                .into()
        });
    }
}

/// Replaces maximal closed applications by variables.
struct ConstantReplacer<'a, R> {
    rewriter: &'a mut R,
    generator: FreshVariableGenerator,
    substitutions: HashMap<DataExpression, DataVariable>,
    assignments: VecSubstitution,
    /// The subexpressions seen so far, which the right-hand sides share.
    replaced: HashMap<DataExpression, Replaced>,
}

/// A subexpression is either closed, and replaced by a variable only when its context is open, or
/// open and replaced by the given expression.
#[derive(Clone)]
enum Replaced {
    Closed,
    Open(DataExpression),
}

impl<R: RewriteEngine> ConstantReplacer<'_, R> {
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
