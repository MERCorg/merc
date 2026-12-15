use log::info;
use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_data::is_bool_literal;
use merc_data::is_closed;
use merc_sabre::RewriteEngine;
use merc_sabre::utilities::Shadowed;
use merc_sabre::utilities::VecSubstitution;

use crate::EquationIndex;
use crate::ParameterIndex;
use crate::ParameterisedSystem;
use crate::Visitor;

/// What is known about the value of a parameter in the reachable instantiations.
#[derive(Clone, PartialEq, Eq)]
enum Value {
    /// No reachable instantiation of its equation has been found.
    Unreached,
    /// Every reachable instantiation found so far gives it this closed value, in normal form.
    Constant(DataExpression),
    /// Two instantiations give it different values, or one gives it a value that is not closed.
    Varying,
}

impl Value {
    /// The least upper bound of `self` and `Constant(value)`, or `Varying` for `None`; returns
    /// true iff `self` changed.
    fn join(&mut self, value: Option<DataExpression>) -> bool {
        let joined = match (&*self, value) {
            (Value::Varying, _) => return false,
            (_, None) => Value::Varying,
            (Value::Unreached, Some(value)) => Value::Constant(value),
            (Value::Constant(current), Some(value)) if *current == value => return false,
            (Value::Constant(_), Some(_)) => Value::Varying,
        };
        *self = joined;
        true
    }
}

/// Replaces the parameters that have the same closed value in every reachable instantiation of
/// their equation by that value, and removes them. Returns the eliminated
/// parameters of every equation with their values.
///
/// The values are propagated from the initial instantiation along the instantiations whose
/// guards are not `false` once the constants of their equation are substituted, which is a
/// least fixpoint in which every parameter goes from unreached to one value to varying. Values
/// are compared after rewriting by `rewriter`, so a parameter may be kept although it is
/// constant, but never removed when it is not. The parameters of an equation that is never
/// reached are kept.
///
/// A variable bound inside a right-hand side shadows a parameter that is the same variable, so
/// the value of the parameter is not substituted in its scope. A guard is evaluated in the scope
/// of all binders on the path to its instantiation, so a guard outside a binder that shadows a
/// parameter keeps that parameter, which can only keep the instantiation enabled.
///
/// # Preconditions
///
/// - `rewriter` is built from a data specification that contains the sorts and functions of
///   `system`.
/// - `rewriter` supports every data expression of `system`.
///
/// # Postconditions
///
/// The system has the same solution or behaviour as before, for every valuation of the global
/// variables.
pub fn eliminate_constant_parameters<S: ParameterisedSystem, R: RewriteEngine>(
    system: &mut S,
    rewriter: &mut R,
) -> Vec<VecSubstitution> {
    // Initially no equation is reached.
    let equations = || (0..system.num_equations()).map(EquationIndex::new);
    let mut values: Vec<Vec<Value>> = equations()
        .map(|equation| vec![Value::Unreached; system.parameters(equation).len()])
        .collect();
    let mut reached = vec![false; system.num_equations()];
    let mut queued = vec![false; system.num_equations()];

    // The initial instantiation reaches its equation, with the values of its arguments.
    let (initial, arguments) = system.initial();
    for (value, argument) in values[initial].iter_mut().zip(arguments) {
        value.join(is_closed(argument).then(|| rewriter.rewrite(argument)));
    }
    reached[initial] = true;
    queued[initial] = true;

    // Propagate the values along the instantiations until nothing changes. An equation is visited
    // when it is first reached and whenever the value of one of its parameters changes; one
    // without parameters, or whose parameters all vary, is otherwise never visited.
    let mut pending = vec![initial];
    while let Some(equation) = pending.pop() {
        queued[equation] = false;
        let sigma = constants(system.parameters(equation), &values[equation]);
        let mut propagation = Propagation {
            rewriter: &mut *rewriter,
            sigma: &sigma,
            equation,
            values: &values[equation],
            targets: Vec::new(),
            joins: Vec::new(),
        };
        system.visit(equation, &mut propagation);

        let Propagation { targets, joins, .. } = propagation;
        let mut changed = Vec::new();
        for target in targets {
            if !reached[target] {
                reached[target] = true;
                changed.push(target);
            }
        }
        for Join { parameter, value } in joins {
            if values[parameter.equation][parameter.position].join(value) {
                changed.push(parameter.equation);
            }
        }
        for target in changed {
            if !queued[target] {
                queued[target] = true;
                pending.push(target);
            }
        }
    }

    // Substitute the constants in the right-hand side of their equation.
    let eliminated: Vec<VecSubstitution> = equations()
        .map(|equation| constants(system.parameters(equation), &values[equation]))
        .collect();
    for (equation, sigma) in eliminated.iter().enumerate() {
        if !sigma.is_empty() {
            system.map_data(EquationIndex::new(equation), &mut |bound, expression| {
                rewriter.rewrite_with(expression, &Shadowed::new(sigma, bound))
            });
        }
    }

    // Remove them, with their arguments.
    system.retain_parameters(|parameter, _| {
        !matches!(values[parameter.equation][parameter.position], Value::Constant(_))
    });

    info!(
        "Constant elimination removed {} parameter(s)",
        eliminated.iter().map(VecSubstitution::len).sum::<usize>()
    );
    eliminated
}

/// The parameters whose value is constant, mapped to these values.
fn constants(parameters: &[DataVariable], values: &[Value]) -> VecSubstitution {
    parameters
        .iter()
        .zip(values)
        .filter_map(|(parameter, value)| match value {
            Value::Constant(value) => Some((parameter.clone(), value.clone())),
            Value::Unreached | Value::Varying => None,
        })
        .collect()
}

/// Computes the values that the instantiations of one equation give, under the constants `sigma`
/// of that equation.
struct Propagation<'a, R> {
    rewriter: &'a mut R,
    sigma: &'a VecSubstitution,
    /// The equation whose right-hand side is visited.
    equation: EquationIndex,
    /// The values of the parameters of the equation, for the arguments that keep them.
    values: &'a [Value],
    /// The targets of the instantiations whose guards are not `false`.
    targets: Vec<EquationIndex>,
    /// The arguments of these instantiations.
    joins: Vec<Join>,
}

/// An instantiation gives `parameter` this value, or one that is not constant for `None`.
struct Join {
    parameter: ParameterIndex,
    value: Option<DataExpression>,
}

impl<R: RewriteEngine> Visitor for Propagation<'_, R> {
    fn observe(&mut self, _expression: &DataExpression) {}

    fn instantiation(
        &mut self,
        guards: &[DataExpression],
        bound: &[DataVariable],
        target: EquationIndex,
        arguments: &[Option<DataExpression>],
    ) {
        debug_assert!(
            target == self.equation || arguments.iter().all(Option::is_some),
            "an argument that keeps a value only occurs in an instantiation of the equation itself"
        );

        let sigma = Shadowed::new(self.sigma, bound);
        let disabled = guards
            .iter()
            .any(|guard| is_bool_literal(&self.rewriter.rewrite_with(guard, &sigma), false));
        if disabled {
            return;
        }

        self.targets.push(target);

        for (position, argument) in arguments.iter().enumerate() {
            let value = match argument {
                // A value with a variable, also a bound one, differs between instantiations.
                Some(argument) => {
                    let value = self.rewriter.rewrite_with(argument, &sigma);
                    is_closed(&value).then_some(value)
                }
                // The parameter keeps its value, which is only constant if it is constant here.
                None => match &self.values[position] {
                    Value::Constant(value) => Some(value.clone()),
                    Value::Unreached | Value::Varying => None,
                },
            };
            self.joins.push(Join {
                parameter: ParameterIndex {
                    equation: target,
                    position,
                },
                value,
            });
        }
    }
}
