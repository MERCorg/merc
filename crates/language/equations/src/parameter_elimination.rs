use ahash::AHashSet;
use ahash::HashMap;
use ahash::HashMapExt;
use log::info;
use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_data::free_variables;

use crate::EquationIndex;
use crate::ParameterIndex;
use crate::ParameterisedSystem;
use crate::Visitor;

/// Removes the parameters that the solution or the behaviour of `system` does not depend on.
/// Returns the removed parameters of every equation.
///
/// Parameter `j` of equation `X` is used when it occurs free in an observed data expression or a
/// guard of the right-hand side of `X`, or in the argument at position `k` of an instantiation of
/// `Y` in it whose parameter `k` is used. An argument that keeps the value of parameter `k` of
/// the equation itself makes parameter `k` depend on itself. The used parameters are the least
/// such set, and the others are removed, with their arguments.
///
/// A bound variable with the name and sort of a parameter is the same variable for
/// [free_variables], so its occurrences make that parameter used. That only keeps a parameter.
///
/// # Postconditions
///
/// The system has the same solution or behaviour as before, for every valuation of the global
/// variables.
pub fn remove_unused_parameters<S: ParameterisedSystem>(system: &mut S) -> Vec<Vec<DataVariable>> {
    let mut used: AHashSet<ParameterIndex> = AHashSet::new();
    // For every parameter, the parameters that its arguments read, which are used when it is.
    let mut dependencies: HashMap<ParameterIndex, Vec<ParameterIndex>> = HashMap::new();

    // Collect the parameters that occur in an observed expression or a guard, and the
    // dependencies of every parameter.
    for equation in (0..system.num_equations()).map(EquationIndex::new) {
        let mut collector = Collector::default();
        system.visit(equation, &mut collector);

        let parameters = || {
            let variables = system.parameters(equation).iter().enumerate();
            variables.map(|(position, variable)| (ParameterIndex { equation, position }, variable))
        };
        used.extend(
            parameters()
                .filter(|(_, variable)| collector.observed.contains(*variable))
                .map(|(parameter, _)| parameter),
        );
        for (target, read) in collector.arguments {
            let sources = dependencies.entry(target).or_default();
            match read {
                Read::Variables(variables) => sources.extend(
                    parameters()
                        .filter(|(_, variable)| variables.contains(*variable))
                        .map(|(parameter, _)| parameter),
                ),
                Read::Unchanged => sources.push(ParameterIndex {
                    equation,
                    position: target.position,
                }),
            }
        }
    }

    // Compute the least set that is closed under the dependencies, with a work list of the
    // parameters that became used.
    let mut pending: Vec<ParameterIndex> = used.iter().copied().collect();
    while let Some(parameter) = pending.pop() {
        for &source in dependencies.get(&parameter).into_iter().flatten() {
            if used.insert(source) {
                pending.push(source);
            }
        }
    }

    // Remove the other parameters, with their arguments.
    let mut removed = vec![Vec::new(); system.num_equations()];
    system.retain_parameters(|parameter, variable| {
        let keep = used.contains(&parameter);
        if !keep {
            removed[parameter.equation].push(variable.clone());
        }
        keep
    });

    info!(
        "Parameter elimination removed {} parameter(s)",
        removed.iter().map(Vec::len).sum::<usize>()
    );
    removed
}

/// What the argument at one position of an instantiation reads.
enum Read {
    /// The free variables of the argument.
    Variables(AHashSet<DataVariable>),
    /// The parameter at the same position keeps its value.
    Unchanged,
}

/// Collects the free variables of the observed expressions and guards, and what every argument
/// reads, with the parameter that it is the argument for.
#[derive(Default)]
struct Collector {
    observed: AHashSet<DataVariable>,
    arguments: Vec<(ParameterIndex, Read)>,
}

impl Visitor for Collector {
    fn observe(&mut self, expression: &DataExpression) {
        self.observed.extend(free_variables(expression));
    }

    fn instantiation(
        &mut self,
        guards: &[DataExpression],
        _bound: &[DataVariable],
        target: EquationIndex,
        arguments: &[Option<DataExpression>],
    ) {
        for guard in guards {
            self.observed.extend(free_variables(guard));
        }
        for (position, argument) in arguments.iter().enumerate() {
            let read = match argument {
                Some(argument) => Read::Variables(free_variables(argument).into_iter().collect()),
                None => Read::Unchanged,
            };
            let parameter = ParameterIndex {
                equation: target,
                position,
            };
            self.arguments.push((parameter, read));
        }
    }
}
