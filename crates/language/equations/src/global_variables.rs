use ahash::AHashSet;
use log::debug;
use log::info;
use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_data::SortExpression;
use merc_data::free_variables;
use merc_sabre::utilities::Shadowed;
use merc_sabre::utilities::VecSubstitution;
use merc_sabre::utilities::apply_substitution;
use merc_utilities::MercError;

use crate::EquationIndex;
use crate::ParameterisedSystem;
use crate::Visitor;

/// Removes the global variables of `system` that do not occur free in any equation or in the
/// initial instantiation, and returns them.
///
/// # Postconditions
///
/// The system has the same solution or behaviour as before, for every valuation of the global
/// variables.
pub fn remove_unused_global_variables<S: ParameterisedSystem>(system: &mut S) -> Vec<DataVariable> {
    let mut occurring = Occurring::default();
    for equation in 0..system.num_equations() {
        system.visit(EquationIndex::new(equation), &mut occurring);
    }
    for argument in system.initial().1 {
        occurring.variables.extend(free_variables(argument));
    }

    let mut removed = Vec::new();
    system.retain_global_variables(|variable| {
        let occurs = occurring.variables.contains(variable);
        if !occurs {
            removed.push(variable.clone());
        }
        occurs
    });
    removed
}

/// Replaces every free occurrence of a global variable of `system` by the value that
/// `representative` gives for its sort, and returns the chosen values. An occurrence in the scope
/// of a parameter or bound variable with the same name is not free, and is kept.
///
/// # Preconditions
///
/// `system` is global variable insensitive, see [ParameterisedSystem]. This is not checked. The
/// result is otherwise still the instance of `system` for the returned values, but says nothing
/// about its other instances.
///
/// # Postconditions
///
/// The result has no global variables, and the same solution or behaviour as `system` for every
/// valuation of its global variables.
///
/// # Errors
///
/// Fails when `representative` has no value for the sort of a global variable.
pub fn instantiate_global_variables<S, F>(system: &mut S, mut representative: F) -> Result<VecSubstitution, MercError>
where
    S: ParameterisedSystem,
    F: FnMut(&SortExpression) -> Option<DataExpression>,
{
    let variables = system.global_variables().to_vec();
    if variables.is_empty() {
        return Ok(VecSubstitution::default());
    }

    let values = variables
        .iter()
        .map(|variable| {
            representative(&variable.sort().protect()).ok_or_else(|| {
                MercError::from(format!(
                    "Could not instantiate global variable {}: its sort has no representative",
                    variable.name()
                ))
            })
        })
        .collect::<Result<Vec<_>, _>>()?;

    for (variable, value) in variables.iter().zip(&values) {
        debug!("Instantiating global variable {} with {value}", variable.name());
    }
    let sigma: VecSubstitution = variables.into_iter().zip(values).collect();

    for equation in 0..system.num_equations() {
        let equation = EquationIndex::new(equation);
        let parameters = system.parameters(equation).to_vec();
        let in_equation = Shadowed::new(&sigma, &parameters);
        system.map_data(equation, &mut |bound, expression| {
            apply_substitution(expression, &Shadowed::new(&in_equation, bound))
        });
    }
    system.map_initial(&mut |expression| apply_substitution(expression, &sigma));
    system.retain_global_variables(|_| false);

    info!("Instantiated {} global variable(s)", sigma.len());
    Ok(sigma)
}

/// Collects the free variables of every data expression of a right-hand side.
#[derive(Default)]
struct Occurring {
    variables: AHashSet<DataVariable>,
}

impl Visitor for Occurring {
    fn observe(&mut self, expression: &DataExpression) {
        self.variables.extend(free_variables(expression));
    }

    fn instantiation(
        &mut self,
        guards: &[DataExpression],
        _bound: &[DataVariable],
        _target: EquationIndex,
        arguments: &[Option<DataExpression>],
    ) {
        for guard in guards {
            self.variables.extend(free_variables(guard));
        }
        for argument in arguments.iter().flatten() {
            self.variables.extend(free_variables(argument));
        }
    }
}
