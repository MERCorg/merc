use std::collections::HashMap;

use merc_aterm::ATermStringRef;
use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_data::RepresentativeGenerator;
use merc_utilities::FreshNameGenerator;
use merc_utilities::MercError;

use crate::PropositionalVariable;
use crate::PropositionalVariableInstantiation;
use crate::SrfEquation;
use crate::SrfPbes;
use crate::SrfSummand;
use crate::replace_instantiations;
use crate::transformations::rename_shadowing::ShadowRenamer;

/// Gives all equations of `pbes` the same parameters: those of all equations together, where
/// parameters with the same name and sort are the same one.
///
/// An instantiation passes a parameter that the equation of its variable did not have on unchanged. If
/// `reset` is true, it gets a fixed value of its sort instead, so that instantiations that only differ
/// in these parameters become equal. The initial instantiation always gets the fixed values.
///
/// This is `unify_parameters` of mCRL2, except that the variables of the summands are renamed before
/// the parameters are added, so that they cannot capture one.
///
/// # Preconditions
///
/// `pbes` was made by [pbes_to_srf](crate::pbes_to_srf) or [pbes_to_pre_srf](crate::pbes_to_pre_srf).
///
/// # Postconditions
///
/// - All equations have the same parameters, in the same order.
/// - The equations have the same names, order, fixpoint symbols and kinds, and their summands the
///   same order.
/// - An instantiation has the solution that it had in `pbes` with only the parameters that its
///   equation had there, whatever the values of the others. In particular, the initial
///   instantiation has the same solution.
/// - No quantified variable, and no variable of a summand, has the name of a parameter.
///
/// A parameter that has the name of one of an earlier equation, but another sort, is renamed.
///
/// # Errors
///
/// Fails when a fixed value is needed for a sort without a representative, see
/// [RepresentativeGenerator].
///
/// # Panics
///
/// Panics when a variable must be renamed in a data expression with a binder, see
/// [merc_sabre::utilities::apply_substitution].
pub fn unify_parameters(pbes: &SrfPbes, reset: bool) -> Result<SrfPbes, MercError> {
    let joined = pbes.to_pbes();
    let parameters = UnifiedParameters::new(pbes, FreshNameGenerator::new(joined.variable_names()));

    // The arguments that are added, by the index of the parameter.
    let mut generator = RepresentativeGenerator::new(&pbes.data_specification);
    let mut representative = |parameter: &DataVariable| -> Result<DataExpression, MercError> {
        generator
            .representative(&parameter.sort().protect())
            .ok_or_else(|| format!("The sort of the parameter {parameter} has no representative").into())
    };
    let own = parameters.own(&pbes.initial_state.name());
    let initial_added = parameters
        .all
        .iter()
        .enumerate()
        .map(|(index, parameter)| {
            if own.iter().any(|(_, own)| *own == index) {
                // This one is not added, so its sort does not need a representative.
                Ok(parameter.clone().into())
            } else {
                representative(parameter)
            }
        })
        .collect::<Result<Vec<_>, MercError>>()?;
    let added = if reset {
        parameters.all.iter().map(representative).collect::<Result<_, _>>()?
    } else {
        parameters
            .all
            .iter()
            .cloned()
            .map(DataExpression::from)
            .collect::<Vec<_>>()
    };

    let renamer = ShadowRenamer::new(&joined);
    let mut renamed = HashMap::new();
    let mut extended = HashMap::new();
    let mut unify_equation = |equation: &SrfEquation| {
        let scope = renamer.enter_renamed(parameters.renaming(equation));
        let summands = equation
            .summands
            .iter()
            .map(|summand| {
                // Nothing in this scope has the name of a parameter afterwards, so the parameters that
                // are added are not captured.
                let scope = renamer.enter(scope, summand.parameters.clone());
                let condition = renamer.rename_formula(&summand.condition, scope, &mut renamed);
                let arguments: Vec<DataExpression> = summand
                    .variable
                    .arguments()
                    .iter()
                    .map(|argument| renamer.rename(scope, &argument))
                    .collect();
                SrfSummand::new(
                    renamer.new_variables(scope),
                    // Only the conditions of pre-SRF contain instantiations.
                    replace_instantiations(&condition.copy(), &mut extended, |instantiation| {
                        let arguments = instantiation.arguments().iter().collect();
                        Some(parameters.instantiate(&instantiation.name(), arguments, &added).into())
                    }),
                    parameters.instantiate(&summand.variable.name(), arguments, &added),
                )
            })
            .collect();
        SrfEquation::new(
            equation.symbol,
            PropositionalVariable::new(equation.variable.name().value(), &parameters.all),
            summands,
            equation.conjunctive,
        )
    };

    let result = SrfPbes::new(
        pbes.data_specification.clone(),
        pbes.global_variables.clone(),
        pbes.equations.iter().map(&mut unify_equation).collect(),
        unify_equation(&pbes.false_equation),
        unify_equation(&pbes.true_equation),
        parameters.instantiate(
            &pbes.initial_state.name(),
            pbes.initial_state.arguments().iter().collect(),
            &initial_added,
        ),
    );
    debug_assert_eq!(
        result.to_pbes().check_well_typed(),
        Ok(()),
        "the result is not well typed"
    );
    Ok(result)
}

/// The parameters that [unify_parameters] gives to every equation.
struct UnifiedParameters {
    all: Vec<DataVariable>,
    /// For every equation, by its name, the parameters that it had, each with its index in `all`.
    own: HashMap<String, Vec<(DataVariable, usize)>>,
}

impl UnifiedParameters {
    /// The parameters for `pbes`, where `names` generates names that do not occur in it.
    fn new(pbes: &SrfPbes, mut names: FreshNameGenerator) -> Self {
        let mut all: Vec<DataVariable> = Vec::new();
        let mut indices: HashMap<DataVariable, usize> = HashMap::new();
        let mut own = HashMap::new();
        for equation in pbes.equations() {
            let mut parameters = Vec::new();
            for parameter in equation.variable.parameters().iter() {
                let index = *indices.entry(parameter.clone()).or_insert_with(|| {
                    // The parameters are distinct, so this one has the same name and another sort.
                    let is_taken = all.iter().any(|other| other.name() == parameter.name());
                    all.push(if is_taken {
                        let name = names.generate(parameter.name());
                        DataVariable::with_sort(name.as_str(), parameter.sort())
                    } else {
                        parameter.clone()
                    });
                    all.len() - 1
                });
                parameters.push((parameter, index));
            }
            own.insert(equation.variable.name().value().to_string(), parameters);
        }
        UnifiedParameters { all, own }
    }

    /// The parameters that the equation for `name` had.
    fn own(&self, name: &ATermStringRef<'_>) -> &[(DataVariable, usize)] {
        self.own
            .get(name.value())
            .expect("the conversion to SRF checks that every instantiation has an equation")
    }

    /// The new parameters of `equation`, each with the name that it has in the right-hand side.
    fn renaming(&self, equation: &SrfEquation) -> Vec<(DataVariable, DataVariable)> {
        let mut renaming: Vec<(DataVariable, DataVariable)> = self
            .all
            .iter()
            .map(|parameter| (parameter.clone(), parameter.clone()))
            .collect();
        for (parameter, index) in self.own(&equation.variable.name()) {
            renaming[*index].0 = parameter.clone();
        }
        renaming
    }

    /// The instantiation of `name` with the given `arguments` for the parameters that its equation had,
    /// and those of `added` for the others.
    fn instantiate(
        &self,
        name: &ATermStringRef<'_>,
        arguments: Vec<DataExpression>,
        added: &[DataExpression],
    ) -> PropositionalVariableInstantiation {
        let mut result = added.to_vec();
        for ((_, index), argument) in self.own(name).iter().zip(arguments) {
            result[*index] = argument;
        }
        PropositionalVariableInstantiation::with_name(&name.protect(), &result)
    }
}
