use merc_data::RepresentativeGenerator;
use merc_equations::instantiate_global_variables;
use merc_sabre::InnermostRewriter;
use merc_sabre::RewriteSpecification;
use merc_utilities::MercError;

use crate::IndexedPbes;
use crate::Pbes;
use crate::one_point_rule_rewrite;
use crate::order_quantified_variables;
use crate::quantifiers_inside;
use crate::simplify_pbes;

/// Prepares `pbes` for exploration with [PbesExplorer](crate::PbesExplorer): completes its data
/// specification, instantiates the global variables, and rewrites the quantifiers such that
/// enumerating their variables takes as little work as possible.
///
/// This applies, in this order, [instantiate_global_variables], [simplify_pbes],
/// [quantifiers_inside], [one_point_rule_rewrite] and [order_quantified_variables]. The one-point rule
/// only considers the data operands directly in the body of a quantifier, so it comes after the
/// quantifiers have been moved.
///
/// # Preconditions
///
/// - The solution of `pbes` does not depend on the values of its global variables.
/// - The sorts of `pbes` are normalised, see [Pbes::complete_data_specification].
/// - Every sort of a quantified variable is non-empty, see [simplify_pbes].
///
/// # Postconditions
///
/// The result has the same solution as `pbes`, a complete data specification, and no global
/// variables.
///
/// # Errors
///
/// Fails when the data specification cannot be completed, when `pbes` is not well formed (see
/// [IndexedPbes::new]), or when the sort of a global variable has no representative.
pub fn preprocess(mut pbes: Pbes) -> Result<Pbes, MercError> {
    pbes.data_specification = pbes.complete_data_specification()?;

    let mut representatives = RepresentativeGenerator::new(&pbes.data_specification);
    let mut system = IndexedPbes::new(pbes.clone())?;
    instantiate_global_variables(&mut system, |sort| representatives.representative(sort))?;

    let pbes = quantifiers_inside(&simplify_pbes(&system.into_pbes()));
    let mut rewriter = InnermostRewriter::new(&RewriteSpecification::from_data_specification(&pbes.data_specification));
    Ok(order_quantified_variables(&one_point_rule_rewrite(
        &pbes,
        &mut rewriter,
    )))
}
