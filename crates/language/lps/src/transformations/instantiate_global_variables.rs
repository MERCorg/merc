use merc_data::Mcrl2DataSpecification;
use merc_data::RepresentativeGenerator;
use merc_sabre::utilities::VecSubstitution;
use merc_utilities::MercError;

use crate::LinearProcessSpecification;

/// Replaces every global variable by a representative of its sort, returning the value that was
/// chosen for every variable. This is [merc_equations::instantiate_global_variables] with a
/// representative of its sort in `data_specification`, so a global variable that a process
/// parameter or summation variable shadows is not replaced in its scope.
///
/// # Preconditions
///
/// `lps` is global variable insensitive: every two valuations of its global variables give strongly
/// bisimilar behaviour, see [merc_equations::ParameterisedSystem]. This is not checked.
///
/// `lps` is well typed, which is only checked in debug builds.
///
/// # Postconditions
///
/// The result has no global variables, and is strongly bisimilar to `lps` for every valuation of
/// its global variables.
///
/// # Errors
///
/// Fails when a global variable has a sort without a representative.
pub fn instantiate_global_variables(
    mut lps: LinearProcessSpecification,
    data_specification: &Mcrl2DataSpecification,
) -> Result<(LinearProcessSpecification, VecSubstitution), MercError> {
    debug_assert_eq!(lps.check_well_typed(), Ok(()), "the LPS is not well typed");
    let mut generator = RepresentativeGenerator::new(data_specification);
    let sigma = merc_equations::instantiate_global_variables(&mut lps, |sort| generator.representative(sort))?;
    Ok((lps, sigma))
}
