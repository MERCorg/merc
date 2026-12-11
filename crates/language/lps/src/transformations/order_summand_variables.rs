use merc_data::Mcrl2DataSpecification;
use merc_enumerate::EnumerationPlans;

use crate::LinearProcessSpecification;

/// Puts the summation variables of enumerated sorts with the most elements first, followed by
/// those of other finite sorts, followed by the rest, see [EnumerationPlans::order_for_enumeration].
pub fn order_summand_variables(
    mut lps: LinearProcessSpecification,
    data_specification: &Mcrl2DataSpecification,
) -> LinearProcessSpecification {
    let plans = EnumerationPlans::build(data_specification);
    for summand in &mut lps.action_summands {
        plans.order_for_enumeration(&mut summand.summation_variables);
    }
    lps
}
