use merc_data::Mcrl2DataSpecification;
use merc_enumerate::EnumerationPlans;

use crate::LinearProcessSpecification;

/// Puts the summation variables of every action summand of `lps` in the order in which they are
/// best enumerated, see [EnumerationPlans::order_for_enumeration].
///
/// # Preconditions
///
/// `data_specification` is the complete data specification of `lps`.
pub(super) fn order_summand_variables(
    lps: &mut LinearProcessSpecification,
    data_specification: &Mcrl2DataSpecification,
) {
    let plans = EnumerationPlans::build(data_specification);
    for summand in &mut lps.action_summands {
        plans.order_for_enumeration(&mut summand.summation_variables);
    }
}
