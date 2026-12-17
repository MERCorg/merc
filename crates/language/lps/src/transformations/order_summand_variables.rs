use merc_enumerate::EnumerationPlans;

use crate::LinearProcessSpecification;

/// Puts the summation variables of every action summand of `lps` in the order in which they are
/// best enumerated, see [EnumerationPlans::order_for_enumeration].
pub(super) fn order_summand_variables(lps: &mut LinearProcessSpecification) {
    let plans = EnumerationPlans::build(&lps.data_specification);
    for summand in &mut lps.action_summands {
        plans.order_for_enumeration(&mut summand.summation_variables);
    }
}
