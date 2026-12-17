use merc_data::DataExpression;
use merc_data::Mcrl2DataSpecification;
use merc_utilities::MercError;

use crate::LinearProcessSpecification;

/// Returns the data specification of `lps` extended with the system defined sorts, constructors,
/// mappings and equations, from which a rewriter can be built. An LPS that is read has such a data
/// specification already; this is for making one for an LPS that is built in memory. This is
/// [merc_lowering::complete_data_specification] with the data expressions and action label sorts
/// of `lps` as its context.
///
/// # Preconditions
///
/// - The sorts of `lps` are normalised, see
///   [normalise_sorts](crate::transformations::normalise_sorts()); otherwise the user defined part
///   and the generated part use different symbols for the same operation.
///
/// # Errors
///
/// See [merc_lowering::complete_data_specification].
pub fn complete_data_specification(lps: &LinearProcessSpecification) -> Result<Mcrl2DataSpecification, MercError> {
    let label_sorts = lps.action_labels.iter().flat_map(|label| label.sorts.iter().cloned());
    merc_lowering::complete_data_specification(&lps.data_specification, process_expressions(lps), label_sorts)
}

/// The data expressions of `lps` outside its data specification: its declared variables and the
/// expressions in its process.
fn process_expressions(lps: &LinearProcessSpecification) -> Vec<DataExpression> {
    let variables = lps
        .global_variables
        .iter()
        .chain(&lps.process_parameters)
        .chain(
            lps.action_summands
                .iter()
                .flat_map(|summand| &summand.summation_variables),
        )
        .chain(
            lps.deadlock_summands
                .iter()
                .flat_map(|summand| &summand.summation_variables),
        );
    let mut expressions: Vec<DataExpression> = variables.cloned().map(DataExpression::from).collect();
    expressions.extend(lps.initial_state.iter().cloned());
    for summand in &lps.action_summands {
        expressions.push(summand.condition.clone());
        expressions.extend(summand.action.time.iter().cloned());
        expressions.extend(summand.next_state.iter().flatten().cloned());
        for action in &summand.action.actions {
            expressions.extend(action.arguments.iter().cloned());
        }
    }
    for summand in &lps.deadlock_summands {
        expressions.push(summand.condition.clone());
        expressions.extend(summand.time.iter().cloned());
    }
    expressions
}
