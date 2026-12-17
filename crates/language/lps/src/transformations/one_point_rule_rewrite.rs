use log::info;
use merc_data::is_bool_literal;
use merc_enumerate::QuantifierKind;
use merc_enumerate::simplify_one_point;
use merc_sabre::DataRewriter;
use merc_sabre::RewriteEngine;
use merc_sabre::utilities::VecSubstitution;

use crate::ActionSummand;
use crate::LinearProcessSpecification;
use crate::transformations::map_summand::map_action_summand;

/// What [one_point_rule_rewrite] removed from an LPS.
#[derive(Clone)]
pub struct OnePointEliminations {
    /// The index that every remaining action summand had before the transformation.
    pub summand_origin: Vec<usize>,

    /// The eliminated summation variables and their values, for every action summand before the
    /// transformation. The values depend on the process parameters and the summation variables
    /// that remain in the summand, since the LPS has no global variables.
    pub eliminated: Vec<VecSubstitution>,
}

/// Eliminates summation variables whose value is determined by a conjunct `d == e` of the
/// condition, and drops the summands whose condition is false.
///
/// # Preconditions
///
/// - `lps` is well typed, and has no global variables, see
///   [instantiate_global_variables](crate::transformations::instantiate_global_variables()).
/// - `rewriter` is built from the complete data specification of `lps`, and terminates on its
///   conditions, also before the variables in them have a value.
///
/// # Postconditions
///
/// The result is strongly bisimilar to `lps`.
pub fn one_point_rule_rewrite(
    mut lps: LinearProcessSpecification,
    rewriter: &mut DataRewriter,
) -> (LinearProcessSpecification, OnePointEliminations) {
    debug_assert!(
        lps.global_variables.is_empty(),
        "The one point rule requires the global variables to be instantiated"
    );
    debug_assert_eq!(lps.check_well_typed(), Ok(()), "the LPS is not well typed");
    let mut eliminations = OnePointEliminations {
        summand_origin: Vec::new(),
        eliminated: Vec::with_capacity(lps.action_summands.len()),
    };

    lps.action_summands.retain_mut(|summand| {
        let index = eliminations.eliminated.len();
        let keep = if summand.summation_variables.is_empty() {
            eliminations.eliminated.push(VecSubstitution::default());
            true
        } else {
            eliminations.eliminated.push(rewrite_summand(summand, rewriter));
            !is_bool_literal(&summand.condition, false)
        };

        if keep {
            eliminations.summand_origin.push(index);
        }
        keep
    });

    let eliminated = eliminations.eliminated.iter().map(VecSubstitution::len).sum::<usize>();
    info!("The one point rule eliminated {eliminated} summation variable(s)");
    (lps, eliminations)
}

/// Applies the one point rule to `summand`, returning the eliminated variables and their values.
fn rewrite_summand(summand: &mut ActionSummand, rewriter: &mut DataRewriter) -> VecSubstitution {
    let mut condition = rewriter.rewrite(&summand.condition);
    let (remaining, eliminated) = simplify_one_point(
        rewriter,
        QuantifierKind::Exists,
        &summand.summation_variables,
        &mut condition,
    );

    summand.summation_variables = remaining;
    summand.condition = condition;
    if !eliminated.is_empty() {
        // The assignments, the action arguments and the time are in the scope of the summation
        // variables as well. The condition does not mention the eliminated variables anymore.
        map_action_summand(summand, |_, expression| rewriter.rewrite_with(expression, &eliminated));
    }
    eliminated
}
