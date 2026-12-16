use itertools::Itertools;
use merc_data::Mcrl2DataSpecification;
use merc_equations::replace_constants_by_variables;
use merc_equations::restore_constants;
use merc_sabre::DataRewriter;
use merc_sabre::RewriteSpecification;
use merc_sabre::RewriterKind;
use merc_sabre::utilities::VecSubstitution;
use merc_utilities::MercError;

use crate::LinearProcessSpecification;
use crate::transformations::complete_data_specification;
use crate::transformations::normalise_sorts;
use crate::transformations::one_point_rule_rewrite;
use crate::transformations::order_summand_variables::order_summand_variables;
use crate::transformations::resolve_name_clashes;
use crate::transformations::simplify;

/// How an LPS is prepared for exploration, see [TransformedLps::new].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrepareOptions {
    /// The rewrite engine that evaluates the data expressions, also during the exploration.
    pub rewriter: RewriterKind,

    /// Whether to apply the transformations that only make the exploration faster.
    ///
    /// These rewrite closed data expressions in a part of the LPS that is never reached, and
    /// conditions with variables in them. When the equations of the user do not terminate on
    /// those, the exploration only terminates without the preparation.
    pub prepare: bool,
}

impl Default for PrepareOptions {
    /// Applies all transformations, with the default rewrite engine.
    fn default() -> Self {
        PrepareOptions {
            rewriter: RewriterKind::default(),
            prepare: true,
        }
    }
}

/// An LPS in the form in which it is explored: the linear process, its complete data specification,
/// and a substitution `sigma` with the values of the constants that were replaced by variables.
///
/// The linear process on its own has no meaning, since the variables of `sigma` occur free in it.
/// [TransformedLps::to_lps] gives an ordinary LPS.
///
/// # Invariant
///
/// The linear process has no global variables, no summation variable has the name of a process
/// parameter, and its only free variables are those of `sigma`, whose values are closed and in
/// normal form.
#[derive(Clone)]
pub struct TransformedLps {
    lps: LinearProcessSpecification,
    data_specification: Mcrl2DataSpecification,
    sigma: VecSubstitution,
}

impl TransformedLps {
    /// Prepares `lps` for exploration. This always normalises its sorts, completes its data
    /// specification, and renames the summation variables that have the name of a process
    /// parameter. With [PrepareOptions::prepare] it then:
    ///
    /// 1. eliminates the summation variables whose value the condition determines, see
    ///    [one_point_rule_rewrite()];
    /// 2. removes the variables that are not used, see [simplify()];
    /// 3. puts the summation variables in the order in which they are best enumerated, see
    ///    [merc_enumerate::EnumerationPlans::order_for_enumeration];
    /// 4. replaces constants by variables, see [merc_equations::replace_constants_by_variables].
    ///
    /// # Preconditions
    ///
    /// - `lps` is well typed, see [LinearProcessSpecification::check_well_typed]. This is only
    ///   checked in debug builds.
    /// - The sort of every summation variable is non-empty.
    ///
    /// # Postconditions
    ///
    /// [TransformedLps::to_lps] is strongly bisimilar to `lps`.
    ///
    /// # Errors
    ///
    /// Fails when `lps` has global variables, see
    /// [instantiate_global_variables](crate::transformations::instantiate_global_variables()),
    /// since these would otherwise end up in the states as distinct values. It also fails when the
    /// data specification cannot be completed.
    pub fn new(lps: &LinearProcessSpecification, options: &PrepareOptions) -> Result<Self, MercError> {
        if !lps.global_variables.is_empty() {
            return Err(format!(
                "Cannot explore an LPS with global variables ({}), these must be instantiated first",
                lps.global_variables.iter().map(|variable| variable.name()).format(", ")
            )
            .into());
        }

        let mut lps = normalise_sorts(lps);
        debug_assert_eq!(lps.check_well_typed(), Ok(()), "the LPS is not well typed");
        let data_specification = complete_data_specification(&lps)?;
        if lps.has_name_clashes() {
            (lps, _) = resolve_name_clashes(lps);
        }

        let mut sigma = VecSubstitution::default();
        if options.prepare {
            let specification = RewriteSpecification::from_data_specification(&data_specification);
            let mut rewriter = DataRewriter::new(options.rewriter, &specification);

            (lps, _) = one_point_rule_rewrite(lps, &mut rewriter);
            lps = simplify(lps);
            order_summand_variables(&mut lps, &data_specification);
            let names = lps.variable_names();
            sigma = replace_constants_by_variables(&mut lps, names, &mut rewriter);
        }

        Ok(TransformedLps {
            lps,
            data_specification,
            sigma,
        })
    }

    /// The linear process, in which the variables of [TransformedLps::sigma] occur free. Its data
    /// specification is the user defined part of [TransformedLps::data_specification].
    pub fn lps(&self) -> &LinearProcessSpecification {
        &self.lps
    }

    /// The data specification including all system defined equations.
    pub fn data_specification(&self) -> &Mcrl2DataSpecification {
        &self.data_specification
    }

    /// The values of the variables that replace constants.
    pub fn sigma(&self) -> &VecSubstitution {
        &self.sigma
    }

    /// The linear process with its constants put back, in normal form. This is an ordinary LPS that
    /// can be printed, written to a file and explored.
    pub fn to_lps(&self) -> LinearProcessSpecification {
        let mut lps = self.lps.clone();
        restore_constants(&mut lps, &self.sigma);
        lps
    }
}
