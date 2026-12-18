use itertools::Itertools;
use merc_data::DataVariable;
use merc_equations::replace_constants_by_variables;
use merc_equations::restore_constants;
use merc_rewriter::InnerDataRewriter;
use merc_sabre::BoundRewriter;
use merc_sabre::InnerRewriter;
use merc_sabre::utilities::VecSubstitution;
use merc_utilities::MercError;

use crate::LinearProcessSpecification;
use crate::transformations::OnePointEliminations;
use crate::transformations::cluster_summands;
use crate::transformations::eliminate_constant_parameters;
use crate::transformations::instantiate_global_variables;
use crate::transformations::one_point_rule_rewrite;
use crate::transformations::order_summand_variables::order_summand_variables;
use crate::transformations::remove_duplicate_summands;
use crate::transformations::remove_unreachable_summands;
use crate::transformations::remove_unused_parameters;
use crate::transformations::resolve_name_clashes;
use crate::transformations::rewrite_conditions;
use crate::transformations::simplify;

/// A transformation that [TransformedLps::new] can apply.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "clap", derive(clap::ValueEnum))]
pub enum LpsTransformation {
    /// Replaces the global variables by values of their sorts, see
    /// [instantiate_global_variables()]. The behaviour of the LPS must not depend on these values.
    InstantiateGlobalVariables,

    /// Eliminates the summation variables whose value the condition determines, see
    /// [one_point_rule_rewrite()]. Requires that there are no global variables.
    OnePointRuleRewrite,

    /// Removes the summation variables and global variables that are not used, see [simplify()].
    Simplify,

    /// Removes the process parameters that keep their initial value, see
    /// [eliminate_constant_parameters()].
    EliminateConstantParameters,

    /// Removes the process parameters that do not influence the behaviour, see
    /// [remove_unused_parameters()].
    RemoveUnusedParameters,

    /// Puts the summation variables in the order in which they are best enumerated, see
    /// [merc_enumerate::EnumerationPlans::order_for_enumeration].
    OrderSummandVariables,

    /// Replaces constants by variables, so that these are only rewritten once, see
    /// [merc_equations::replace_constants_by_variables]. The result is only meaningful together with
    /// [TransformedLps::sigma], so this must be the last transformation.
    ReplaceConstantsByVariables,

    /// Rewrites every condition and removes the summands whose condition is false, see
    /// [rewrite_conditions()].
    RewriteConditions,

    /// Merges the summands with the same action labels into one, with Boolean selectors, see
    /// [cluster_summands()].
    ClusterSummands,

    /// Removes the summands that are syntactically equal to an earlier one, see
    /// [remove_duplicate_summands()].
    RemoveDuplicateSummands,

    /// Removes the summands that require control values that cannot occur together, by a static
    /// pairwise analysis, see [remove_unreachable_summands()].
    RemoveUnreachableSummands,
}

/// The usual transformations before exploring an LPS explicitly, in the order in which they are
/// applied.
pub const EXPLICIT_LPS_PREPROCESSING: &[LpsTransformation] = &[
    LpsTransformation::InstantiateGlobalVariables,
    LpsTransformation::OnePointRuleRewrite,
    LpsTransformation::Simplify,
    LpsTransformation::OrderSummandVariables,
    LpsTransformation::ReplaceConstantsByVariables,
];

/// The usual transformations before exploring an LPS symbolically, in the order in which they are
/// applied.
pub const SYMBOLIC_LPS_PREPROCESSING: &[LpsTransformation] = EXPLICIT_LPS_PREPROCESSING;

/// A transformation that has been applied, with the information that it produced.
#[derive(Clone)]
pub enum AppliedLpsTransformation {
    /// See [LpsTransformation::InstantiateGlobalVariables].
    InstantiateGlobalVariables {
        /// The value that was chosen for every global variable.
        assignments: VecSubstitution,
    },
    /// See [LpsTransformation::OnePointRuleRewrite].
    OnePointRuleRewrite(OnePointEliminations),
    /// See [LpsTransformation::Simplify].
    Simplify,
    /// See [LpsTransformation::EliminateConstantParameters].
    EliminateConstantParameters {
        /// The eliminated process parameters and their values.
        assignments: VecSubstitution,
    },
    /// See [LpsTransformation::RemoveUnusedParameters].
    RemoveUnusedParameters {
        /// The removed process parameters.
        removed: Vec<DataVariable>,
    },
    /// See [LpsTransformation::OrderSummandVariables].
    OrderSummandVariables,
    /// See [LpsTransformation::ReplaceConstantsByVariables]. The values of the variables that it
    /// introduced are [TransformedLps::sigma].
    ReplaceConstantsByVariables,
    /// See [LpsTransformation::RewriteConditions].
    RewriteConditions,
    /// See [LpsTransformation::ClusterSummands].
    ClusterSummands {
        /// For every action summand, the indices of the action summands before the
        /// transformation that it merges.
        groups: Vec<Vec<usize>>,
    },
    /// See [LpsTransformation::RemoveDuplicateSummands].
    RemoveDuplicateSummands {
        /// The index that every remaining action summand had before the transformation.
        summand_origin: Vec<usize>,
    },
    /// See [LpsTransformation::RemoveUnreachableSummands].
    RemoveUnreachableSummands {
        /// The index that every remaining action summand had before the transformation.
        summand_origin: Vec<usize>,
    },
}

impl AppliedLpsTransformation {
    /// The transformation that was applied.
    pub fn kind(&self) -> LpsTransformation {
        match self {
            Self::InstantiateGlobalVariables { .. } => LpsTransformation::InstantiateGlobalVariables,
            Self::OnePointRuleRewrite(_) => LpsTransformation::OnePointRuleRewrite,
            Self::Simplify => LpsTransformation::Simplify,
            Self::EliminateConstantParameters { .. } => LpsTransformation::EliminateConstantParameters,
            Self::RemoveUnusedParameters { .. } => LpsTransformation::RemoveUnusedParameters,
            Self::OrderSummandVariables => LpsTransformation::OrderSummandVariables,
            Self::ReplaceConstantsByVariables => LpsTransformation::ReplaceConstantsByVariables,
            Self::RewriteConditions => LpsTransformation::RewriteConditions,
            Self::ClusterSummands { .. } => LpsTransformation::ClusterSummands,
            Self::RemoveDuplicateSummands { .. } => LpsTransformation::RemoveDuplicateSummands,
            Self::RemoveUnreachableSummands { .. } => LpsTransformation::RemoveUnreachableSummands,
        }
    }
}

/// An LPS in the form in which it is explored: the linear process, a substitution `sigma` with the
/// values of the constants that were replaced by variables, and a record of the transformations that
/// were applied.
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
    sigma: VecSubstitution,
    renamings: Vec<Vec<(DataVariable, DataVariable)>>,
    transformations: Vec<AppliedLpsTransformation>,
}

impl TransformedLps {
    /// Prepares `lps` for exploration. This always renames the
    /// summation variables that have the name of a process parameter. It then applies
    /// `transformations` one by one, and records them, see [EXPLICIT_LPS_PREPROCESSING] and
    /// [SYMBOLIC_LPS_PREPROCESSING] for the usual ones.
    ///
    /// Some transformations use `rewriter` on closed data expressions in a part of the LPS that is
    /// never reached, or on conditions with variables in them. When the equations of the user do not
    /// terminate on those, the exploration only terminates without these transformations.
    ///
    /// # Preconditions
    ///
    /// - `lps` is well typed, see [LinearProcessSpecification::check_well_typed]. This is only
    ///   checked in debug builds.
    /// - The sorts of `lps` are normalised and its data specification is complete, see
    ///   [LinearProcessSpecification].
    /// - `rewriter` was built from the data specification of `lps`.
    /// - The sort of every summation variable is non-empty.
    /// - The behaviour of `lps` does not depend on the values of its global variables.
    ///
    /// # Postconditions
    ///
    /// [TransformedLps::to_lps] is strongly bisimilar to `lps`.
    ///
    /// # Errors
    ///
    /// Fails when:
    ///
    /// - a global variable has a sort without a representative;
    /// - the result has global variables, since these would otherwise end up in the states as
    ///   distinct values;
    /// - a transformation comes after [LpsTransformation::ReplaceConstantsByVariables], or
    ///   [LpsTransformation::OnePointRuleRewrite] is applied to an LPS with global variables.
    pub fn new(
        lps: &LinearProcessSpecification,
        rewriter: &InnerDataRewriter,
        transformations: &[LpsTransformation],
    ) -> Result<Self, MercError> {
        debug_assert_eq!(lps.check_well_typed(), Ok(()), "the LPS is not well typed");
        let (lps, renamings) = resolve_name_clashes(lps.clone());

        let mut result = TransformedLps {
            lps,
            sigma: VecSubstitution::default(),
            renamings,
            transformations: Vec::with_capacity(transformations.len()),
        };
        let mut context = rewriter.create_context();
        let mut rewriter = BoundRewriter::new(rewriter, &mut context);
        for &transformation in transformations {
            result = result.transform(transformation, &mut rewriter)?;
        }

        result.check_no_global_variables("the exploration")?;
        Ok(result)
    }

    /// Applies `transformation` and records it.
    fn transform(
        self,
        transformation: LpsTransformation,
        rewriter: &mut BoundRewriter<'_, InnerDataRewriter>,
    ) -> Result<Self, MercError> {
        if let Some(AppliedLpsTransformation::ReplaceConstantsByVariables) = self.transformations.last() {
            return Err(
                format!("Cannot apply {transformation:?} after the constants are replaced by variables").into(),
            );
        }
        if transformation == LpsTransformation::OnePointRuleRewrite {
            self.check_no_global_variables("the one-point rule")?;
        }

        let TransformedLps {
            mut lps,
            mut sigma,
            renamings,
            mut transformations,
        } = self;
        let applied = match transformation {
            LpsTransformation::InstantiateGlobalVariables => {
                let assignments;
                (lps, assignments) = instantiate_global_variables(lps)?;
                AppliedLpsTransformation::InstantiateGlobalVariables { assignments }
            }
            LpsTransformation::OnePointRuleRewrite => {
                let eliminations;
                (lps, eliminations) = one_point_rule_rewrite(lps, rewriter);
                AppliedLpsTransformation::OnePointRuleRewrite(eliminations)
            }
            LpsTransformation::Simplify => {
                lps = simplify(lps);
                AppliedLpsTransformation::Simplify
            }
            LpsTransformation::EliminateConstantParameters => {
                let assignments;
                (lps, assignments) = eliminate_constant_parameters(lps, rewriter);
                AppliedLpsTransformation::EliminateConstantParameters { assignments }
            }
            LpsTransformation::RemoveUnusedParameters => {
                let removed;
                (lps, removed) = remove_unused_parameters(lps);
                AppliedLpsTransformation::RemoveUnusedParameters { removed }
            }
            LpsTransformation::OrderSummandVariables => {
                order_summand_variables(&mut lps);
                AppliedLpsTransformation::OrderSummandVariables
            }
            LpsTransformation::ReplaceConstantsByVariables => {
                let names = lps.variable_names();
                sigma = replace_constants_by_variables(&mut lps, names, rewriter);
                AppliedLpsTransformation::ReplaceConstantsByVariables
            }
            LpsTransformation::RewriteConditions => {
                lps = rewrite_conditions(lps, rewriter);
                AppliedLpsTransformation::RewriteConditions
            }
            LpsTransformation::ClusterSummands => {
                let groups;
                (lps, groups) = cluster_summands(lps);
                AppliedLpsTransformation::ClusterSummands { groups }
            }
            LpsTransformation::RemoveDuplicateSummands => {
                let summand_origin;
                (lps, summand_origin) = remove_duplicate_summands(lps);
                AppliedLpsTransformation::RemoveDuplicateSummands { summand_origin }
            }
            LpsTransformation::RemoveUnreachableSummands => {
                let summand_origin;
                (lps, summand_origin) = remove_unreachable_summands(lps, rewriter);
                AppliedLpsTransformation::RemoveUnreachableSummands { summand_origin }
            }
        };

        transformations.push(applied);
        Ok(TransformedLps {
            lps,
            sigma,
            renamings,
            transformations,
        })
    }

    /// Fails when the linear process has global variables, which `user` does not support.
    fn check_no_global_variables(&self, user: &str) -> Result<(), MercError> {
        if self.lps.global_variables.is_empty() {
            return Ok(());
        }
        Err(format!(
            "The global variables ({}) must be instantiated before {user}",
            self.lps
                .global_variables
                .iter()
                .map(|variable| variable.name())
                .format(", ")
        )
        .into())
    }

    /// The transformations that were applied, in order, with the information that they produced.
    pub fn transformations(&self) -> &[AppliedLpsTransformation] {
        &self.transformations
    }

    /// The `(new, old)` pairs of the summation variables that were renamed since they had the name
    /// of a process parameter, for every action summand of the input.
    pub fn renamings(&self) -> &[Vec<(DataVariable, DataVariable)>] {
        &self.renamings
    }

    /// The linear process, in which the variables of [TransformedLps::sigma] occur free. Its data
    /// specification is the one of the input.
    pub fn lps(&self) -> &LinearProcessSpecification {
        &self.lps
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
