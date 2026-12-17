use merc_data::Mcrl2DataSpecification;
use merc_data::RepresentativeGenerator;
use merc_equations::instantiate_global_variables;
use merc_equations::replace_constants_by_variables;
use merc_equations::restore_constants;
use merc_sabre::BoundRewriter;
use merc_sabre::InnerRewriter;
use merc_sabre::InnermostContext;
use merc_sabre::InnermostRewriter;
use merc_sabre::RewriteSpecification;
use merc_sabre::utilities::VecSubstitution;
use merc_utilities::MercError;

use crate::IndexedPbes;
use crate::Pbes;
use crate::one_point_rule_rewrite;
use crate::quantifiers_inside;
use crate::simplify_pbes;
use crate::transformations::order_quantified_variables::order_quantified_variables;

/// A transformation that [TransformedPbes::new] can apply.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PbesTransformation {
    /// Replaces the global variables by values of their sorts, see
    /// [merc_equations::instantiate_global_variables]. The solution of the PBES must not depend on
    /// these values.
    InstantiateGlobalVariables,

    /// Absorbs the Boolean constants and removes the quantified variables that do not occur, see
    /// [simplify_pbes].
    Simplify,

    /// Moves the quantifiers inwards, see [quantifiers_inside]. The one-point rule finds the most
    /// after this.
    QuantifiersInside,

    /// Eliminates the quantified variables whose value a data operand determines, see
    /// [one_point_rule_rewrite].
    OnePointRuleRewrite,

    /// Puts the variables of every quantifier in the order in which they are best enumerated, see
    /// [merc_enumerate::EnumerationPlans::order_for_enumeration].
    OrderQuantifiedVariables,

    /// Replaces constants by variables, so that these are only rewritten once, see
    /// [merc_equations::replace_constants_by_variables]. The result is only meaningful together with
    /// [TransformedPbes::sigma], so this must be the last transformation.
    ReplaceConstantsByVariables,
}

/// The usual transformations before exploring a PBES explicitly, in the order in which they are
/// applied. Quantifiers are not moved, since that changes the formulas more.
pub const EXPLICIT_PBES_PREPROCESSING: &[PbesTransformation] = &[
    PbesTransformation::InstantiateGlobalVariables,
    PbesTransformation::Simplify,
    PbesTransformation::OnePointRuleRewrite,
    PbesTransformation::OrderQuantifiedVariables,
    PbesTransformation::ReplaceConstantsByVariables,
];

/// A transformation that has been applied, with the information that it produced.
#[derive(Clone)]
pub enum AppliedPbesTransformation {
    /// See [PbesTransformation::InstantiateGlobalVariables].
    InstantiateGlobalVariables {
        /// The value that was chosen for every global variable.
        assignments: VecSubstitution,
    },
    /// See [PbesTransformation::Simplify].
    Simplify,
    /// See [PbesTransformation::QuantifiersInside].
    QuantifiersInside,
    /// See [PbesTransformation::OnePointRuleRewrite].
    OnePointRuleRewrite,
    /// See [PbesTransformation::OrderQuantifiedVariables].
    OrderQuantifiedVariables,
    /// See [PbesTransformation::ReplaceConstantsByVariables]. The values of the variables that it
    /// introduced are [TransformedPbes::sigma].
    ReplaceConstantsByVariables,
}

impl AppliedPbesTransformation {
    /// The transformation that was applied.
    pub fn kind(&self) -> PbesTransformation {
        match self {
            Self::InstantiateGlobalVariables { .. } => PbesTransformation::InstantiateGlobalVariables,
            Self::Simplify => PbesTransformation::Simplify,
            Self::QuantifiersInside => PbesTransformation::QuantifiersInside,
            Self::OnePointRuleRewrite => PbesTransformation::OnePointRuleRewrite,
            Self::OrderQuantifiedVariables => PbesTransformation::OrderQuantifiedVariables,
            Self::ReplaceConstantsByVariables => PbesTransformation::ReplaceConstantsByVariables,
        }
    }
}

/// How a PBES is prepared for exploration, see [TransformedPbes::new].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrepareOptions {
    /// The transformations to apply, in this order, see [EXPLICIT_PBES_PREPROCESSING] for the usual
    /// ones.
    ///
    /// Some of these rewrite closed data expressions in a part of the PBES that is never reached,
    /// or the guards of quantifiers with variables in them. When the equations of the user do not
    /// terminate on those, the exploration only terminates without these transformations.
    pub transformations: Vec<PbesTransformation>,
}

impl Default for PrepareOptions {
    /// Applies [EXPLICIT_PBES_PREPROCESSING].
    fn default() -> Self {
        PrepareOptions {
            transformations: EXPLICIT_PBES_PREPROCESSING.to_vec(),
        }
    }
}

/// A PBES in the form in which it is explored: the equations, their complete data specification, a
/// substitution `sigma` with the values of the constants that were replaced by variables, and a
/// record of the transformations that were applied.
///
/// The equations on their own have no meaning, since the variables of `sigma` occur free in them.
/// [TransformedPbes::to_pbes] gives an ordinary PBES.
///
/// # Invariant
///
/// The PBES has no global variables, and the only free variables of its equations are those of
/// `sigma`, whose values are closed and in normal form. The initial instantiation is closed.
#[derive(Clone)]
pub struct TransformedPbes {
    pbes: IndexedPbes,
    data_specification: Mcrl2DataSpecification,
    sigma: VecSubstitution,
    transformations: Vec<AppliedPbesTransformation>,
}

impl TransformedPbes {
    /// Prepares `pbes` for exploration. This always normalises its sorts and completes its
    /// data specification. It then applies [PrepareOptions::transformations] one by one, and records
    /// them.
    ///
    /// # Preconditions
    ///
    /// - `pbes` is well typed, see [Pbes::check_well_typed], once its sorts are normalised.
    ///   This is only checked in debug builds, as far as it is not mentioned below.
    /// - The sort of every quantified variable is non-empty.
    /// - The solution of `pbes` does not depend on the values of its global variables.
    ///
    /// # Postconditions
    ///
    /// [TransformedPbes::to_pbes] has the same solution as `pbes`.
    ///
    /// # Errors
    ///
    /// Fails when:
    ///
    /// - two equations define the same propositional variable, or an instantiation does not match an
    ///   equation, see [IndexedPbes::new];
    /// - the data specification cannot be completed;
    /// - a global variable has a sort without a representative, or the result has global variables;
    /// - a transformation comes after [PbesTransformation::ReplaceConstantsByVariables].
    pub fn new(pbes: &Pbes, options: &PrepareOptions) -> Result<Self, MercError> {
        let pbes = IndexedPbes::new(pbes.normalise_sorts())?;
        debug_assert_eq!(pbes.pbes().check_well_typed(), Ok(()), "the PBES is not well typed");
        let data_specification = pbes.pbes().complete_data_specification()?;

        let mut result = TransformedPbes {
            pbes,
            data_specification,
            sigma: VecSubstitution::default(),
            transformations: Vec::with_capacity(options.transformations.len()),
        };
        let mut rewriter = None;
        for &transformation in &options.transformations {
            result.transform(transformation, &mut rewriter)?;
        }

        if let Some(variable) = result.pbes().global_variables.first() {
            return Err(format!("The global variable {variable} must be instantiated before the exploration").into());
        }
        Ok(result)
    }

    /// Applies `transformation` and records it. The first transformation that rewrites builds the
    /// `rewriter`, and the later ones use it again.
    fn transform(
        &mut self,
        transformation: PbesTransformation,
        rewriter: &mut Option<(InnermostRewriter, InnermostContext)>,
    ) -> Result<(), MercError> {
        if let Some(AppliedPbesTransformation::ReplaceConstantsByVariables) = self.transformations.last() {
            return Err(
                format!("Cannot apply {transformation:?} after the constants are replaced by variables").into(),
            );
        }

        let data_specification = &self.data_specification;
        let applied = match transformation {
            PbesTransformation::InstantiateGlobalVariables => {
                let mut generator = RepresentativeGenerator::new(data_specification);
                let assignments = instantiate_global_variables(&mut self.pbes, |sort| generator.representative(sort))?;
                AppliedPbesTransformation::InstantiateGlobalVariables { assignments }
            }
            PbesTransformation::Simplify => {
                self.pbes = IndexedPbes::new(simplify_pbes(self.pbes.pbes()))?;
                AppliedPbesTransformation::Simplify
            }
            PbesTransformation::QuantifiersInside => {
                self.pbes = IndexedPbes::new(quantifiers_inside(self.pbes.pbes()))?;
                AppliedPbesTransformation::QuantifiersInside
            }
            PbesTransformation::OnePointRuleRewrite => {
                self.pbes = IndexedPbes::new(one_point_rule_rewrite(
                    self.pbes.pbes(),
                    &mut cached(rewriter, data_specification),
                ))?;
                AppliedPbesTransformation::OnePointRuleRewrite
            }
            PbesTransformation::OrderQuantifiedVariables => {
                self.pbes = IndexedPbes::new(order_quantified_variables(self.pbes.pbes(), data_specification))?;
                AppliedPbesTransformation::OrderQuantifiedVariables
            }
            PbesTransformation::ReplaceConstantsByVariables => {
                let names = self.pbes.pbes().variable_names();
                self.sigma =
                    replace_constants_by_variables(&mut self.pbes, names, &mut cached(rewriter, data_specification));
                AppliedPbesTransformation::ReplaceConstantsByVariables
            }
        };
        self.transformations.push(applied);
        Ok(())
    }

    /// The transformations that were applied, in order, with the information that they produced.
    pub fn transformations(&self) -> &[AppliedPbesTransformation] {
        &self.transformations
    }

    /// The PBES, in which the variables of [TransformedPbes::sigma] occur free. Its data
    /// specification is the one of the input with its sorts normalised, not
    /// [TransformedPbes::data_specification].
    pub fn pbes(&self) -> &Pbes {
        self.pbes.pbes()
    }

    /// The data specification including all system defined equations.
    pub fn data_specification(&self) -> &Mcrl2DataSpecification {
        &self.data_specification
    }

    /// The values of the variables that replace constants.
    pub fn sigma(&self) -> &VecSubstitution {
        &self.sigma
    }

    /// The PBES with its constants put back, in normal form. This is an ordinary PBES that can be
    /// printed, written to a file and explored.
    pub fn to_pbes(&self) -> Pbes {
        let mut pbes = self.pbes.clone();
        restore_constants(&mut pbes, &self.sigma);
        pbes.into_pbes()
    }
}

/// The rewriter in `cache` with its context, which are built for `data_specification` when there are none yet.
fn cached<'a>(
    cache: &'a mut Option<(InnermostRewriter, InnermostContext)>,
    data_specification: &Mcrl2DataSpecification,
) -> BoundRewriter<'a, InnermostRewriter> {
    let (rewriter, context) = cache.get_or_insert_with(|| {
        let specification = RewriteSpecification::from_data_specification(data_specification);
        let rewriter = InnermostRewriter::new(&specification);
        let context = rewriter.create_context();
        (rewriter, context)
    });
    BoundRewriter::new(rewriter, context)
}
