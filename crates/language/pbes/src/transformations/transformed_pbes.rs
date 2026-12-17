use merc_data::Mcrl2DataSpecification;
use merc_equations::replace_constants_by_variables;
use merc_equations::restore_constants;
use merc_sabre::ContextRewriter;
use merc_sabre::InnermostRewriter;
use merc_sabre::RewriteSpecification;
use merc_sabre::utilities::VecSubstitution;
use merc_utilities::MercError;

use crate::IndexedPbes;
use crate::Pbes;
use crate::one_point_rule_rewrite;
use crate::simplify_pbes;
use crate::transformations::order_quantified_variables::order_quantified_variables;

/// How a PBES is prepared for exploration, see [TransformedPbes::new].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrepareOptions {
    /// Whether to apply the transformations that only make the exploration faster.
    ///
    /// These rewrite closed data expressions in a part of the PBES that is never reached, and the
    /// guards of quantifiers with variables in them. When the equations of the user do not
    /// terminate on those, the exploration only terminates without the preparation.
    pub prepare: bool,
}

impl Default for PrepareOptions {
    /// Applies all transformations.
    fn default() -> Self {
        PrepareOptions { prepare: true }
    }
}

/// A PBES in the form in which it is explored: the equations, their complete data specification, and
/// a substitution `sigma` with the values of the constants that were replaced by variables.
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
}

impl TransformedPbes {
    /// Prepares `pbes` for exploration. This always completes its data specification. With
    /// [PrepareOptions::prepare] it then:
    ///
    /// 1. absorbs the Boolean constants and removes the quantified variables that do not occur, see
    ///    [simplify_pbes];
    /// 2. eliminates the quantified variables whose value a data operand determines, see
    ///    [one_point_rule_rewrite];
    /// 3. puts the variables of every quantifier in the order in which they are best enumerated, see
    ///    [merc_enumerate::EnumerationPlans::order_for_enumeration];
    /// 4. replaces constants by variables, see [merc_equations::replace_constants_by_variables].
    ///
    /// Quantifiers are not moved, see [quantifiers_inside](crate::quantifiers_inside) for that. The
    /// second step finds the most when that is applied first.
    ///
    /// # Preconditions
    ///
    /// - `pbes` is well typed, see [Pbes::check_well_typed], and its sorts are normalised. This is
    ///   only checked in debug builds, as far as it is not mentioned below.
    /// - The sort of every quantified variable is non-empty.
    ///
    /// # Postconditions
    ///
    /// [TransformedPbes::to_pbes] has the same solution as `pbes`.
    ///
    /// # Errors
    ///
    /// Fails when:
    ///
    /// - `pbes` has global variables, see [merc_equations::instantiate_global_variables];
    /// - two equations define the same propositional variable, or an instantiation does not match an
    ///   equation, see [IndexedPbes::new];
    /// - the data specification cannot be completed.
    pub fn new(pbes: &Pbes, options: &PrepareOptions) -> Result<Self, MercError> {
        if let Some(variable) = pbes.global_variables.first() {
            return Err(format!("The global variable {variable} must be instantiated before the exploration").into());
        }
        let mut pbes = IndexedPbes::new(pbes.clone())?.into_pbes();
        debug_assert_eq!(pbes.check_well_typed(), Ok(()), "the PBES is not well typed");
        debug_assert_eq!(
            pbes.unnormalised_sort(),
            None,
            "the sorts of the PBES are not normalised"
        );
        let data_specification = pbes.complete_data_specification()?;

        if !options.prepare {
            return Ok(TransformedPbes {
                pbes: IndexedPbes::new(pbes)?,
                data_specification,
                sigma: VecSubstitution::default(),
            });
        }

        let specification = RewriteSpecification::from_data_specification(&data_specification);
        let mut rewriter = ContextRewriter::new(InnermostRewriter::new(&specification));
        pbes = simplify_pbes(&pbes);
        pbes = one_point_rule_rewrite(&pbes, &mut rewriter);
        pbes = order_quantified_variables(&pbes, &data_specification);

        let names = pbes.variable_names();
        let mut pbes = IndexedPbes::new(pbes)?;
        let sigma = replace_constants_by_variables(&mut pbes, names, &mut rewriter);
        Ok(TransformedPbes {
            pbes,
            data_specification,
            sigma,
        })
    }

    /// The PBES, in which the variables of [TransformedPbes::sigma] occur free. Its data
    /// specification is the one of the input, not [TransformedPbes::data_specification].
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
