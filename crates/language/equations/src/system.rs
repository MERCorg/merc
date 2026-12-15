use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_utilities::TagIndex;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct EquationTag;

/// The index of an equation of a [ParameterisedSystem].
pub type EquationIndex = TagIndex<usize, EquationTag>;

/// A parameter of a [ParameterisedSystem]: the one at `position` of `equation`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ParameterIndex {
    pub equation: EquationIndex,
    pub position: usize,
}

/// A system of equations `X_i(d_i) = φ_i` over data parameters, such as an LPS (one equation,
/// whose summands instantiate it) or a PBES, as far as the transformations of its parameters are
/// concerned.
///
/// An equation is presented by [ParameterisedSystem::visit] as the data expressions that it
/// observes, such as the arguments of an action or the `val(e)` of a PBES, and the
/// instantiations `X_j(e)` that it contains, each with the guards and the bound variables on its
/// path.
///
/// # Global variables
///
/// The meaning of a system, which is the behaviour of an LPS up to strong bisimilarity or the
/// solution of the initial instantiation of a PBES, is relative to a valuation of its
/// [global variables](ParameterisedSystem::global_variables). A system is *global variable
/// insensitive* if its meaning is the same for every valuation. This is property (Refl) of
/// Stramaglia, Keiren and Neele, "Unfolding state variables improves model checking performance",
/// Theoretical Computer Science 1038, 115181 (2025). It is undecidable in general, so a
/// transformation that needs it states it as a precondition, which the user has to uphold.
pub trait ParameterisedSystem {
    /// The number of equations.
    fn num_equations(&self) -> usize;

    /// The parameters of `equation`.
    fn parameters(&self, equation: EquationIndex) -> &[DataVariable];

    /// The equation that the initial instantiation instantiates, and its arguments.
    fn initial(&self) -> (EquationIndex, &[DataExpression]);

    /// The global variables, which may occur free in every equation and in the initial
    /// instantiation.
    fn global_variables(&self) -> &[DataVariable];

    /// Removes the global variables for which `keep` is false.
    ///
    /// # Postconditions
    ///
    /// `keep` is called exactly once for every global variable, in order.
    fn retain_global_variables<F: FnMut(&DataVariable) -> bool>(&mut self, keep: F);

    /// Replaces every argument of the initial instantiation by its image under `f`.
    fn map_initial<F: FnMut(&DataExpression) -> DataExpression>(&mut self, f: &mut F);

    /// Calls `visitor` for every data expression that the right-hand side of `equation` observes
    /// and for every instantiation in it.
    fn visit<V: Visitor>(&self, equation: EquationIndex, visitor: &mut V);

    /// Replaces every data expression `e` of the right-hand side of `equation`, observed, guard or
    /// argument, by `f(bound, e)`, where `bound` holds the variables that binders of the
    /// right-hand side, such as summation variables and quantifiers, bind at the position of `e`.
    /// The parameters of `equation` are not in `bound`; a variable in `bound` shadows a parameter
    /// or global variable with the same name.
    ///
    /// # Preconditions
    ///
    /// `f` is a function of `bound` and `e`: it gives the same result whenever it is given the
    /// same arguments. An implementation may call it once per occurrence of `e`, or reuse one
    /// result for occurrences with the same `bound` and `e`, since right-hand sides are maximally
    /// shared and calling it per occurrence can take time exponential in their size.
    fn map_data<F>(&mut self, equation: EquationIndex, f: &mut F)
    where
        F: FnMut(&[DataVariable], &DataExpression) -> DataExpression;

    /// Removes the parameters for which `keep` is false, from their declaration, from every
    /// instantiation of their equation and from the initial instantiation.
    ///
    /// # Postconditions
    ///
    /// `keep` is called exactly once for every parameter, by equation and then by position.
    fn retain_parameters<F: FnMut(ParameterIndex, &DataVariable) -> bool>(&mut self, keep: F);
}

/// Receives the parts of a right-hand side, see [ParameterisedSystem::visit].
pub trait Visitor {
    /// A data expression whose value the solution or the behaviour depends on.
    fn observe(&mut self, expression: &DataExpression);

    /// An instantiation of `target`, reached when all `guards` hold, inside binders of `bound`.
    ///
    /// There is one argument for every parameter of `target`. It is `None` for a parameter that
    /// keeps its value, such as one that an LPS summand does not assign, which only occurs when
    /// `target` is the visited equation itself.
    fn instantiation(
        &mut self,
        guards: &[DataExpression],
        bound: &[DataVariable],
        target: EquationIndex,
        arguments: &[Option<DataExpression>],
    );
}
