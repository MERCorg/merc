use std::cell::RefCell;
use std::collections::HashMap;

use ahash::AHashSet;
use merc_data::DataExpression;
use merc_data::DataVariable;
use merc_sabre::utilities::VecSubstitution;
use merc_sabre::utilities::apply_substitution;
use merc_utilities::ScopeIndex;
use merc_utilities::Scopes;

use crate::Pbes;
use crate::PbesExpression;
use crate::PbesFold;
use crate::PbesKind;
use crate::PropositionalVariableInstantiation;
use crate::fold_pbes_expr_in_context;

/// Renames the quantified variables of `pbes` that have the name of a variable that is already in
/// scope. Nothing else changes; in particular data expressions are not rewritten, and the variables that
/// they bind themselves keep their names.
///
/// # Preconditions
///
/// `pbes` is well typed, see [Pbes::check_well_typed]. This is only checked in debug builds.
///
/// # Postconditions
///
/// The result has the same solution as `pbes`, and satisfies [Pbes::check_no_shadowing].
pub fn rename_shadowing_variables(pbes: &Pbes) -> Pbes {
    debug_assert_eq!(pbes.check_well_typed(), Ok(()), "the PBES is not well typed");
    let renamer = ShadowRenamer::new(pbes);

    let mut cache = HashMap::new();
    let mut result = pbes.clone();
    for equation in &mut result.equations {
        let scope = renamer.enter_parameters(equation.variable.parameters().to_vec());
        equation.formula = renamer.rename_formula(&equation.formula, scope, &mut cache);
    }

    debug_assert_eq!(
        result.check_no_shadowing(),
        Ok(()),
        "a variable still shadows another one"
    );
    result
}

/// The variables that a binder declares, in order, each with its new name.
pub(super) type Renaming = Vec<(DataVariable, DataVariable)>;

/// Chooses the new names of the variables of a PBES, and keeps track of those in scope.
pub(super) struct ShadowRenamer<'a> {
    /// The names of all variables in the PBES, which are not used as a fresh name.
    names: AHashSet<String>,
    global_variables: &'a [DataVariable],
    /// The scopes of the equations and quantifiers. Borrowed only within a method.
    scopes: RefCell<Scopes<Renaming>>,
}

impl<'a> ShadowRenamer<'a> {
    pub(super) fn new(pbes: &'a Pbes) -> Self {
        ShadowRenamer {
            names: pbes.variable_names(),
            global_variables: &pbes.global_variables,
            scopes: RefCell::new(Scopes::new()),
        }
    }

    /// The scope of an equation with the given `parameters`, which keep their names.
    fn enter_parameters(&self, parameters: Vec<DataVariable>) -> ScopeIndex {
        self.enter_renamed(
            parameters
                .into_iter()
                .map(|parameter| (parameter.clone(), parameter))
                .collect(),
        )
    }

    /// The scope of an equation whose parameters have new names. The names must be distinct.
    pub(super) fn enter_renamed(&self, renaming: Renaming) -> ScopeIndex {
        self.scopes.borrow_mut().enter(None, renaming)
    }

    /// The scope of a quantifier over `variables` directly inside `parent`. The same arguments always
    /// give the same scope.
    ///
    /// # Postconditions
    ///
    /// The new names of `variables` differ from each other, from the new names in `parent`, and from the
    /// names of the global variables. A variable whose own name satisfies this keeps it, and
    /// otherwise its new name is not the name of any variable in the PBES.
    pub(super) fn enter(&self, parent: ScopeIndex, variables: Vec<DataVariable>) -> ScopeIndex {
        let mut renaming = Renaming::with_capacity(variables.len());
        for variable in variables {
            let name = variable.name().to_string();
            let renamed = if self.is_taken(parent, &renaming, &name) {
                let fresh = (0..)
                    .map(|index| format!("{name}_{index}"))
                    .find(|candidate| !self.names.contains(candidate) && !self.is_taken(parent, &renaming, candidate))
                    .expect("finitely many names are used");
                DataVariable::with_sort(fresh.as_str(), variable.sort())
            } else {
                variable.clone()
            };
            renaming.push((variable, renamed));
        }
        self.scopes.borrow_mut().enter(Some(parent), renaming)
    }

    /// Whether `name` is a new name in `scope` or in `renaming`, or the name of a global variable.
    fn is_taken(&self, scope: ScopeIndex, renaming: &Renaming, name: &str) -> bool {
        let scopes = self.scopes.borrow();
        let mut in_scope = scopes.chain(Some(scope)).flatten().chain(renaming);
        in_scope.any(|(_, renamed)| renamed.name() == name)
            || self.global_variables.iter().any(|global| global.name() == name)
    }

    /// The variables that the binder of `scope` itself declares, with their new names and in order.
    pub(super) fn new_variables(&self, scope: ScopeIndex) -> Vec<DataVariable> {
        let scopes = self.scopes.borrow();
        let renaming = scopes.chain(Some(scope)).next().expect("the chain starts at the scope");
        renaming.iter().map(|(_, renamed)| renamed.clone()).collect()
    }

    /// Renames the variables of `formula`, which occurs in `scope`. The `cache` can be shared between the
    /// formulas of this renamer.
    pub(super) fn rename_formula(
        &self,
        formula: &PbesExpression,
        scope: ScopeIndex,
        cache: &mut HashMap<(PbesExpression, ScopeIndex), PbesExpression>,
    ) -> PbesExpression {
        fold_pbes_expr_in_context(
            &formula.copy(),
            scope,
            cache,
            |kind, scope| match kind {
                PbesKind::Forall(variables, _) | PbesKind::Exists(variables, _) => {
                    self.enter(scope, variables.to_vec())
                }
                _ => scope,
            },
            |expr, node, scope| match node {
                PbesFold::True | PbesFold::False => expr.protect(),
                PbesFold::Data(data) => self.rename(scope, &data.protect()).into(),
                PbesFold::Instantiation(instantiation) => {
                    let arguments: Vec<DataExpression> = instantiation
                        .arguments()
                        .iter()
                        .map(|argument| self.rename(scope, &argument))
                        .collect();
                    PropositionalVariableInstantiation::with_name(&instantiation.name().protect(), &arguments).into()
                }
                PbesFold::Not(body) => PbesExpression::not(&body),
                PbesFold::And(lhs, rhs) => PbesExpression::and(&lhs, &rhs),
                PbesFold::Or(lhs, rhs) => PbesExpression::or(&lhs, &rhs),
                PbesFold::Imp(lhs, rhs) => PbesExpression::imp(&lhs, &rhs),
                PbesFold::Forall(variables, body) => {
                    let scope = self.enter(scope, variables.to_vec());
                    PbesExpression::forall(&self.new_variables(scope), &body)
                }
                PbesFold::Exists(variables, body) => {
                    let scope = self.enter(scope, variables.to_vec());
                    PbesExpression::exists(&self.new_variables(scope), &body)
                }
            },
        )
    }

    /// Replaces the variables that occur free in `expression`, which occurs in `scope`, by the new
    /// variables of their innermost declarations.
    pub(super) fn rename(&self, scope: ScopeIndex, expression: &DataExpression) -> DataExpression {
        // The substitution uses the first occurrence of a variable, and the last declaration of a
        // binder is the innermost one.
        let sigma: VecSubstitution = self
            .scopes
            .borrow()
            .chain(Some(scope))
            .flat_map(|renaming| renaming.iter().rev())
            // A variable that shadows a renamed one is renamed as well, so leaving out this one does
            // not uncover another binding.
            .filter(|(variable, renamed)| variable != renamed)
            .map(|(variable, renamed)| (variable.clone(), renamed.clone().into()))
            .collect();
        apply_substitution(expression, &sigma)
    }
}
