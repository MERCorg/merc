use std::collections::HashMap;
use std::collections::HashSet;
use std::convert::Infallible;
use std::fmt;
use std::ops::ControlFlow;

use merc_aterm::ATerm;
use merc_aterm::ATermRef;
use merc_aterm::Symb;
use merc_aterm::Term;
use merc_data::DataExpressionKind;
use merc_data::DataExpressionRef;
use merc_data::DataVariable;
use merc_data::is_structured_sort;
use merc_utilities::ScopeIndex;
use merc_utilities::Scopes;
use merc_utilities::Step;
use merc_utilities::TermTraverse;

use crate::Pbes;
use crate::PbesExpressionRef;
use crate::PbesKind;
use crate::PropositionalVariable;
use crate::PropositionalVariableInstantiationRef;

/// Where in a PBES a [PbesWellTypedError] was found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PbesLocation {
    /// The equation of the propositional variable with this name.
    Equation(String),
    /// The initial state.
    Init,
}

impl fmt::Display for PbesLocation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PbesLocation::Equation(name) => write!(f, "the equation of '{name}'"),
            PbesLocation::Init => write!(f, "the initial state"),
        }
    }
}

/// A violation of one of the well-typedness conditions of a [Pbes].
///
/// `#[non_exhaustive]`, since the conditions that need the data specification, such as sorts being
/// declared, may be added later.
#[non_exhaustive]
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum PbesWellTypedError {
    #[error("the propositional variable '{name}' is declared more than once")]
    DuplicateEquation { name: String },
    #[error("the parameter name '{parameter}' occurs more than once in {location}")]
    DuplicateParameter { location: PbesLocation, parameter: String },
    #[error("the global variable name '{name}' is declared more than once")]
    DuplicateGlobalVariable { name: String },
    #[error("the free variable '{variable}' in {location} is not declared as a global variable")]
    UndeclaredFreeVariable { location: PbesLocation, variable: String },
    #[error("{location} refers to the undeclared propositional variable '{name}'")]
    UndeclaredPropositionalVariable { location: PbesLocation, name: String },
    #[error("the instantiation '{instantiation}' in {location} does not match the declaration '{declaration}'")]
    InstantiationMismatch {
        location: PbesLocation,
        instantiation: String,
        declaration: String,
    },
}

/// A quantifier variable with the name of a variable that is already in scope, see
/// [Pbes::check_no_shadowing].
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum PbesShadowingError {
    #[error("the quantifier variable '{variable}' in {location} has the same name as a parameter")]
    Parameter { location: PbesLocation, variable: String },
    #[error(
        "the quantifier variable '{variable}' in {location} occurs within the scope of a quantifier variable with the same name"
    )]
    Quantifier { location: PbesLocation, variable: String },
    #[error("the quantifier variable '{variable}' in {location} is also a global variable")]
    Global { location: PbesLocation, variable: String },
}

impl Pbes {
    /// Checks the well-typedness conditions.
    ///
    /// - the names of the equations, of the parameters of each equation, and of the global
    ///   variables are unique;
    /// - every free variable is a global variable;
    /// - every instantiation, including the initial state, refers to a declared propositional
    ///   variable, with as many arguments as it has parameters and of the same sorts.
    ///
    /// A quantifier may bind a variable that is already in scope, see [Pbes::check_no_shadowing].
    ///
    /// Sorts are compared as terms, so they must be normalised; mCRL2 compares them modulo aliases.
    /// Unlike mCRL2, an instantiation of an undeclared propositional variable is rejected too.
    pub fn check_well_typed(&self) -> Result<(), PbesWellTypedError> {
        let mut equations = HashMap::new();
        for equation in &self.equations {
            let name = equation.variable.name().value().to_string();
            if equations.insert(name.clone(), &equation.variable).is_some() {
                return Err(PbesWellTypedError::DuplicateEquation { name });
            }
        }

        if let Some(name) = first_duplicate_name(&self.global_variables) {
            return Err(PbesWellTypedError::DuplicateGlobalVariable { name });
        }

        let checker = Checker {
            equations: &equations,
            global_variables: &self.global_variables,
        };
        for equation in &self.equations {
            let location = PbesLocation::Equation(equation.variable.name().value().to_string());
            let parameters = equation.variable.parameters().to_vec();
            if let Some(parameter) = first_duplicate_name(&parameters) {
                return Err(PbesWellTypedError::DuplicateParameter { location, parameter });
            }

            checker.check_expression(&location, parameters, &equation.formula.copy())?;
        }

        checker.check_expression(
            &PbesLocation::Init,
            Vec::new(),
            &PbesExpressionRef::from(Term::copy(&self.initial_state)),
        )
    }

    /// Checks that no quantifier variable has the name of a parameter of its equation, of a variable
    /// of a quantifier that it occurs in, of another variable of the same quantifier, or is a global
    /// variable.
    ///
    /// This is not a condition of [Pbes::check_well_typed]. A transformation that moves an expression
    /// to below a quantifier without renaming requires it, since the quantifier could otherwise
    /// capture a variable of that expression.
    pub fn check_no_shadowing(&self) -> Result<(), PbesShadowingError> {
        for equation in &self.equations {
            let location = PbesLocation::Equation(equation.variable.name().value().to_string());
            let parameters = equation.variable.parameters().to_vec();
            let mut scopes: Scopes<Vec<DataVariable>> = Scopes::new();

            // As for [Checker::check_expression], the result depends on the variables in scope.
            let mut seen: HashSet<(PbesExpressionRef<'_>, Option<ScopeIndex>)> = HashSet::new();
            let result: Option<Infallible> = equation.formula.copy().try_visit_with(None, |expr, kind, scope| {
                if !seen.insert((expr.copy(), scope)) {
                    return Ok(ControlFlow::Continue(Step::Prune));
                }
                let (PbesKind::Forall(variables, _) | PbesKind::Exists(variables, _)) = kind else {
                    return Ok(ControlFlow::Continue(Step::Into(scope)));
                };

                let variables = variables.to_vec();
                for (index, variable) in variables.iter().enumerate() {
                    let same_name = |other: &DataVariable| other.name() == variable.name();
                    let (location, name) = (location.clone(), variable.name().to_string());
                    if parameters.iter().any(same_name) {
                        return Err(PbesShadowingError::Parameter {
                            location,
                            variable: name,
                        });
                    }
                    if scopes.chain(scope).flatten().any(same_name) || variables[..index].iter().any(same_name) {
                        return Err(PbesShadowingError::Quantifier {
                            location,
                            variable: name,
                        });
                    }
                    if self.global_variables.contains(variable) {
                        return Err(PbesShadowingError::Global {
                            location,
                            variable: name,
                        });
                    }
                }
                Ok(ControlFlow::Continue(Step::Into(Some(scopes.push(scope, variables)))))
            })?;
            match result {
                None => {}
                Some(never) => match never {},
            }
        }
        Ok(())
    }

    /// An alias that occurs in a data expression of this PBES although it has a normal form, which is
    /// the case for every alias that does not name a structured sort.
    ///
    /// This inspects every term of the PBES, so it is meant for debug assertions.
    pub(crate) fn unnormalised_sort(&self) -> Option<String> {
        let aliases: HashSet<ATerm> = self
            .data_specification
            .aliases()
            .iter()
            .filter(|alias| !is_structured_sort(&alias.reference()))
            .map(|alias| alias.name().protect().into())
            .collect();
        if aliases.is_empty() {
            return None;
        }

        // Every distinct subterm is inspected once.
        let expressions = self.data_expressions();
        let mut pending: Vec<ATermRef<'_>> = expressions.iter().map(Term::copy).collect();
        let mut visited = HashSet::new();
        while let Some(term) = pending.pop() {
            if visited.insert(term.copy()) {
                if aliases.contains(&term.protect()) {
                    return Some(term.to_string());
                }
                pending.extend(term.arguments());
            }
        }
        None
    }
}

struct Checker<'p> {
    equations: &'p HashMap<String, &'p PropositionalVariable>,
    global_variables: &'p [DataVariable],
}

impl Checker<'_> {
    /// Checks `expr`, the formula of an equation with the given `parameters` or the initial state.
    fn check_expression<'a>(
        &self,
        location: &PbesLocation,
        parameters: Vec<DataVariable>,
        expr: &PbesExpressionRef<'a>,
    ) -> Result<(), PbesWellTypedError> {
        let mut scopes = Scopes::new();
        let root = scopes.push(None, parameters);
        let mut data = FreeVariableChecker {
            global_variables: self.global_variables,
            location,
            scopes,
            seen: HashSet::new(),
        };

        // The result of checking a subexpression depends on the variables in scope, so a shared
        // subexpression is skipped only when it is reached again within the same scope. The data
        // expressions keep their own record, since a data expression is also a PBES expression.
        let mut seen: HashSet<(PbesExpressionRef<'a>, ScopeIndex)> = HashSet::new();
        let result: Option<Infallible> = expr.copy().try_visit_with(root, |expr, kind, scope| {
            if !seen.insert((expr.copy(), scope)) {
                return Ok(ControlFlow::Continue(Step::Prune));
            }

            match kind {
                PbesKind::Data(expr) => {
                    data.check(expr.copy(), scope)?;
                }
                PbesKind::Instantiation(instantiation) => {
                    self.check_instantiation(location, instantiation)?;
                    for argument in list_elements(Term::copy(&instantiation).arg(1)) {
                        data.check(DataExpressionRef::from(argument), scope)?;
                    }
                }
                PbesKind::Forall(variables, _) | PbesKind::Exists(variables, _) => {
                    let variables = variables.to_vec();
                    return Ok(ControlFlow::Continue(Step::Into(
                        data.scopes.push(Some(scope), variables),
                    )));
                }
                _ => {}
            }

            Ok(ControlFlow::Continue(Step::Into(scope)))
        })?;

        match result {
            None => Ok(()),
            Some(never) => match never {},
        }
    }

    /// Checks that `instantiation` refers to a declared propositional variable, with as many
    /// arguments as it has parameters and of the same sorts.
    fn check_instantiation(
        &self,
        location: &PbesLocation,
        instantiation: &PropositionalVariableInstantiationRef<'_>,
    ) -> Result<(), PbesWellTypedError> {
        let name = instantiation.name().value().to_string();
        let Some(declaration) = self.equations.get(&name) else {
            return Err(PbesWellTypedError::UndeclaredPropositionalVariable {
                location: location.clone(),
                name,
            });
        };

        let arguments = list_elements(Term::copy(instantiation).arg(1));
        let parameters = declaration.parameters().to_vec();
        let matches = arguments.len() == parameters.len()
            && arguments.iter().zip(parameters.iter()).all(|(argument, parameter)| {
                DataExpressionRef::from(argument.copy())
                    .try_data_sort()
                    .is_none_or(|sort| sort.copy() == parameter.sort())
            });
        if !matches {
            return Err(PbesWellTypedError::InstantiationMismatch {
                location: location.clone(),
                instantiation: instantiation.to_string(),
                declaration: declaration.to_string(),
            });
        }

        Ok(())
    }
}

/// Checks that every free variable of the data expressions it visits is a global variable. The
/// context is the scope in which a data expression occurs.
struct FreeVariableChecker<'c, 'a> {
    global_variables: &'c [DataVariable],
    location: &'c PbesLocation,
    scopes: Scopes<Vec<DataVariable>>,
    /// The (term, scope) pairs that have been visited, since the result only depends on those.
    seen: HashSet<(DataExpressionRef<'a>, ScopeIndex)>,
}

impl<'a> FreeVariableChecker<'_, 'a> {
    /// The scope inside `scope` of a binder or where clause of a data expression.
    fn enter(&mut self, scope: ScopeIndex, variables: Vec<DataVariable>) -> ScopeIndex {
        self.scopes.push(Some(scope), variables)
    }

    /// Checks the free variables of `expr`, which occurs in `scope`.
    fn check(&mut self, expr: DataExpressionRef<'a>, scope: ScopeIndex) -> Result<(), PbesWellTypedError> {
        let result: Option<Infallible> = expr.try_visit_with(scope, |expr, kind, scope| {
            if !self.seen.insert((expr.copy(), scope)) {
                return Ok(ControlFlow::Continue(Step::Prune));
            }

            let scope = match kind {
                DataExpressionKind::Variable(variable) => {
                    let mut bound = self.scopes.chain(Some(scope)).flatten();
                    if !bound.any(|bound| bound.copy() == *variable)
                        && !self.global_variables.iter().any(|global| global.copy() == *variable)
                    {
                        return Err(PbesWellTypedError::UndeclaredFreeVariable {
                            location: self.location.clone(),
                            variable: variable.to_string(),
                        });
                    }
                    scope
                }
                DataExpressionKind::Abstraction(binder) => self.enter(scope, binder.variables().to_vec()),
                // The traversal passes this scope only to the body, the values stay outside it.
                DataExpressionKind::WhereClause(clause) => {
                    let variables = clause
                        .declarations()
                        .iter()
                        .map(|declaration| declaration.variable().protect())
                        .collect();
                    self.enter(scope, variables)
                }
                DataExpressionKind::FunctionSymbol(_)
                | DataExpressionKind::MachineNumber(_)
                | DataExpressionKind::Application(_) => scope,
            };

            Ok(ControlFlow::Continue(Step::Into(scope)))
        })?;

        match result {
            None => Ok(()),
            Some(never) => match never {},
        }
    }
}

/// The elements of the list term `list`, borrowed from it.
fn list_elements(mut list: ATermRef<'_>) -> Vec<ATermRef<'_>> {
    let mut elements = Vec::new();
    while list.get_head_symbol().arity() == 2 {
        elements.push(list.arg(0));
        list = list.arg(1);
    }
    elements
}

/// The first name that occurs more than once among `variables`.
fn first_duplicate_name(variables: &[DataVariable]) -> Option<String> {
    let mut names = HashSet::new();
    variables
        .iter()
        .find(|variable| !names.insert(variable.name()))
        .map(|variable| variable.name().to_string())
}

#[cfg(test)]
mod tests {
    use merc_data::BinderType;
    use merc_data::DataAbstraction;
    use merc_data::DataExpression;
    use merc_data::DataVariable;
    use merc_data::DataWhereClause;
    use merc_data::DataWhrDecl;
    use merc_data::Mcrl2DataSpecification;
    use merc_data::SortExpression;

    use crate::FixpointSymbol;
    use crate::Pbes;
    use crate::PbesEquation;
    use crate::PbesExpression;
    use crate::PbesLocation;
    use crate::PbesShadowingError;
    use crate::PbesWellTypedError;
    use crate::PropositionalVariable;
    use crate::PropositionalVariableInstantiation;

    fn pbes(globals: &[DataVariable], equations: Vec<PbesEquation>) -> Pbes {
        Pbes::new(
            Mcrl2DataSpecification::default(),
            globals.to_vec(),
            equations,
            PropositionalVariableInstantiation::new("X", &[]),
        )
    }

    fn check(globals: &[DataVariable], equations: Vec<PbesEquation>) -> Result<(), PbesWellTypedError> {
        pbes(globals, equations).check_well_typed()
    }

    fn check_shadowing(globals: &[DataVariable], equations: Vec<PbesEquation>) -> Result<(), PbesShadowingError> {
        pbes(globals, equations).check_no_shadowing()
    }

    fn at_x() -> PbesLocation {
        PbesLocation::Equation("X".to_string())
    }

    #[test]
    fn test_well_typed_pbes_is_accepted() {
        let b = DataVariable::with_sort("b", SortExpression::bool().copy());
        let c = DataVariable::with_sort("c", SortExpression::bool().copy());
        let g = DataVariable::with_sort("g", SortExpression::bool().copy());
        // mu X = forall b: Bool . Y(b) && exists c: Bool . val(c) || val(g); sibling quantifiers
        // may reuse a name.
        let formula = PbesExpression::and(
            &PbesExpression::forall(
                std::slice::from_ref(&b),
                &PbesExpression::from(PropositionalVariableInstantiation::new("Y", &[b.clone().into()])),
            ),
            &PbesExpression::or(
                &PbesExpression::exists(
                    std::slice::from_ref(&c),
                    &PbesExpression::from(DataExpression::from(c.clone())),
                ),
                &PbesExpression::exists(
                    std::slice::from_ref(&c),
                    &PbesExpression::from(DataExpression::from(g.clone())),
                ),
            ),
        );
        let y = PbesEquation::new(
            FixpointSymbol::Mu,
            PropositionalVariable::new("Y", std::slice::from_ref(&b)),
            PbesExpression::from(DataExpression::from(b.clone())),
        );
        assert_eq!(
            check(
                &[g],
                vec![
                    PbesEquation::new(FixpointSymbol::Mu, PropositionalVariable::new("X", &[]), formula),
                    y
                ]
            ),
            Ok(())
        );
    }

    #[test]
    fn test_data_binders_and_where_clauses_bind_their_variables() {
        let b = DataVariable::with_sort("b", SortExpression::bool().copy());
        let c = DataVariable::with_sort("c", SortExpression::bool().copy());
        // val(exists b: Bool . b) && val(c whr c = true end): neither b nor c is free.
        let binder = DataAbstraction::new(BinderType::Exists, std::slice::from_ref(&b), b.clone().into());
        let true_ = DataExpression::bool_literal(true);
        let clause = DataWhereClause::new(c.clone().into(), &[DataWhrDecl::new(c.clone(), true_)]);
        let formula = PbesExpression::and(
            &DataExpression::from(binder).into(),
            &DataExpression::from(clause).into(),
        );
        assert_eq!(
            check(
                &[],
                vec![PbesEquation::new(
                    FixpointSymbol::Mu,
                    PropositionalVariable::new("X", &[]),
                    formula
                )]
            ),
            Ok(())
        );
    }

    #[test]
    fn test_duplicate_equation_is_rejected() {
        let error = check(
            &[],
            vec![
                PbesEquation::new(
                    FixpointSymbol::Mu,
                    PropositionalVariable::new("X", &[]),
                    PbesExpression::true_constant()
                );
                2
            ],
        );
        assert_eq!(error, Err(PbesWellTypedError::DuplicateEquation { name: "X".into() }));
    }

    #[test]
    fn test_duplicate_parameter_is_rejected() {
        let parameters = [
            DataVariable::with_sort("b", SortExpression::bool().copy()),
            DataVariable::with_sort("b", SortExpression::nat().copy()),
        ];
        let error = check(
            &[],
            vec![PbesEquation::new(
                FixpointSymbol::Mu,
                PropositionalVariable::new("X", &parameters),
                PbesExpression::true_constant(),
            )],
        );
        assert_eq!(
            error,
            Err(PbesWellTypedError::DuplicateParameter {
                location: at_x(),
                parameter: "b".into()
            })
        );
    }

    #[test]
    fn test_duplicate_global_variable_is_rejected() {
        let globals = [
            DataVariable::with_sort("g", SortExpression::bool().copy()),
            DataVariable::with_sort("g", SortExpression::nat().copy()),
        ];
        let error = check(
            &globals,
            vec![PbesEquation::new(
                FixpointSymbol::Mu,
                PropositionalVariable::new("X", &[]),
                PbesExpression::true_constant(),
            )],
        );
        assert_eq!(
            error,
            Err(PbesWellTypedError::DuplicateGlobalVariable { name: "g".into() })
        );
    }

    #[test]
    fn test_quantifier_shadowing_parameter_is_reported() {
        let b = DataVariable::with_sort("b", SortExpression::bool().copy());
        let formula = PbesExpression::exists(
            &[DataVariable::with_sort("b", SortExpression::nat().copy())],
            &PbesExpression::true_constant(),
        );
        let error = check_shadowing(
            &[],
            vec![PbesEquation::new(
                FixpointSymbol::Mu,
                PropositionalVariable::new("X", &[b]),
                formula,
            )],
        );
        assert_eq!(
            error,
            Err(PbesShadowingError::Parameter {
                location: at_x(),
                variable: "b".into()
            })
        );
    }

    #[test]
    fn test_quantifier_shadowing_quantifier_is_reported() {
        let b = DataVariable::with_sort("b", SortExpression::bool().copy());
        let inner = PbesExpression::forall(
            std::slice::from_ref(&b),
            &PbesExpression::from(DataExpression::from(b.clone())),
        );
        let formula = PbesExpression::exists(
            std::slice::from_ref(&b),
            &PbesExpression::and(&PbesExpression::from(DataExpression::from(b.clone())), &inner),
        );
        let error = check_shadowing(
            &[],
            vec![PbesEquation::new(
                FixpointSymbol::Mu,
                PropositionalVariable::new("X", &[]),
                formula,
            )],
        );
        assert_eq!(
            error,
            Err(PbesShadowingError::Quantifier {
                location: at_x(),
                variable: "b".into()
            })
        );

        // The same name twice in one quantifier.
        let formula = PbesExpression::exists(
            &[b.clone(), DataVariable::with_sort("b", SortExpression::nat().copy())],
            &PbesExpression::from(DataExpression::from(b.clone())),
        );
        assert_eq!(
            check_shadowing(
                &[],
                vec![PbesEquation::new(
                    FixpointSymbol::Mu,
                    PropositionalVariable::new("X", &[]),
                    formula
                )]
            ),
            Err(PbesShadowingError::Quantifier {
                location: at_x(),
                variable: "b".into()
            })
        );
    }

    #[test]
    fn test_quantifier_shadowing_global_is_reported() {
        let g = DataVariable::with_sort("g", SortExpression::bool().copy());
        let formula = PbesExpression::exists(
            std::slice::from_ref(&g),
            &PbesExpression::from(DataExpression::from(g.clone())),
        );
        let error = check_shadowing(
            std::slice::from_ref(&g),
            vec![PbesEquation::new(
                FixpointSymbol::Mu,
                PropositionalVariable::new("X", &[]),
                formula,
            )],
        );
        assert_eq!(
            error,
            Err(PbesShadowingError::Global {
                location: at_x(),
                variable: "g".into()
            })
        );
    }

    #[test]
    fn test_undeclared_free_variable_is_rejected() {
        let b = DataVariable::with_sort("b", SortExpression::bool().copy());
        let error = check(
            &[],
            vec![PbesEquation::new(
                FixpointSymbol::Mu,
                PropositionalVariable::new("X", &[]),
                PbesExpression::from(DataExpression::from(b.clone())),
            )],
        );
        assert_eq!(
            error,
            Err(PbesWellTypedError::UndeclaredFreeVariable {
                location: at_x(),
                variable: "b".into()
            })
        );

        // A variable is bound by its name and its sort.
        let error = check(
            &[],
            vec![PbesEquation::new(
                FixpointSymbol::Mu,
                PropositionalVariable::new("X", &[DataVariable::with_sort("b", SortExpression::nat().copy())]),
                PbesExpression::from(DataExpression::from(b.clone())),
            )],
        );
        assert_eq!(
            error,
            Err(PbesWellTypedError::UndeclaredFreeVariable {
                location: at_x(),
                variable: "b".into()
            })
        );
    }

    #[test]
    fn test_undeclared_propositional_variable_is_rejected() {
        let error = check(
            &[],
            vec![PbesEquation::new(
                FixpointSymbol::Mu,
                PropositionalVariable::new("X", &[]),
                PbesExpression::from(PropositionalVariableInstantiation::new("Y", &[])),
            )],
        );
        assert_eq!(
            error,
            Err(PbesWellTypedError::UndeclaredPropositionalVariable {
                location: at_x(),
                name: "Y".into()
            })
        );
    }

    #[test]
    fn test_instantiation_mismatch_is_rejected() {
        let b = DataVariable::with_sort("b", SortExpression::bool().copy());
        let n = DataVariable::with_sort("n", SortExpression::nat().copy());

        // Too few arguments, in the initial state.
        let error = check(
            &[],
            vec![PbesEquation::new(
                FixpointSymbol::Mu,
                PropositionalVariable::new("X", std::slice::from_ref(&b)),
                PbesExpression::true_constant(),
            )],
        );
        assert_eq!(
            error,
            Err(PbesWellTypedError::InstantiationMismatch {
                location: PbesLocation::Init,
                instantiation: "X".into(),
                declaration: "X(b: Bool)".into(),
            })
        );

        // An argument of the wrong sort.
        let x = PbesEquation::new(
            FixpointSymbol::Mu,
            PropositionalVariable::new("X", &[]),
            PbesExpression::from(PropositionalVariableInstantiation::new("Y", &[n.clone().into()])),
        );
        let y = PbesEquation::new(
            FixpointSymbol::Mu,
            PropositionalVariable::new("Y", std::slice::from_ref(&b)),
            PbesExpression::true_constant(),
        );
        let error = check(std::slice::from_ref(&n), vec![x, y]);
        assert_eq!(
            error,
            Err(PbesWellTypedError::InstantiationMismatch {
                location: at_x(),
                instantiation: "Y(n)".into(),
                declaration: "Y(b: Bool)".into(),
            })
        );
    }
}
