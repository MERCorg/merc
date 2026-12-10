use std::convert::Infallible;
use std::ops::ControlFlow;

use ahash::AHashSet;
use merc_aterm::Term;
use merc_utilities::Step;
use merc_utilities::Visit;

use crate::DataExpressionKind;
use crate::DataExpressionRef;
use crate::DataExpressionVisitor;
use crate::DataVariable;
use crate::DataVariableRef;
use crate::is_data_variable;
use crate::visit_data_expr;

/// Returns true iff `term` contains no data variables, i.e. it is a ground term.
///
/// A closed term normalises to the same result under every substitution, which is what makes
/// it sound to cache its normal form across calls that pass different substitutions.
///
/// Occurrences of variables bound by a binder or a where clause also count, so such a term may
/// be reported as not closed even though it is; that is conservative for the caching above.
pub fn is_closed<'a, 'b, T: Term<'a, 'b>>(term: &'b T) -> bool {
    // Terms are maximally shared, so the same subterm is typically reachable along many paths.
    // Remembering the ones already seen keeps this linear in the size of the term graph rather
    // than the size of the tree it unfolds to.
    let mut visited: AHashSet<DataExpressionRef<'a>> = AHashSet::new();

    let variable: Option<()> = visit_data_expr(&DataExpressionRef::from(term.copy()), (), |expr, context| {
        if !visited.insert(expr.copy()) {
            ControlFlow::Continue(Step::Prune)
        } else if is_data_variable(expr) {
            ControlFlow::Break(())
        } else {
            // A function symbol and a machine number have no children, and the head function
            // symbol of an application is closed by definition, so neither needs to be recognised
            // separately here.
            ControlFlow::Continue(Step::Into(context))
        }
    });

    variable.is_none()
}

/// Sets `occurs[i]` for every `variables[i]` that occurs in `term`, stopping as soon as all of
/// them are set.
///
/// As for [is_closed], occurrences bound by a binder or a where clause inside `term` count too.
///
/// # Panics
///
/// Panics if `occurs` is shorter than `variables`.
pub fn mark_occurrences<'a, 'b, T: Term<'a, 'b>>(term: &'b T, variables: &[DataVariable], occurs: &mut [bool]) {
    let occurs = &mut occurs[..variables.len()];
    if occurs.iter().all(|found| *found) {
        return;
    }

    // See is_closed for why keying on the term address is valid.
    let mut visited = AHashSet::new();

    let _: Option<()> = visit_data_expr(&DataExpressionRef::from(term.copy()), (), |expr, context| {
        if !visited.insert(expr.index()) {
            ControlFlow::Continue(Step::Prune)
        } else if is_data_variable(expr) {
            for (variable, found) in variables.iter().zip(occurs.iter_mut()) {
                *found |= variable.index() == expr.index();
            }

            if occurs.iter().all(|found| *found) {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(Step::Prune)
            }
        } else {
            ControlFlow::Continue(Step::Into(context))
        }
    });
}

/// Inserts every variable that occurs in `term` into `variables`.
///
/// As for [is_closed], occurrences bound by a binder or a where clause inside `term` count too.
pub fn collect_variables<'a, 'b, T: Term<'a, 'b>>(term: &'b T, variables: &mut AHashSet<DataVariable>) {
    // See is_closed for why keying on the term address is valid.
    let mut visited = AHashSet::new();

    let _: Option<()> = visit_data_expr(&DataExpressionRef::from(term.copy()), (), |expr, context| {
        if !visited.insert(expr.index()) {
            ControlFlow::Continue(Step::Prune)
        } else if is_data_variable(expr) {
            variables.insert(DataVariable::from(expr.protect()));
            ControlFlow::Continue(Step::Prune)
        } else {
            ControlFlow::Continue(Step::Into(context))
        }
    });
}

/// Returns every variable that occurs free in `term`, each once.
///
/// Unlike [collect_variables], an occurrence that a binder or a where clause inside `term` binds
/// is left out. The values of a where clause are outside the scope of its declarations.
///
/// The variables are in the order of their first visit by [DataExpressionVisitor], so the result
/// does not depend on hashing and is the same in every run.
pub fn free_variables<'a, 'b, T: Term<'a, 'b>>(term: &'b T) -> Vec<DataVariable> {
    let mut visitor = FreeVariables {
        scopes: Vec::new(),
        visited: AHashSet::new(),
        seen: AHashSet::new(),
        free: Vec::new(),
    };
    visitor.visit(&DataExpressionRef::from(term.copy()), None);
    visitor.free
}

/// The context is the innermost scope, an index into `scopes`, which forms a linked list of the
/// variables bound around the visited node; `None` is the scope of the visited term.
struct FreeVariables<'a> {
    scopes: Vec<(DataVariable, Option<usize>)>,
    /// Whether an occurrence is free depends on the scope, so a shared subterm is visited once
    /// per scope in which it occurs.
    visited: AHashSet<(DataExpressionRef<'a>, Option<usize>)>,
    seen: AHashSet<DataVariableRef<'a>>,
    free: Vec<DataVariable>,
}

impl FreeVariables<'_> {
    /// Returns the scope inside `scope` that binds `variable`.
    fn bind(&mut self, variable: DataVariable, scope: Option<usize>) -> Option<usize> {
        self.scopes.push((variable, scope));
        Some(self.scopes.len() - 1)
    }

    /// Returns true iff `scope` or one of its enclosing scopes binds `variable`.
    fn is_bound(&self, variable: &DataVariableRef<'_>, mut scope: Option<usize>) -> bool {
        while let Some(index) = scope {
            let (bound, parent) = &self.scopes[index];
            if bound.copy() == *variable {
                return true;
            }
            scope = *parent;
        }
        false
    }
}

impl<'a> DataExpressionVisitor<'a> for FreeVariables<'a> {
    type Context = Option<usize>;
    type Break = Infallible;
    type Error = Infallible;

    fn visit_node(
        &mut self,
        kind: &DataExpressionKind<'a>,
        mut scope: Option<usize>,
    ) -> Visit<Infallible, Option<usize>, Infallible, Infallible> {
        if !self.visited.insert((kind.expr(), scope)) {
            return Ok(ControlFlow::Continue(Step::Prune));
        }

        match kind {
            DataExpressionKind::Variable(variable) => {
                if !self.is_bound(variable, scope) && self.seen.insert(variable.copy()) {
                    self.free.push(variable.protect());
                }
            }
            DataExpressionKind::Abstraction(binder) => {
                for variable in binder.variables().iter() {
                    scope = self.bind(variable, scope);
                }
            }
            // The traversal passes this scope only to the body, the values stay outside it.
            DataExpressionKind::WhereClause(clause) => {
                for declaration in clause.declarations().iter() {
                    scope = self.bind(declaration.variable().protect(), scope);
                }
            }
            DataExpressionKind::FunctionSymbol(_)
            | DataExpressionKind::MachineNumber(_)
            | DataExpressionKind::Application(_) => {}
        }
        Ok(ControlFlow::Continue(Step::Into(scope)))
    }
}

#[cfg(test)]
mod tests {
    use ahash::AHashSet;
    use merc_utilities::random_test;
    use rand::RngExt;
    use rand::rngs::StdRng;

    use crate::BinderType;
    use crate::DataAbstraction;
    use crate::DataApplication;
    use crate::DataExpression;
    use crate::DataFunctionSymbol;
    use crate::DataVariable;
    use crate::DataWhereClause;
    use crate::DataWhrDecl;
    use crate::collect_variables;
    use crate::free_variables;
    use crate::is_closed;
    use crate::mark_occurrences;

    fn parse(text: &str) -> DataExpression {
        let variables = AHashSet::from_iter(["x", "y", "z"].map(String::from));
        DataExpression::from_string_untyped(text, &variables).expect("the test terms are well formed")
    }

    fn free(term: &DataExpression) -> AHashSet<DataVariable> {
        let free = free_variables(term);
        let set: AHashSet<DataVariable> = free.iter().cloned().collect();
        assert_eq!(set.len(), free.len(), "every free variable is returned once");
        set
    }

    fn variables(names: &[&str]) -> AHashSet<DataVariable> {
        names.iter().map(|name| DataVariable::new(*name)).collect()
    }

    #[test]
    fn test_is_closed_ground_term() {
        let term = DataExpression::from_string("s(s(a), b)").unwrap();
        assert!(is_closed(&term));
    }

    #[test]
    fn test_is_closed_with_variable() {
        let variables = AHashSet::from_iter(["x".to_string()]);
        let term = DataExpression::from_string_untyped("s(s(x), b)", &variables).unwrap();
        assert!(!is_closed(&term));
    }

    #[test]
    fn test_is_closed_bare_variable() {
        let variables = AHashSet::from_iter(["x".to_string()]);
        let term = DataExpression::from_string_untyped("x", &variables).unwrap();
        assert!(!is_closed(&term));
    }

    #[test]
    fn test_mark_occurrences_finds_only_occurring_variables() {
        let variables = AHashSet::from_iter(["x".to_string(), "y".to_string()]);
        let term = DataExpression::from_string_untyped("s(x, s(x, b))", &variables).unwrap();
        let candidates = [DataVariable::new("x"), DataVariable::new("y")];

        let mut occurs = [false; 2];
        mark_occurrences(&term, &candidates, &mut occurs);
        assert_eq!(occurs, [true, false]);
    }

    #[test]
    fn test_collect_variables_collects_each_variable_once() {
        let variables = AHashSet::from_iter(["x".to_string(), "y".to_string()]);
        let term = DataExpression::from_string_untyped("s(x, s(y, x))", &variables).unwrap();

        let mut collected = AHashSet::new();
        collect_variables(&term, &mut collected);
        assert_eq!(
            collected,
            AHashSet::from_iter([DataVariable::new("x"), DataVariable::new("y")])
        );
    }

    #[test]
    fn test_free_variables_without_binders_are_all_variables() {
        let term = parse("s(x, s(y, b))");
        let mut all = AHashSet::new();
        collect_variables(&term, &mut all);
        assert_eq!(free(&term), all);
        assert_eq!(free(&term), variables(&["x", "y"]));
    }

    /// The shared subterm `g(x, y)` occurs both inside a binder of `x` and outside of it, so its
    /// `x` is free in one scope and bound in the other.
    #[test]
    fn test_free_variables_shared_subterm_in_two_scopes() {
        let shared = parse("g(x, y)");
        let lambda: DataExpression =
            DataAbstraction::new(BinderType::Lambda, &[DataVariable::new("x")], shared.clone()).into();
        assert_eq!(free(&lambda), variables(&["y"]));

        let both: DataExpression =
            DataApplication::with_args(&DataFunctionSymbol::new("f"), &[lambda.copy(), shared.copy()]).into();
        assert_eq!(free(&both), variables(&["x", "y"]));
    }

    /// The body of `g(x, y) whr x = h(z) end` is in the scope of `x`, its value is not.
    #[test]
    fn test_free_variables_where_clause_scopes() {
        let clause: DataExpression = DataWhereClause::new(
            parse("g(x, y)"),
            &[DataWhrDecl::new(DataVariable::new("x"), parse("h(z)"))],
        )
        .into();
        assert_eq!(free(&clause), variables(&["y", "z"]));

        let recursive: DataExpression = DataWhereClause::new(
            parse("g(x, y)"),
            &[DataWhrDecl::new(DataVariable::new("x"), parse("h(x)"))],
        )
        .into();
        assert_eq!(free(&recursive), variables(&["x", "y"]));
    }

    #[test]
    fn test_free_variables_in_order_of_first_visit() {
        assert_eq!(
            free_variables(&parse("s(y, s(x, y))")),
            [DataVariable::new("y"), DataVariable::new("x")]
        );
    }

    const NAMES: [&str; 3] = ["x", "y", "z"];

    /// A random term over the variables in [NAMES] with lambdas and where clauses, of at most the
    /// given depth, and the names of its free variables as given by their inductive definition.
    /// The alphabet is small, so the same subterm often occurs in different scopes.
    fn random_term(rng: &mut StdRng, depth: usize) -> (DataExpression, AHashSet<String>) {
        let choice = if depth == 0 {
            rng.random_range(0..2)
        } else {
            rng.random_range(0..5)
        };
        match choice {
            0 => {
                let name = NAMES[rng.random_range(0..NAMES.len())];
                (DataVariable::new(name).into(), AHashSet::from_iter([name.to_string()]))
            }
            1 => (DataFunctionSymbol::new("c").into(), AHashSet::new()),
            2 => {
                let (arguments, free): (Vec<DataExpression>, Vec<AHashSet<String>>) =
                    (0..rng.random_range(1..3)).map(|_| random_term(rng, depth - 1)).unzip();
                let arguments: Vec<_> = arguments.iter().map(|argument| argument.copy()).collect();
                let head = DataFunctionSymbol::new(["f", "g"][rng.random_range(0..2)]);
                (
                    DataApplication::with_args(&head, &arguments).into(),
                    free.into_iter().flatten().collect(),
                )
            }
            3 => {
                let bound = random_names(rng);
                let (body, mut free) = random_term(rng, depth - 1);
                free.retain(|name| !bound.contains(&name.as_str()));
                let variables: Vec<DataVariable> = bound.iter().map(|name| DataVariable::new(*name)).collect();
                (DataAbstraction::new(BinderType::Lambda, &variables, body).into(), free)
            }
            _ => {
                let declared = random_names(rng);
                let (body, mut free) = random_term(rng, depth - 1);
                free.retain(|name| !declared.contains(&name.as_str()));

                let mut declarations = Vec::new();
                for name in &declared {
                    let (value, value_free) = random_term(rng, depth - 1);
                    free.extend(value_free);
                    declarations.push(DataWhrDecl::new(DataVariable::new(*name), value));
                }
                (DataWhereClause::new(body, &declarations).into(), free)
            }
        }
    }

    /// A nonempty subset of [NAMES], without repetitions.
    fn random_names(rng: &mut StdRng) -> Vec<&'static str> {
        let mut names: Vec<&str> = NAMES.into_iter().filter(|_| rng.random_bool(0.5)).collect();
        if names.is_empty() {
            names.push(NAMES[rng.random_range(0..NAMES.len())]);
        }
        names
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_random_free_variables_match_the_definition() {
        random_test(1000, |rng| {
            let (term, expected) = random_term(rng, 5);
            let free = free_variables(&term);
            let names: AHashSet<String> = free.iter().map(|variable| variable.name().to_string()).collect();
            assert_eq!(names.len(), free.len(), "a variable is returned twice for {term}");
            assert_eq!(names, expected, "for {term}");
        });
    }
}
