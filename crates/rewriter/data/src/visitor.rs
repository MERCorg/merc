use merc_aterm::Symb;
use merc_aterm::Term;
use merc_utilities::TermTraverse;

use crate::DataExpressionKind;
use crate::DataExpressionRef;
use crate::is_data_function_symbol;

/// The children of a node are the head of an application, unless it is a function symbol, followed
/// by its arguments, the body of a binder, and the values of the declarations of a where clause
/// followed by its body. Variables, function symbols and machine numbers have none, so the step
/// returned for them is ignored.
///
/// The head of `h(a)` for a variable `h`, or of `(lambda x . t)(a)`, is thus visited like any other
/// subterm, whereas the symbol of `f(a)` is only seen as part of the application.
///
/// The context follows the scoping of the variables. The context returned for a binder is passed
/// to its body. For a where clause it is passed only to the body, which is in the scope of the
/// declared variables, while the values of the declarations get the context that the where clause
/// itself was visited with. A callback that tells bound occurrences from free ones thus enters the
/// scope of the bound variables in the context it returns for [DataExpressionKind::Abstraction]
/// and [DataExpressionKind::WhereClause]. The variables bound by binders and where clauses are not
/// visited as variables, only their occurrences are.
impl<'a> TermTraverse for DataExpressionRef<'a> {
    type Kind = DataExpressionKind<'a>;

    fn classify(&self) -> DataExpressionKind<'a> {
        self.kind()
    }

    fn push_children<C: Copy>(&self, kind: DataExpressionKind<'a>, outer: C, inner: C, stack: &mut Vec<(Self, C)>) {
        match kind {
            DataExpressionKind::Variable(_)
            | DataExpressionKind::FunctionSymbol(_)
            | DataExpressionKind::MachineNumber(_) => {}
            DataExpressionKind::Application(_) => {
                let head = self.arg(0);
                if !is_data_function_symbol(&head) {
                    stack.push((head.into(), inner));
                }
                // Reuses the classification, `self.data_arguments()` would classify again.
                stack.extend(kind.data_arguments().map(|argument| (argument, inner)));
            }
            DataExpressionKind::Abstraction(_) => stack.push((self.arg(2).into(), inner)),
            DataExpressionKind::WhereClause(_) => {
                // The declarations form a cons list of `DataVarIdInit(variable, value)`, whose
                // values are outside the scope of the declarations.
                let mut list = self.arg(1);
                while list.get_head_symbol().arity() == 2 {
                    stack.push((list.arg(0).arg(1).into(), outer));
                    list = list.arg(1);
                }
                stack.push((self.arg(0).into(), inner));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::convert::Infallible;
    use std::ops::ControlFlow;

    use ahash::AHashSet;
    use merc_aterm::Term;
    use merc_utilities::Step;
    use merc_utilities::TermTraverse;

    use crate::BinderType;
    use crate::DataAbstraction;
    use crate::DataApplication;
    use crate::DataExpression;
    use crate::DataExpressionKind;
    use crate::DataExpressionRef;
    use crate::DataFunctionSymbol;
    use crate::DataVariable;
    use crate::DataWhereClause;
    use crate::DataWhrDecl;
    use crate::MachineNumber;
    use crate::SortExpression;
    use crate::is_data_function_symbol;

    #[test]
    fn test_visit_order_is_top_down() {
        let term = DataExpression::from_string("f(g(a), b)").unwrap();

        let mut names = Vec::new();
        let result: Option<Infallible> = term.copy().visit(|_expr, kind| {
            match kind {
                DataExpressionKind::FunctionSymbol(symbol) => names.push(symbol.name().value().to_string()),
                DataExpressionKind::Application(application) => {
                    names.push(application.data_function_symbol().name().value().to_string())
                }
                _ => {}
            }
            ControlFlow::Continue(())
        });

        assert!(result.is_none());
        assert_eq!(names, ["f", "g", "a", "b"]);
    }

    #[test]
    fn test_visit_breaks_early() {
        let variables = AHashSet::from_iter(["x".to_string()]);
        let term = DataExpression::from_string_untyped("f(g(x), h(x))", &variables).unwrap();

        // Counting the applications visited before the break shows that `h` is never reached.
        let mut visited = 0;
        let found = term.copy().visit_with((), |_expr, kind, context| {
            visited += 1;
            if let DataExpressionKind::Variable(variable) = kind {
                ControlFlow::Break(variable.protect())
            } else {
                ControlFlow::Continue(Step::Into(context))
            }
        });

        assert!(found.is_some_and(|variable| variable.name() == "x"));
        assert_eq!(visited, 3, "expected f, g and x to be visited");
    }

    #[test]
    fn test_visit_prunes_subterms() {
        let term = DataExpression::from_string("f(g(a), b)").unwrap();

        let mut visited = Vec::new();
        let result: Option<Infallible> = term.copy().visit_with((), |expr, _kind, _context| {
            visited.push(format!("{expr}"));

            // Everything below `g` is skipped, so `a` is never visited.
            if format!("{expr}").starts_with("g") {
                ControlFlow::Continue(Step::Prune)
            } else {
                ControlFlow::Continue(Step::Into(()))
            }
        });

        assert!(result.is_none());
        assert_eq!(visited, ["f(g(a), b)", "g(a)", "b"]);
    }

    #[test]
    fn test_visit_threads_context() {
        let term = DataExpression::from_string("f(g(a), b)").unwrap();

        // The context is the depth of the node, which is one more than its parent's.
        let mut depths = Vec::new();
        let result: Option<Infallible> = term.copy().visit_with(0, |expr: &DataExpressionRef<'_>, _kind, depth| {
            depths.push((format!("{expr}"), depth));
            ControlFlow::Continue(Step::Into(depth + 1))
        });

        assert!(result.is_none());
        assert_eq!(
            depths,
            [
                ("f(g(a), b)".to_string(), 0),
                ("g(a)".to_string(), 1),
                ("a".to_string(), 2),
                ("b".to_string(), 1)
            ]
        );
    }

    /// The context returned for a where clause reaches its body, but not the values of its
    /// declarations, which are outside the scope of the declared variables.
    #[test]
    fn test_visit_where_clause_values_get_the_outer_context() {
        let x = DataVariable::with_sort("x", SortExpression::bool().copy());
        let y = DataVariable::with_sort("y", SortExpression::bool().copy());
        let clause: DataExpression = DataWhereClause::new(x.clone().into(), &[DataWhrDecl::new(x, y.into())]).into();

        // The context counts the where clauses that a node is in the scope of.
        let mut scopes = Vec::new();
        let _: Option<()> = clause.copy().visit_with(0, |_expr, kind, inside| {
            match kind {
                DataExpressionKind::Variable(variable) => scopes.push((variable.name().to_string(), inside)),
                DataExpressionKind::WhereClause(_) => return ControlFlow::Continue(Step::Into(inside + 1)),
                _ => {}
            }
            ControlFlow::Continue(Step::Into(inside))
        });
        assert_eq!(scopes, [("y".to_string(), 0), ("x".to_string(), 1)]);
    }

    /// Binders and where clauses are traversed: their bodies and declared values are visited, the
    /// binding occurrences of their variables are not.
    #[test]
    fn test_visit_binder_and_where_clause() {
        let x = DataVariable::with_sort("x", SortExpression::bool().copy());
        let y = DataVariable::with_sort("y", SortExpression::bool().copy());
        let lambda: DataExpression =
            DataAbstraction::new(BinderType::Lambda, std::slice::from_ref(&x), y.clone().into()).into();
        let clause: DataExpression =
            DataWhereClause::new(lambda, &[DataWhrDecl::new(y.clone(), x.clone().into())]).into();

        let mut variables = Vec::new();
        let _: Option<()> = clause.copy().visit_with((), |_expr, kind, context| {
            if let DataExpressionKind::Variable(variable) = kind {
                variables.push(variable.name().to_string());
            }
            ControlFlow::Continue(Step::Into(context))
        });
        assert_eq!(variables, ["x", "y"]);
    }

    /// The nodes with the number of scopes around them, in the order in which [TermTraverse] visits them, by recursion on
    /// the structure of the term.
    fn preorder(expr: &DataExpressionRef<'_>, scopes: usize, result: &mut Vec<(DataExpression, usize)>) {
        result.push((expr.protect(), scopes));
        match expr.kind() {
            DataExpressionKind::Application(application) => {
                let head = application.arg(0);
                if !is_data_function_symbol(&head) {
                    preorder(&head.into(), scopes, result);
                }
                for argument in application.data_arguments() {
                    preorder(&argument.into(), scopes, result);
                }
            }
            DataExpressionKind::Abstraction(binder) => preorder(&binder.body(), scopes + 1, result),
            DataExpressionKind::WhereClause(clause) => {
                for declaration in clause.declarations().iter() {
                    preorder(&declaration.expression(), scopes, result);
                }
                preorder(&clause.body(), scopes + 1, result);
            }
            DataExpressionKind::Variable(_)
            | DataExpressionKind::FunctionSymbol(_)
            | DataExpressionKind::MachineNumber(_) => {}
        }
    }

    /// Every node is visited once per path to it, with the context of that path. The term has every kind of node, a where
    /// clause with two declarations, an application of a lambda, and a subterm that is shared by two scopes.
    #[test]
    fn test_visit_matches_a_recursive_definition() {
        let variables = AHashSet::from_iter(["x".to_string(), "y".to_string()]);
        let shared = DataExpression::from_string_untyped("g(x, h(y, a))", &variables).unwrap();
        let [x, y] = ["x", "y"].map(DataVariable::new);
        let lambda: DataExpression =
            DataAbstraction::new(BinderType::Lambda, std::slice::from_ref(&x), shared.clone()).into();
        let clause: DataExpression = DataWhereClause::new(
            lambda.clone(),
            &[
                DataWhrDecl::new(x, shared.clone()),
                DataWhrDecl::new(y, MachineNumber::new(7).into()),
            ],
        )
        .into();
        let applied: DataExpression = DataApplication::with_args(&lambda, &[shared.copy()]).into();
        let term: DataExpression =
            DataApplication::with_args(&DataFunctionSymbol::new("f"), &[shared, applied, clause]).into();

        let mut visited = Vec::new();
        let _: Option<Infallible> = term.copy().visit_with(0, |expr, kind, scopes| {
            visited.push((expr.protect(), scopes));
            let inner = match kind {
                DataExpressionKind::Abstraction(_) | DataExpressionKind::WhereClause(_) => scopes + 1,
                _ => scopes,
            };
            ControlFlow::Continue(Step::Into(inner))
        });

        let mut expected = Vec::new();
        preorder(&term.copy(), 0, &mut expected);
        assert_eq!(visited, expected);
    }

    /// The traversal does not recurse, so the depth of a term is not limited by the size of the stack.
    #[test]
    fn test_visit_deep_term() {
        let depth = if cfg!(miri) { 100 } else { 100_000 };
        let f = DataFunctionSymbol::new("f");
        let term: DataExpression = (0..depth).fold(DataVariable::new("x").into(), |term: DataExpression, _| {
            DataApplication::with_args(&f, &[term]).into()
        });

        let leaf = term.copy().visit_with(0, |_expr, kind, level| {
            if let DataExpressionKind::Variable(_) = kind {
                ControlFlow::Break(level)
            } else {
                ControlFlow::Continue(Step::Into(level + 1))
            }
        });
        assert_eq!(leaf, Some(depth));
    }

    #[test]
    fn test_try_visit_stops_at_the_first_error() {
        let term = DataExpression::from_string("f(g(a), b)").unwrap();

        let mut visited = Vec::new();
        let result: Result<Option<()>, &str> = term.copy().try_visit_with((), |expr, _kind, context| {
            visited.push(expr.to_string());
            if expr.to_string() == "g(a)" {
                Err("found g(a)")
            } else {
                Ok(ControlFlow::Continue(Step::Into(context)))
            }
        });

        assert_eq!(result, Err("found g(a)"));
        assert_eq!(visited, ["f(g(a), b)", "g(a)"]);
    }
}
