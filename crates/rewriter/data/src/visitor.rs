use std::collections::HashMap;
use std::hash::BuildHasher;

use merc_aterm::Symb;
use merc_aterm::Term;
use merc_utilities::TermTraverse;

use crate::DataExpression;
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

/// Computes a value for `expr` bottom-up: `fold` is called once for every distinct subterm, with
/// that subterm and the values of its children, in the order in which [TermTraverse] visits them:
/// the head of an application unless it is a function symbol, followed by its arguments; the body
/// of a binder; the values of the declarations of a where clause followed by its body.
///
/// The values are memoised in `cache`, so a subterm that is shared, within `expr` or with the
/// terms of earlier calls that used the same cache, is folded only once. This keeps the work
/// linear in the number of distinct subterms rather than in the size of the tree they unfold to.
/// The traversal uses an explicit stack, so the depth of `expr` is not limited by the call stack.
///
/// # Preconditions
///
/// Every value in `cache` was computed by an earlier call with a `fold` that gives the same
/// results as this one. Clear the cache before using it with another `fold`.
pub fn fold_data_expr<T, S, F>(
    expr: &DataExpressionRef<'_>,
    cache: &mut HashMap<DataExpression, T, S>,
    mut fold: F,
) -> T
where
    T: Clone,
    S: BuildHasher,
    F: FnMut(&DataExpressionRef<'_>, &[T]) -> T,
{
    expr.copy().fold_with(
        (),
        cache,
        |node, ()| node.protect(),
        |_, ()| (),
        |node, _, (), values| fold(node, values.as_slice()),
    )
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;
    use std::convert::Infallible;
    use std::ops::ControlFlow;
    use std::vec::Drain;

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
    use crate::fold_data_expr;
    use crate::is_data_function_symbol;

    /// The children of `f(g(a), b)` are folded before it, left to right.
    #[test]
    fn test_fold_is_bottom_up_and_left_to_right() {
        let term = DataExpression::from_string("f(g(a), b)").unwrap();
        let mut cache = HashMap::new();
        let printed = fold_data_expr(&term.copy(), &mut cache, |expr, children: &[String]| {
            match expr.kind() {
                DataExpressionKind::Application(application) => format!(
                    "{}[{}]",
                    application.data_function_symbol().name().value(),
                    children.join(" ")
                ),
                _ => format!("{expr}"),
            }
        });
        assert_eq!(printed, "f[g[a] b]");
    }

    #[test]
    fn test_fold_visits_shared_subterms_once() {
        // `g(a)` occurs twice, but it is one term.
        let term = DataExpression::from_string("f(g(a), g(a))").unwrap();
        let mut calls = 0;
        let mut cache = HashMap::new();
        let size = fold_data_expr(&term.copy(), &mut cache, |_expr, children: &[usize]| {
            calls += 1;
            1 + children.iter().sum::<usize>()
        });
        assert_eq!(size, 5, "the value is that of the unfolded tree");
        assert_eq!(calls, 3, "f(..), g(a) and a are each folded once");

        // A second call with the same cache folds nothing again.
        fold_data_expr(&term.copy(), &mut cache, |_expr, _children: &[usize]| {
            panic!("every subterm is cached")
        });
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_fold_handles_deep_terms() {
        let mut term = DataExpression::from_string("a").unwrap();
        let f = DataFunctionSymbol::new("f");
        for _ in 0..100_000 {
            term = DataApplication::with_args(&f, &[term]).into();
        }
        let mut cache = HashMap::new();
        let depth = fold_data_expr(&term.copy(), &mut cache, |_expr, children: &[usize]| {
            children.first().map_or(0, |depth| depth + 1)
        });
        assert_eq!(depth, 100_000);
    }

    /// A subterm is folded once for every context in which it occurs, and the values of a where
    /// clause get its outer context.
    #[test]
    fn test_fold_with_context_follows_the_scopes() {
        let x = DataVariable::with_sort("x", SortExpression::bool().copy());
        let clause: DataExpression =
            DataWhereClause::new(x.clone().into(), &[DataWhrDecl::new(x.clone(), x.clone().into())]).into();
        let term: DataExpression =
            DataApplication::with_args(&DataFunctionSymbol::new("f"), &[clause.clone(), x.into()]).into();

        // The context counts the scopes around a node.
        let mut folded = Vec::new();
        let size = term.copy().fold_with(
            0,
            &mut HashMap::new(),
            |node, scopes| (node.protect(), *scopes),
            |kind, scopes| match kind {
                DataExpressionKind::Abstraction(_) | DataExpressionKind::WhereClause(_) => scopes + 1,
                _ => *scopes,
            },
            |node, _, scopes, values: Drain<'_, usize>| {
                folded.push((node.to_string(), scopes));
                1 + values.sum::<usize>()
            },
        );

        assert_eq!(size, 5, "the value is that of the unfolded tree");
        assert_eq!(
            folded,
            [
                ("x".to_string(), 0),
                ("x".to_string(), 1),
                (clause.to_string(), 0),
                (term.to_string(), 0),
            ]
        );
    }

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
