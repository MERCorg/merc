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
    use merc_utilities::Step;
    use merc_utilities::TermTraverse;

    use crate::BinderType;
    use crate::DataAbstraction;
    use crate::DataExpression;
    use crate::DataExpressionKind;
    use crate::DataExpressionRef;
    use crate::DataVariable;
    use crate::DataWhereClause;
    use crate::DataWhrDecl;
    use crate::SortExpression;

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
}
