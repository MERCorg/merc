use std::convert::Infallible;
use std::ops::ControlFlow;

use merc_utilities::BinaryChain;
use merc_utilities::ChainIter;
use merc_utilities::ChainStack;
use merc_utilities::Step;
use merc_utilities::TermTraverse;

use crate::ATermRef;
use crate::DataApplicationRef;
use crate::DataExpression;
use crate::DataExpressionKind;
use crate::DataExpressionRef;
use crate::DataVariable;
use crate::PbesExpression;
use crate::PbesExpressionKind;
use crate::PbesExpressionRef;
use crate::PbesPropositionalVariableInstantiation;
use crate::is_pbes_and;
use crate::is_pbes_or;

/// The `index`-th argument of `term`, borrowed for as long as `term` is.
fn subterm<'a>(term: ATermRef<'a>, index: usize) -> ATermRef<'a> {
    // SAFETY: the argument is a subterm of `term`, which is live for 'a, so it is live for 'a too.
    unsafe { ATermRef::new(term.arg(index).address()) }
}

/// The `(variable, value)` pairs declared by the where clause `clause`, in order.
fn where_declarations<'a>(clause: ATermRef<'a>) -> Vec<(ATermRef<'a>, ATermRef<'a>)> {
    // The declarations form a list of `DataVarIdInit(variable, value)`.
    let mut declarations = Vec::new();
    let mut list = subterm(clause, 1);
    while !list.is_empty_list() {
        let declaration = subterm(list, 0);
        declarations.push((subterm(declaration, 0), subterm(declaration, 1)));
        list = subterm(list, 1);
    }
    declarations
}

/// The children of a node are the head and the arguments of an application, the body of a
/// binder, and the values of the declarations of a where clause followed by its body. The other
/// kinds have none, so the step returned for them is ignored.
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
        let term: ATermRef<'a> = **self;
        match kind {
            DataExpressionKind::Variable(_)
            | DataExpressionKind::FunctionSymbol(_)
            | DataExpressionKind::MachineNumber(_)
            | DataExpressionKind::UntypedIdentifier(_) => {}
            DataExpressionKind::Application(_) => {
                // The head is the first argument of the term, so it is visited before the arguments.
                stack.extend((0..term.get_head_symbol().arity()).map(|index| (subterm(term, index).into(), inner)));
            }
            DataExpressionKind::Abstraction(_) => stack.push((subterm(term, 2).into(), inner)),
            DataExpressionKind::WhereClause(_) => {
                // The values are outside the scope of the declarations.
                stack.extend(
                    where_declarations(term)
                        .into_iter()
                        .map(|(_, value)| (value.into(), outer)),
                );
                stack.push((subterm(term, 0).into(), inner));
            }
        }
    }
}

/// The children of a node are the operands of a negation, a conjunction, a disjunction or an
/// implication, and the body of a quantifier. Data expressions are leaves: visit the data
/// expression of [PbesExpressionKind::Data] on its own to look inside it. The arguments of an
/// instantiation are not visited either.
impl<'a> TermTraverse for PbesExpressionRef<'a> {
    type Kind = PbesExpressionKind<'a>;

    fn classify(&self) -> PbesExpressionKind<'a> {
        self.kind()
    }

    fn push_children<C: Copy>(&self, kind: PbesExpressionKind<'a>, _outer: C, inner: C, stack: &mut Vec<(Self, C)>) {
        let operands: &[usize] = match kind {
            PbesExpressionKind::Instantiation(_) | PbesExpressionKind::Data(_) => &[],
            PbesExpressionKind::Not(_) => &[0],
            PbesExpressionKind::And(_) | PbesExpressionKind::Or(_) | PbesExpressionKind::Imp(_) => &[0, 1],
            PbesExpressionKind::Forall(_) | PbesExpressionKind::Exists(_) => &[1],
        };
        let term: ATermRef<'a> = **self;
        stack.extend(operands.iter().map(|&index| (subterm(term, index).into(), inner)));
    }
}

/// Returns the propositional variable instantiations in `expr`, in order, once per occurrence.
pub fn pbes_expression_pvi(expr: &PbesExpressionRef<'_>) -> Vec<PbesPropositionalVariableInstantiation> {
    let mut result = Vec::new();
    let _: Option<Infallible> = expr.visit(|_expr, kind| {
        if let PbesExpressionKind::Instantiation(instantiation) = kind {
            result.push(instantiation.protect());
        }
        ControlFlow::Continue(())
    });
    result
}

/// Appends the variables occurring in `expr` to `result`, in order, once per occurrence.
fn push_variable_occurrences(expr: DataExpressionRef<'_>, result: &mut Vec<DataVariable>) {
    let _: Option<Infallible> = expr.visit(|_expr, kind| {
        if let DataExpressionKind::Variable(variable) = kind {
            result.push(variable.protect());
        }
        ControlFlow::Continue(())
    });
}

/// Returns the variables occurring in `expr`, in order, once per occurrence. The variables
/// declared by a binder or where clause are only listed where they occur.
pub fn variable_occurrences_data_expression(expr: &DataExpressionRef<'_>) -> Vec<DataVariable> {
    let mut result = Vec::new();
    push_variable_occurrences(*expr, &mut result);
    result
}

/// Returns the variables occurring in the data expressions and instantiation arguments of
/// `expr`, in order, once per occurrence.
pub fn variable_occurrences_pbes_expression(expr: &PbesExpressionRef<'_>) -> Vec<DataVariable> {
    let mut result = Vec::new();
    let _: Option<Infallible> = expr.visit(|_expr, kind| {
        match kind {
            PbesExpressionKind::Data(expr) => push_variable_occurrences(*expr, &mut result),
            PbesExpressionKind::Instantiation(instantiation) => {
                for argument in instantiation.arguments().iter() {
                    push_variable_occurrences(argument.copy(), &mut result);
                }
            }
            _ => {}
        }
        ControlFlow::Continue(())
    });
    result
}

/// Returns the free variables of `expr`, in order, once per occurrence: the occurrences bound by
/// an enclosing binder or where clause are skipped.
pub fn free_variables_data_expression(expr: &DataExpressionRef<'_>) -> Vec<DataVariable> {
    // The context is the innermost scope, an index into `scopes`, which forms a linked list of
    // the variables bound around the visited node.
    let mut scopes: Vec<(DataVariable, Option<usize>)> = Vec::new();
    let mut result = Vec::new();

    let _: Option<Infallible> = expr.visit_with(None, |_expr, kind, mut scope: Option<usize>| {
        match kind {
            DataExpressionKind::Variable(variable) => {
                let bound = std::iter::successors(scope, |&index| scopes[index].1)
                    .any(|index| scopes[index].0.copy() == *variable);
                if !bound {
                    result.push(variable.protect());
                }
            }
            DataExpressionKind::Abstraction(binder) => {
                for variable in binder.variables() {
                    scopes.push((variable, scope));
                    scope = Some(scopes.len() - 1);
                }
            }
            // The traversal passes this scope only to the body, the values stay outside it.
            DataExpressionKind::WhereClause(clause) => {
                for (variable, _) in where_declarations(**clause) {
                    scopes.push((variable.protect().into(), scope));
                    scope = Some(scopes.len() - 1);
                }
            }
            _ => {}
        }
        ControlFlow::Continue(Step::Into(scope))
    });

    result
}

/// The binary connective whose chain is flattened.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PbesConnective {
    And,
    Or,
}

impl PbesConnective {
    /// Whether `term` is an application of this connective.
    fn matches(self, term: &ATermRef<'_>) -> bool {
        match self {
            PbesConnective::And => is_pbes_and(term),
            PbesConnective::Or => is_pbes_or(term),
        }
    }
}

/// A reusable worklist for flattening [`PbesConnective`] chains with [`ChainIter`].
///
/// It is empty between traversals, so the `'static` lifetime lets it live in a long-lived
/// per-thread context; each traversal borrows it for the lifetime of the chain it walks.
pub type PbesFlattenStack = ChainStack<PbesExpressionRef<'static>>;

impl<'a> BinaryChain for PbesExpressionRef<'a> {
    type Op = PbesConnective;

    /// Allocates nothing and, in particular, protects nothing: both operands are subterms of
    /// `self`, which the caller already holds live.
    fn binary_operands(&self, op: PbesConnective) -> Option<(Self, Self)> {
        let term: ATermRef<'a> = (*self).into();
        if !op.matches(&term) {
            return None;
        }

        // SAFETY: the arguments are subterms of `term`, which is live for 'a, so they are live
        // for 'a too.
        let (lhs, rhs) = unsafe {
            (
                ATermRef::new(term.arg(0).address()),
                ATermRef::new(term.arg(1).address()),
            )
        };
        Some((lhs.into(), rhs.into()))
    }
}

/// Appends every non-`&&` leaf of a nested AND chain to `out`, reusing the buffer.
pub fn flatten_pbes_and_into(expr: PbesExpressionRef<'_>, out: &mut Vec<PbesExpression>) {
    let mut stack = PbesFlattenStack::new();
    out.extend(ChainIter::new(expr, PbesConnective::And, &mut stack).map(|leaf| leaf.protect()));
}

/// Appends every non-`||` leaf of a nested OR chain to `out`, reusing the buffer.
pub fn flatten_pbes_or_into(expr: PbesExpressionRef<'_>, out: &mut Vec<PbesExpression>) {
    let mut stack = PbesFlattenStack::new();
    out.extend(ChainIter::new(expr, PbesConnective::Or, &mut stack).map(|leaf| leaf.protect()));
}

/// Recursively collects the arguments of a nested application chain where `is_op` matches,
/// flattening any depth of nesting. Intermediate matching applications are not included.
pub fn flatten_associative<F>(expr: &DataExpressionRef<'_>, mut is_op: F) -> Vec<DataExpression>
where
    F: FnMut(&DataExpressionRef<'_>) -> bool,
{
    let mut result = Vec::new();
    collect_flat(expr, &mut is_op, &mut result);
    result
}

fn collect_flat<F>(expr: &DataExpressionRef<'_>, is_op: &mut F, out: &mut Vec<DataExpression>)
where
    F: FnMut(&DataExpressionRef<'_>) -> bool,
{
    if is_op(expr) {
        for arg in DataApplicationRef::from(expr.copy()).data_arguments() {
            let owned = DataExpression::new(arg.protect());
            collect_flat(&owned.copy(), is_op, out);
        }
    } else {
        out.push(expr.copy().protect());
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;
    use std::convert::Infallible;
    use std::ops::ControlFlow;

    use merc_utilities::Step;
    use merc_utilities::TermTraverse;

    use crate::ATerm;
    use crate::DataExpression;
    use crate::DataExpressionKind;
    use crate::DataExpressionRef;
    use crate::DataVariable;
    use crate::Pbes;
    use crate::PbesExpression;
    use crate::PbesExpressionRef;
    use crate::PbesPropositionalVariableInstantiation;
    use crate::Symbol;
    use crate::free_variables_data_expression;
    use crate::is_abstraction;
    use crate::is_function_symbol;
    use crate::is_pbes_forall;
    use crate::is_pbes_propositional_variable_instantiation;
    use crate::is_variable;
    use crate::pbes_expression_pvi;
    use crate::variable_occurrences_data_expression;
    use crate::variable_occurrences_pbes_expression;

    #[test]
    fn test_variable_occurrences_under_binder() {
        // The variables bound by `exists` are only listed where they occur in the body.
        assert_eq!(
            data_occurrences("U"),
            ["x: Nat", "i: Nat", "j: Nat", "i: Nat", "j: Nat"]
        );
        assert_eq!(data_free_variables("U"), ["i: Nat", "j: Nat", "i: Nat", "j: Nat"]);
    }

    #[test]
    fn test_variable_occurrences_shadowed_binder() {
        assert_eq!(data_occurrences("V"), ["z: Nat", "i: Nat", "i: Nat", "j: Nat"]);
        // The inner `i` is bound by `exists`, the outer one is free.
        assert_eq!(data_free_variables("V"), ["i: Nat", "j: Nat"]);
    }

    #[test]
    fn test_variable_occurrences_where_clause() {
        // The declared values come first, then the body.
        assert_eq!(
            data_occurrences("W"),
            ["y: Nat", "j: Nat", "i: Nat", "y: Nat", "j: Nat"]
        );
        // The `y` in the declared value is the free parameter, the `y` in the body is the declared one.
        assert_eq!(data_free_variables("W"), ["y: Nat", "j: Nat", "i: Nat", "j: Nat"]);
    }

    #[test]
    fn test_variable_occurrences_lambda_head() {
        // The head of an application can be any expression, here a lambda; it comes before the
        // arguments.
        assert_eq!(data_occurrences("Y"), ["x: Nat", "i: Nat", "j: Nat", "i: Nat"]);
        assert_eq!(data_free_variables("Y"), ["i: Nat", "j: Nat", "i: Nat"]);
    }

    #[test]
    fn test_pbes_variable_occurrences() {
        // Data leaves and instantiation arguments, left to right; quantified variables only where
        // they occur.
        assert_eq!(
            pbes_occurrences("X"),
            [
                "m: Nat", "n: Nat", "m: Nat", "n: Nat", "n: Nat", "k: Nat", "n: Nat", "n: Nat", "b: Bool", "b: Bool"
            ]
        );
        assert_eq!(pbes_occurrences("Z"), ["n: Nat", "n: Nat", "k: Nat", "l: Nat"]);
        assert_eq!(
            pbes_occurrences("U"),
            ["x: Nat", "i: Nat", "j: Nat", "i: Nat", "j: Nat"]
        );
    }

    #[test]
    fn test_pvis_nested() {
        assert_eq!(pvis("X"), ["Y(m + n, n)", "Y(k, n)", "X(n, b)"]);
        assert_eq!(pvis("Z"), ["Z(n)", "Z(n + 1)", "Z(k + l)"]);
        assert_eq!(pvis("U"), [] as [&str; 0]);
    }

    #[test]
    fn test_shared_subterm_is_listed_per_occurrence() {
        // `S(n + n)` is one shared term that occurs three times.
        assert_eq!(pvis("S"), ["S(n + n)", "S(n + n)", "S(n + n)"]);
        assert_eq!(pbes_occurrences("S"), ["n: Nat"; 8]);
    }

    #[test]
    fn test_visit_data_expr_order() {
        let formula = formula("Y");
        let mut visited = Vec::new();
        let result = DataExpressionRef::from(formula.copy()).visit_with((), |expr, _kind, ()| {
            visited.push(print_data(expr));
            ControlFlow::<Infallible, _>::Continue(Step::Into(()))
        });
        assert_eq!(result, None);
        assert_eq!(
            visited,
            [
                "(lambda x: Nat. x + i)(j) > i",
                ">",
                "(lambda x: Nat. x + i)(j)",
                "lambda x: Nat. x + i",
                "x + i",
                "+",
                "x",
                "i",
                "j",
                "i"
            ]
        );
    }

    #[test]
    fn test_visit_data_expr_break() {
        let formula = formula("Y");
        let mut visited = 0;
        let result = DataExpressionRef::from(formula.copy()).visit_with((), |expr, _kind, ()| {
            visited += 1;
            if is_variable(expr) {
                ControlFlow::Break(print_data(expr))
            } else {
                ControlFlow::Continue(Step::Into(()))
            }
        });
        assert_eq!(result.as_deref(), Some("x"));
        assert_eq!(visited, 7);
    }

    #[test]
    fn test_visit_data_expr_prune() {
        let formula = formula("Y");
        let mut variables = Vec::new();
        DataExpressionRef::from(formula.copy()).visit_with((), |expr, _kind, ()| {
            if is_abstraction(expr) {
                return ControlFlow::<Infallible, _>::Continue(Step::Prune);
            }
            if is_variable(expr) {
                variables.push(print_data(expr));
            }
            ControlFlow::Continue(Step::Into(()))
        });
        assert_eq!(variables, ["j", "i"]);
    }

    #[test]
    fn test_visit_data_expr_context_is_depth() {
        let formula = formula("Y");
        let mut variables = Vec::new();
        DataExpressionRef::from(formula.copy()).visit_with(0, |expr, _kind, depth| {
            if is_variable(expr) {
                variables.push((print_data(expr), depth));
            }
            ControlFlow::<Infallible, _>::Continue(Step::Into(depth + 1))
        });
        assert_eq!(
            variables,
            [
                ("x".to_string(), 4),
                ("i".to_string(), 4),
                ("j".to_string(), 2),
                ("i".to_string(), 1)
            ]
        );
    }

    #[test]
    fn test_try_visit_data_expr_error() {
        let formula = formula("Y");
        let mut visited = Vec::new();
        let result: Result<Option<Infallible>, String> =
            DataExpressionRef::from(formula.copy()).try_visit_with((), |expr, _kind, ()| {
                visited.push(print_data(expr));
                if is_abstraction(expr) {
                    Err(format!("binder {}", print_data(expr)))
                } else {
                    Ok(ControlFlow::Continue(Step::Into(())))
                }
            });
        assert_eq!(result, Err("binder lambda x: Nat. x + i".to_string()));
        assert_eq!(visited.len(), 4);
    }

    /// The context is the number of binders above each variable occurrence.
    #[test]
    fn test_visit_data_expr_threads_binder_depth() {
        let formula = formula("V");
        let mut variables = Vec::new();
        let result: Option<Infallible> =
            DataExpressionRef::from(formula.copy()).visit_with(0, |_expr, kind, binders| {
                match kind {
                    DataExpressionKind::Variable(variable) => variables.push((variable.protect().to_string(), binders)),
                    DataExpressionKind::Abstraction(_) => return ControlFlow::Continue(Step::Into(binders + 1)),
                    _ => {}
                }
                ControlFlow::Continue(Step::Into(binders))
            });
        assert_eq!(result, None);
        assert_eq!(
            variables,
            [
                ("z: Nat".to_string(), 1),
                ("i: Nat".to_string(), 1),
                ("i: Nat".to_string(), 2),
                ("j: Nat".to_string(), 2)
            ]
        );
    }

    #[test]
    fn test_visit_data_expr_prunes_shared_chain() {
        let depth = 100_000;
        let term = shared_chain(depth);

        // Pruning the subterms seen before visits every distinct subterm once: the applications,
        // `+` and `n`; every application has three children.
        let mut seen = HashSet::new();
        let mut calls = 0;
        let mut variables = 0;
        term.copy().visit_with((), |expr, _kind, ()| {
            calls += 1;
            if !seen.insert(expr.address()) {
                return ControlFlow::<Infallible, _>::Continue(Step::Prune);
            }
            if is_variable(expr) {
                variables += 1;
            }
            ControlFlow::Continue(Step::Into(()))
        });
        assert_eq!(seen.len(), depth + 2);
        assert_eq!(calls, 1 + 3 * depth);
        assert_eq!(variables, 1);

        // The first function symbol is the head of the outermost application, found without
        // walking the rest of the chain.
        let mut calls = 0;
        let head = term.copy().visit_with((), |expr, _kind, ()| {
            calls += 1;
            if is_function_symbol(expr) {
                ControlFlow::Break(print_data(expr))
            } else {
                ControlFlow::Continue(Step::Into(()))
            }
        });
        assert_eq!(head.as_deref(), Some("+"));
        assert_eq!(calls, 2);
    }

    #[test]
    fn test_visit_pbes_expr_order_prune_and_context() {
        let formula = formula("X");
        let mut visited = Vec::new();
        formula.copy().visit_with(0, |expr, _kind, depth| {
            visited.push((print_pbes(expr), depth));
            ControlFlow::<Infallible, _>::Continue(Step::Into(depth + 1))
        });
        assert_eq!(
            visited,
            [
                (
                    "(forall m: Nat. val(m < n) && Y(m + n, n)) && (exists k: Nat. Y(k, n) || !X(n, b)) && val(b)",
                    0
                ),
                ("forall m: Nat. val(m < n) && Y(m + n, n)", 1),
                ("val(m < n) && Y(m + n, n)", 2),
                ("m < n", 3),
                ("Y(m + n, n)", 3),
                ("(exists k: Nat. Y(k, n) || !X(n, b)) && val(b)", 1),
                ("exists k: Nat. Y(k, n) || !X(n, b)", 2),
                ("Y(k, n) || !X(n, b)", 3),
                ("Y(k, n)", 4),
                ("!X(n, b)", 4),
                ("X(n, b)", 5),
                ("b", 2),
            ]
            .map(|(expr, depth)| (expr.to_string(), depth))
        );

        // Skipping the quantifiers leaves the instantiation below `!` and the data leaf `b`.
        let mut visited = Vec::new();
        formula.copy().visit_with((), |expr, _kind, ()| {
            if is_pbes_forall(expr) {
                return ControlFlow::<Infallible, _>::Continue(Step::Prune);
            }
            visited.push(print_pbes(expr));
            ControlFlow::Continue(Step::Into(()))
        });
        assert_eq!(
            visited,
            [
                "(forall m: Nat. val(m < n) && Y(m + n, n)) && (exists k: Nat. Y(k, n) || !X(n, b)) && val(b)",
                "(exists k: Nat. Y(k, n) || !X(n, b)) && val(b)",
                "exists k: Nat. Y(k, n) || !X(n, b)",
                "Y(k, n) || !X(n, b)",
                "Y(k, n)",
                "!X(n, b)",
                "X(n, b)",
                "b",
            ]
        );
    }

    #[test]
    fn test_visit_pbes_expr_break() {
        let formula = formula("Z");
        let mut calls = 0;
        let first = formula.copy().visit_with((), |expr, _kind, ()| {
            calls += 1;
            if is_pbes_propositional_variable_instantiation(expr) {
                ControlFlow::Break(print_pbes(expr))
            } else {
                ControlFlow::Continue(Step::Into(()))
            }
        });
        assert_eq!(first.as_deref(), Some("Z(n)"));
        assert_eq!(calls, 3);
    }

    /// One equation per case; a right-hand side is looked up by the name of its equation. A
    /// right-hand side `val(e)` is the data expression `e`.
    const SPEC: &str = "
pbes
  nu X(n: Nat, b: Bool) = (forall m: Nat. val(m < n) && Y(m + n, n)) && ((exists k: Nat. Y(k, n) || !X(n, b)) && val(b));
  mu Y(i: Nat, j: Nat) = val((lambda x: Nat. x + i)(j) > i);
  mu U(i: Nat, j: Nat) = val((exists x: Nat. x + i > j) && i < j);
  nu W(i: Nat, j: Nat, y: Nat) = val(i + y < j whr y = y + j end);
  nu V(i: Nat, j: Nat) = val(forall z: Nat. z < i || (exists i: Nat. i < j));
  nu S(n: Nat) = (S(n + n) && S(n + n)) || (S(n + n) && val(n + n > 0));
  mu Z(n: Nat) = (Z(n) => !Z(n + 1)) || (exists k: Nat. forall l: Nat. Z(k + l));
  nu P(n: Nat) = val(n + n > 0);
init X(0, true);
";

    /// The right-hand side of the equation for `name` in [SPEC].
    fn formula(name: &str) -> PbesExpression {
        let pbes = Pbes::from_text(SPEC).unwrap();
        pbes.equations()
            .iter()
            .find(|equation| equation.variable().name().str() == name)
            .unwrap_or_else(|| panic!("no equation for {name}"))
            .formula()
    }

    fn names(variables: Vec<DataVariable>) -> Vec<String> {
        variables.iter().map(|variable| variable.to_string()).collect()
    }

    fn instantiations(pvis: Vec<PbesPropositionalVariableInstantiation>) -> Vec<String> {
        pvis.into_iter()
            .map(|pvi| PbesExpression::from(pvi).to_string())
            .collect()
    }

    fn data_occurrences(name: &str) -> Vec<String> {
        let formula = formula(name);
        names(variable_occurrences_data_expression(&DataExpressionRef::from(
            formula.copy(),
        )))
    }

    fn data_free_variables(name: &str) -> Vec<String> {
        let formula = formula(name);
        names(free_variables_data_expression(&DataExpressionRef::from(formula.copy())))
    }

    fn pbes_occurrences(name: &str) -> Vec<String> {
        names(variable_occurrences_pbes_expression(&formula(name).copy()))
    }

    fn pvis(name: &str) -> Vec<String> {
        instantiations(pbes_expression_pvi(&formula(name).copy()))
    }

    fn print_data(expr: &DataExpressionRef<'_>) -> String {
        expr.protect().pretty_print()
    }

    fn print_pbes(expr: &PbesExpressionRef<'_>) -> String {
        expr.protect().to_string()
    }

    /// `t(0) = n` and `t(k + 1) = t(k) + t(k)`: a chain of `depth` shared applications that unfolds to
    /// a tree with `2^depth` leaves.
    fn shared_chain(depth: usize) -> DataExpression {
        let formula = formula("P");
        // `n + n > 0` is `DataAppl(>, n + n, 0)` and `n + n` is `DataAppl(+, n, n)`.
        let sum = formula.arg(1);
        let plus = sum.arg(0).protect();
        let mut term: ATerm = sum.arg(1).protect();
        let application = Symbol::new("DataAppl", 3);
        for _ in 0..depth {
            term = ATerm::with_args(&application, &[plus.copy(), term.copy(), term.copy()]);
        }
        DataExpression::from(term)
    }
}
