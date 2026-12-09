use std::convert::Infallible;
use std::ops::ControlFlow;

use merc_utilities::BinaryChain;
use merc_utilities::ChainIter;
use merc_utilities::ChainStack;
use merc_utilities::Step;
use merc_utilities::Visit;

use crate::ATermRef;
use crate::DataApplicationRef;
use crate::DataExpression;
use crate::DataExpressionKind;
use crate::DataExpressionRef;
use crate::DataVariable;
use crate::DataVariableRef;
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

/// A top-down traversal over data expressions that threads a context down the term.
///
/// A visitor implements [DataExpressionVisitor::visit_node], which is called with the
/// [DataExpressionKind] of every node and matches on the kinds it cares about; the remaining ones
/// keep descending by returning [Step::Into]. Every call returns a [Visit]: [ControlFlow::Break]
/// stops the traversal, [Step::Prune] skips the children of the node and [Step::Into] descends
/// into them with the given context. [Step::Replace] is uninhabited, since the traversal only
/// inspects terms.
///
/// Terms are maximally shared, so a visitor whose work per node is not trivial should remember
/// the nodes it has seen and prune the repeats, which keeps the traversal linear in the size of
/// the term graph. Every node is a subterm of the visited expression and is passed with its
/// lifetime `'a`.
///
/// The children of a node are the head and the arguments of an application, the body of a
/// binder, and the values of the declarations of a where clause followed by its body. The other
/// kinds have none, so the [Step] returned for them is ignored. The variables bound by binders
/// and where clauses are not visited as variables, only their occurrences are, so a visitor that
/// needs to tell bound occurrences from free ones handles [DataExpressionKind::Abstraction] and
/// [DataExpressionKind::WhereClause] itself.
pub trait DataExpressionVisitor<'a> {
    /// Threaded from a node to its children.
    type Context: Copy;

    /// Produced when the traversal stops early.
    type Break;

    type Error;

    /// Called on every node that is reached, before its children.
    fn visit_node(
        &mut self,
        kind: &DataExpressionKind<'a>,
        context: Self::Context,
    ) -> Visit<Infallible, Self::Context, Self::Break, Self::Error>;

    /// Visits `expr` and, unless [DataExpressionVisitor::visit_node] breaks or prunes, its
    /// subexpressions.
    fn try_visit(
        &mut self,
        expr: &DataExpressionRef<'a>,
        context: Self::Context,
    ) -> Result<Option<Self::Break>, Self::Error> {
        traverse_data(expr, context, |_expr, kind, context| self.visit_node(kind, context))
    }

    /// See [DataExpressionVisitor::try_visit], for visitors that cannot fail.
    fn visit(&mut self, expr: &DataExpressionRef<'a>, context: Self::Context) -> Option<Self::Break>
    where
        Self: DataExpressionVisitor<'a, Error = Infallible>,
    {
        match self.try_visit(expr, context) {
            Ok(result) => result,
            Err(error) => match error {},
        }
    }
}

/// Visits `expr` and its subexpressions top-down, calling `visitor` on every node.
///
/// See [DataExpressionVisitor] for the meaning of the context and the return value; implement
/// that trait directly when the node kinds need to be treated differently.
pub fn try_visit_data_expr<'a, C, T, E, F>(
    expr: &DataExpressionRef<'a>,
    context: C,
    mut visitor: F,
) -> Result<Option<T>, E>
where
    C: Copy,
    F: FnMut(&DataExpressionRef<'a>, C) -> Visit<Infallible, C, T, E>,
{
    traverse_data(expr, context, |expr, _kind, context| visitor(expr, context))
}

/// See [try_visit_data_expr], for visitors that cannot fail.
pub fn visit_data_expr<'a, C, T, F>(expr: &DataExpressionRef<'a>, context: C, mut visitor: F) -> Option<T>
where
    C: Copy,
    F: FnMut(&DataExpressionRef<'a>, C) -> ControlFlow<T, Step<Infallible, C>>,
{
    match try_visit_data_expr::<C, T, Infallible, _>(expr, context, |expr, context| Ok(visitor(expr, context))) {
        Ok(result) => result,
        Err(error) => match error {},
    }
}

/// The single traversal behind [DataExpressionVisitor] and [try_visit_data_expr]. It keeps its
/// own worklist rather than using the call stack, so long chains such as those produced by
/// quantifier enumeration are traversed without overflowing it.
fn traverse_data<'a, C, T, E, F>(expr: &DataExpressionRef<'a>, context: C, mut visitor: F) -> Result<Option<T>, E>
where
    C: Copy,
    F: FnMut(&DataExpressionRef<'a>, &DataExpressionKind<'a>, C) -> Visit<Infallible, C, T, E>,
{
    let mut stack: Vec<(DataExpressionRef<'a>, C)> = vec![(*expr, context)];

    while let Some((expr, context)) = stack.pop() {
        let kind = expr.kind();
        let context = match visitor(&expr, &kind, context)? {
            ControlFlow::Break(result) => return Ok(Some(result)),
            ControlFlow::Continue(Step::Prune) => continue,
            ControlFlow::Continue(Step::Replace(replacement)) => match replacement {},
            ControlFlow::Continue(Step::Into(context)) => context,
        };

        // The children are pushed in reverse, so that they are visited left to right.
        let term: ATermRef<'a> = *expr;
        match kind {
            DataExpressionKind::Variable(_)
            | DataExpressionKind::FunctionSymbol(_)
            | DataExpressionKind::MachineNumber(_)
            | DataExpressionKind::UntypedIdentifier(_) => {}
            DataExpressionKind::Application(_) => {
                // The head is the first argument of the term, so it is visited before the arguments.
                for index in (0..term.get_head_symbol().arity()).rev() {
                    stack.push((subterm(term, index).into(), context));
                }
            }
            DataExpressionKind::Abstraction(_) => stack.push((subterm(term, 2).into(), context)),
            DataExpressionKind::WhereClause(_) => {
                stack.push((subterm(term, 0).into(), context));
                for (_, value) in where_declarations(term).into_iter().rev() {
                    stack.push((value.into(), context));
                }
            }
        }
    }

    Ok(None)
}

/// A top-down traversal over PBES expressions that threads a context down the expression.
///
/// The same as [DataExpressionVisitor], but over the PBES operators. Data expressions are leaves:
/// use a [DataExpressionVisitor] on [PbesExpressionKind::Data] to look inside them. The arguments
/// of an instantiation are not visited either. The operands of a node are those of a negation,
/// a conjunction, a disjunction or an implication, and the body of a quantifier.
pub trait PbesExpressionVisitor<'a> {
    /// Threaded from a node to its operands.
    type Context: Copy;

    /// Produced when the traversal stops early.
    type Break;

    type Error;

    /// Called on every node that is reached, before its operands.
    fn visit_node(
        &mut self,
        kind: &PbesExpressionKind<'a>,
        context: Self::Context,
    ) -> Visit<Infallible, Self::Context, Self::Break, Self::Error>;

    /// Visits `expr` and, unless [PbesExpressionVisitor::visit_node] breaks or prunes, its
    /// operands.
    fn try_visit(
        &mut self,
        expr: &PbesExpressionRef<'a>,
        context: Self::Context,
    ) -> Result<Option<Self::Break>, Self::Error> {
        traverse_pbes(expr, context, |_expr, kind, context| self.visit_node(kind, context))
    }

    /// See [PbesExpressionVisitor::try_visit], for visitors that cannot fail.
    fn visit(&mut self, expr: &PbesExpressionRef<'a>, context: Self::Context) -> Option<Self::Break>
    where
        Self: PbesExpressionVisitor<'a, Error = Infallible>,
    {
        match self.try_visit(expr, context) {
            Ok(result) => result,
            Err(error) => match error {},
        }
    }
}

/// Visits `expr` and its subexpressions top-down, calling `visitor` on every node.
///
/// See [PbesExpressionVisitor] for the meaning of the context and the return value; implement
/// that trait directly when the node kinds need to be treated differently.
pub fn try_visit_pbes_expr<'a, C, T, E, F>(
    expr: &PbesExpressionRef<'a>,
    context: C,
    mut visitor: F,
) -> Result<Option<T>, E>
where
    C: Copy,
    F: FnMut(&PbesExpressionRef<'a>, C) -> Visit<Infallible, C, T, E>,
{
    traverse_pbes(expr, context, |expr, _kind, context| visitor(expr, context))
}

/// See [try_visit_pbes_expr], for visitors that cannot fail.
pub fn visit_pbes_expr<'a, C, T, F>(expr: &PbesExpressionRef<'a>, context: C, mut visitor: F) -> Option<T>
where
    C: Copy,
    F: FnMut(&PbesExpressionRef<'a>, C) -> ControlFlow<T, Step<Infallible, C>>,
{
    match try_visit_pbes_expr::<C, T, Infallible, _>(expr, context, |expr, context| Ok(visitor(expr, context))) {
        Ok(result) => result,
        Err(error) => match error {},
    }
}

/// The single traversal behind [PbesExpressionVisitor] and [try_visit_pbes_expr], with its own
/// worklist like [traverse_data].
fn traverse_pbes<'a, C, T, E, F>(expr: &PbesExpressionRef<'a>, context: C, mut visitor: F) -> Result<Option<T>, E>
where
    C: Copy,
    F: FnMut(&PbesExpressionRef<'a>, &PbesExpressionKind<'a>, C) -> Visit<Infallible, C, T, E>,
{
    let mut stack: Vec<(PbesExpressionRef<'a>, C)> = vec![(*expr, context)];

    while let Some((expr, context)) = stack.pop() {
        let kind = expr.kind();
        let context = match visitor(&expr, &kind, context)? {
            ControlFlow::Break(result) => return Ok(Some(result)),
            ControlFlow::Continue(Step::Prune) => continue,
            ControlFlow::Continue(Step::Replace(replacement)) => match replacement {},
            ControlFlow::Continue(Step::Into(context)) => context,
        };

        // The operands, pushed in reverse so that they are visited left to right.
        let operands: &[usize] = match kind {
            PbesExpressionKind::Instantiation(_) | PbesExpressionKind::Data(_) => &[],
            PbesExpressionKind::Not(_) => &[0],
            PbesExpressionKind::And(_) | PbesExpressionKind::Or(_) | PbesExpressionKind::Imp(_) => &[1, 0],
            PbesExpressionKind::Forall(_) | PbesExpressionKind::Exists(_) => &[1],
        };
        let term: ATermRef<'a> = *expr;
        stack.extend(operands.iter().map(|&index| (subterm(term, index).into(), context)));
    }

    Ok(None)
}

/// Returns the propositional variable instantiations in `expr`, in order, once per occurrence.
pub fn pbes_expression_pvi(expr: &PbesExpressionRef<'_>) -> Vec<PbesPropositionalVariableInstantiation> {
    let mut result = Vec::new();
    visit_pbes_expr(expr, (), |expr, ()| {
        if let PbesExpressionKind::Instantiation(instantiation) = expr.kind() {
            result.push(instantiation.protect());
        }
        ControlFlow::<Infallible, _>::Continue(Step::Into(()))
    });
    result
}

/// Appends the variables occurring in `expr` to `result`, in order, once per occurrence.
fn push_variable_occurrences(expr: &DataExpressionRef<'_>, result: &mut Vec<DataVariable>) {
    visit_data_expr(expr, (), |expr, ()| {
        if let DataExpressionKind::Variable(variable) = expr.kind() {
            result.push(variable.protect());
        }
        ControlFlow::<Infallible, _>::Continue(Step::Into(()))
    });
}

/// Returns the variables occurring in `expr`, in order, once per occurrence. The variables
/// declared by a binder or where clause are only listed where they occur.
pub fn variable_occurrences_data_expression(expr: &DataExpressionRef<'_>) -> Vec<DataVariable> {
    let mut result = Vec::new();
    push_variable_occurrences(expr, &mut result);
    result
}

/// Returns the variables occurring in the data expressions and instantiation arguments of
/// `expr`, in order, once per occurrence.
pub fn variable_occurrences_pbes_expression(expr: &PbesExpressionRef<'_>) -> Vec<DataVariable> {
    struct Occurrences {
        result: Vec<DataVariable>,
    }

    impl<'a> PbesExpressionVisitor<'a> for Occurrences {
        type Context = ();
        type Break = Infallible;
        type Error = Infallible;

        fn visit_node(
            &mut self,
            kind: &PbesExpressionKind<'a>,
            (): (),
        ) -> Visit<Infallible, (), Infallible, Infallible> {
            match kind {
                PbesExpressionKind::Data(expr) => push_variable_occurrences(expr, &mut self.result),
                PbesExpressionKind::Instantiation(instantiation) => {
                    for argument in instantiation.arguments().iter() {
                        push_variable_occurrences(&argument.copy(), &mut self.result);
                    }
                }
                _ => {}
            }
            Ok(ControlFlow::Continue(Step::Into(())))
        }
    }

    let mut occurrences = Occurrences { result: Vec::new() };
    occurrences.visit(expr, ());
    occurrences.result
}

/// Returns the free variables of `expr`, in order, once per occurrence: the occurrences bound by
/// an enclosing binder or where clause are skipped.
pub fn free_variables_data_expression(expr: &DataExpressionRef<'_>) -> Vec<DataVariable> {
    /// The context is the innermost scope, an index into `scopes`, which forms a linked list of
    /// the variables bound around the visited node.
    struct FreeVariables {
        scopes: Vec<(DataVariable, Option<usize>)>,
        result: Vec<DataVariable>,
    }

    impl FreeVariables {
        fn bind(&mut self, variable: DataVariable, scope: Option<usize>) -> Option<usize> {
            self.scopes.push((variable, scope));
            Some(self.scopes.len() - 1)
        }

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

    impl<'a> DataExpressionVisitor<'a> for FreeVariables {
        type Context = Option<usize>;
        type Break = Infallible;
        type Error = Infallible;

        fn visit_node(
            &mut self,
            kind: &DataExpressionKind<'a>,
            mut scope: Option<usize>,
        ) -> Visit<Infallible, Option<usize>, Infallible, Infallible> {
            match kind {
                DataExpressionKind::Variable(variable) => {
                    if !self.is_bound(variable, scope) {
                        self.result.push(variable.protect());
                    }
                }
                DataExpressionKind::Abstraction(binder) => {
                    for variable in binder.variables() {
                        scope = self.bind(variable, scope);
                    }
                }
                DataExpressionKind::WhereClause(clause) => {
                    // The declared values are in the enclosing scope, only the body is in the scope
                    // of the declared variables, so the two are visited here with different contexts.
                    let declarations = where_declarations(**clause);
                    for (_, value) in &declarations {
                        self.visit(&(*value).into(), scope);
                    }
                    let mut body_scope = scope;
                    for (variable, _) in declarations {
                        body_scope = self.bind(variable.protect().into(), body_scope);
                    }
                    self.visit(&subterm(**clause, 0).into(), body_scope);
                    return Ok(ControlFlow::Continue(Step::Prune));
                }
                _ => {}
            }
            Ok(ControlFlow::Continue(Step::Into(scope)))
        }
    }

    let mut visitor = FreeVariables {
        scopes: Vec::new(),
        result: Vec::new(),
    };
    visitor.visit(expr, None);
    visitor.result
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
    use merc_utilities::Visit;

    use crate::ATerm;
    use crate::DataExpression;
    use crate::DataExpressionKind;
    use crate::DataExpressionRef;
    use crate::DataExpressionVisitor;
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
    use crate::try_visit_data_expr;
    use crate::variable_occurrences_data_expression;
    use crate::variable_occurrences_pbes_expression;
    use crate::visit_data_expr;
    use crate::visit_pbes_expr;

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
        let result = visit_data_expr(&DataExpressionRef::from(formula.copy()), (), |expr, ()| {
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
        let result = visit_data_expr(&DataExpressionRef::from(formula.copy()), (), |expr, ()| {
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
        visit_data_expr(&DataExpressionRef::from(formula.copy()), (), |expr, ()| {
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
        visit_data_expr(&DataExpressionRef::from(formula.copy()), 0, |expr, depth| {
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
            try_visit_data_expr(&DataExpressionRef::from(formula.copy()), (), |expr, ()| {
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

    /// Counts the variables bound by binders above each variable occurrence; the context is the
    /// number of enclosing binders.
    #[test]
    fn test_data_expression_visitor_trait() {
        struct BinderDepth {
            variables: Vec<(String, usize)>,
        }

        impl<'a> DataExpressionVisitor<'a> for BinderDepth {
            type Context = usize;
            type Break = Infallible;
            type Error = Infallible;

            fn visit_node(
                &mut self,
                kind: &DataExpressionKind<'a>,
                binders: usize,
            ) -> Visit<Infallible, usize, Infallible, Infallible> {
                match kind {
                    DataExpressionKind::Variable(variable) => {
                        self.variables.push((variable.protect().to_string(), binders));
                        Ok(ControlFlow::Continue(Step::Into(binders)))
                    }
                    DataExpressionKind::Abstraction(_) => Ok(ControlFlow::Continue(Step::Into(binders + 1))),
                    _ => Ok(ControlFlow::Continue(Step::Into(binders))),
                }
            }
        }

        let formula = formula("V");
        let mut visitor = BinderDepth { variables: Vec::new() };
        assert_eq!(visitor.visit(&DataExpressionRef::from(formula.copy()), 0), None);
        assert_eq!(
            visitor.variables,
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
        visit_data_expr(&term.copy(), (), |expr, ()| {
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
        let head = visit_data_expr(&term.copy(), (), |expr, ()| {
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
        visit_pbes_expr(&formula.copy(), 0, |expr, depth| {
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
        visit_pbes_expr(&formula.copy(), (), |expr, ()| {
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
        let first = visit_pbes_expr(&formula.copy(), (), |expr, ()| {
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
