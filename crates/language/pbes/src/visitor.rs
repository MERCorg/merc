use std::collections::HashMap;
use std::hash::BuildHasher;
use std::hash::Hash;

use merc_aterm::ATermList;
use merc_data::DataExpressionRef;
use merc_data::DataVariable;
use merc_utilities::TermTraverse;

use crate::PbesExpression;
use crate::PbesExpressionRef;
use crate::PbesKind;
use crate::PropositionalVariableInstantiationRef;

/// The children of a node are its PBES operands, left to right. Constants, data expressions and
/// instantiations are leaves, so the step returned for them is ignored; the arguments of an
/// instantiation are not visited either. Visit a data expression of [PbesKind::Data] on its own to
/// look inside it.
impl<'a> TermTraverse for PbesExpressionRef<'a> {
    type Kind = PbesKind<'a>;

    fn classify(&self) -> PbesKind<'a> {
        self.kind()
    }

    fn push_children<C: Copy>(&self, kind: PbesKind<'a>, _outer: C, inner: C, stack: &mut Vec<(Self, C)>) {
        match kind {
            PbesKind::True | PbesKind::False | PbesKind::Data(_) | PbesKind::Instantiation(_) => {}
            PbesKind::Not(body) | PbesKind::Forall(_, body) | PbesKind::Exists(_, body) => stack.push((body, inner)),
            PbesKind::And(lhs, rhs) | PbesKind::Or(lhs, rhs) | PbesKind::Imp(lhs, rhs) => {
                stack.push((lhs, inner));
                stack.push((rhs, inner));
            }
        }
    }
}

/// The shape of a PBES expression whose operands have been replaced by the values folded from
/// them; see [fold_pbes_expr].
pub enum PbesFold<'a, T> {
    True,
    False,
    /// A Boolean data expression other than the constants `true` and `false`.
    Data(DataExpressionRef<'a>),
    Instantiation(PropositionalVariableInstantiationRef<'a>),
    Not(T),
    And(T, T),
    Or(T, T),
    Imp(T, T),
    Forall(ATermList<DataVariable>, T),
    Exists(ATermList<DataVariable>, T),
}

/// Computes a value for `expr` bottom-up: `fold` is called once for every distinct subexpression,
/// with that subexpression and its shape with the operands replaced by their values.
///
/// The values are memoised in `cache`, so a subexpression that is shared, within `expr` or with
/// the expressions of earlier calls that used the same cache, is folded only once. This keeps the
/// work linear in the size of the term graph rather than of the tree it unfolds to.
///
/// # Preconditions
///
/// Every value in `cache` was computed by an earlier call with a `fold` that gives the same
/// results as this one. Clear the cache before using it with another `fold`.
pub fn fold_pbes_expr<T, S, F>(
    expr: &PbesExpressionRef<'_>,
    cache: &mut HashMap<PbesExpression, T, S>,
    mut fold: F,
) -> T
where
    T: Clone,
    S: BuildHasher,
    F: FnMut(&PbesExpressionRef<'_>, PbesFold<'_, T>) -> T,
{
    fold_in(
        expr,
        (),
        cache,
        |expr, _| expr.protect(),
        |_, ()| (),
        |expr, node, ()| fold(expr, node),
    )
}

/// [fold_pbes_expr] for a value that also depends on a context, such as the variables bound by
/// the enclosing quantifiers: `enter` gives the context of the operands of a node from its kind
/// and its own context, and `fold` receives the context of the subexpression it folds.
///
/// The values are memoised per subexpression and context, so a subexpression is folded once for
/// every context in which it occurs.
///
/// # Preconditions
///
/// Every value in `cache` was computed by an earlier call with an `enter` and a `fold` that give
/// the same results as these. Clear the cache before using it with others.
pub fn fold_pbes_expr_in_context<C, T, S, E, F>(
    expr: &PbesExpressionRef<'_>,
    context: C,
    cache: &mut HashMap<(PbesExpression, C), T, S>,
    enter: E,
    fold: F,
) -> T
where
    C: Clone + Eq + Hash,
    T: Clone,
    S: BuildHasher,
    E: FnMut(&PbesKind<'_>, C) -> C,
    F: FnMut(&PbesExpressionRef<'_>, PbesFold<'_, T>, C) -> T,
{
    fold_in(
        expr,
        context,
        cache,
        |expr, context| (expr.protect(), context.clone()),
        enter,
        fold,
    )
}

/// The single fold behind [fold_pbes_expr] and [fold_pbes_expr_in_context], which memoises the
/// value of a subexpression in a context under `key` of both.
fn fold_in<C, K, T, S, G, E, F>(
    expr: &PbesExpressionRef<'_>,
    context: C,
    cache: &mut HashMap<K, T, S>,
    key: G,
    mut enter: E,
    mut fold: F,
) -> T
where
    C: Clone,
    K: Eq + Hash,
    T: Clone,
    S: BuildHasher,
    G: Fn(&PbesExpressionRef<'_>, &C) -> K,
    E: FnMut(&PbesKind<'_>, C) -> C,
    F: FnMut(&PbesExpressionRef<'_>, PbesFold<'_, T>, C) -> T,
{
    // A post-order traversal with an explicit stack: a node is pushed again, with the context of
    // its operands, below its operands, so that it is folded once all of them have been.
    let mut stack = vec![(expr.copy(), context.clone(), None)];
    while let Some((expr, context, inner)) = stack.pop() {
        let node_key = key(&expr, &context);
        if cache.contains_key(&node_key) {
            continue;
        }

        // A leaf has no operands to wait for, so it is folded right away.
        if inner.is_none()
            && let [Some(lhs), rhs] = operands(expr.kind())
        {
            let inner = enter(&expr.kind(), context.clone());
            stack.push((expr, context, Some(inner.clone())));
            stack.extend(rhs.map(|rhs| (rhs, inner.clone(), None)));
            stack.push((lhs, inner, None));
            continue;
        }

        let value = |operand: PbesExpressionRef<'_>| {
            let inner = inner
                .as_ref()
                .expect("a node with operands is folded after expanding them");
            cache[&key(&operand, inner)].clone()
        };
        let node = match expr.kind() {
            PbesKind::True => PbesFold::True,
            PbesKind::False => PbesFold::False,
            PbesKind::Data(data) => PbesFold::Data(data),
            PbesKind::Instantiation(instantiation) => PbesFold::Instantiation(instantiation),
            PbesKind::Not(body) => PbesFold::Not(value(body)),
            PbesKind::And(lhs, rhs) => PbesFold::And(value(lhs), value(rhs)),
            PbesKind::Or(lhs, rhs) => PbesFold::Or(value(lhs), value(rhs)),
            PbesKind::Imp(lhs, rhs) => PbesFold::Imp(value(lhs), value(rhs)),
            PbesKind::Forall(variables, body) => PbesFold::Forall(variables, value(body)),
            PbesKind::Exists(variables, body) => PbesFold::Exists(variables, value(body)),
        };
        let value = fold(&expr, node, context);
        cache.insert(node_key, value);
    }

    cache[&key(expr, &context)].clone()
}

/// The PBES operands directly below a node of the given shape, left to right.
fn operands(kind: PbesKind<'_>) -> [Option<PbesExpressionRef<'_>>; 2] {
    match kind {
        PbesKind::True | PbesKind::False | PbesKind::Data(_) | PbesKind::Instantiation(_) => [None, None],
        PbesKind::Not(body) | PbesKind::Forall(_, body) | PbesKind::Exists(_, body) => [Some(body), None],
        PbesKind::And(lhs, rhs) | PbesKind::Or(lhs, rhs) | PbesKind::Imp(lhs, rhs) => [Some(lhs), Some(rhs)],
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;
    use std::convert::Infallible;
    use std::ops::ControlFlow;

    use merc_utilities::Step;
    use merc_utilities::TermTraverse;

    use crate::Pbes;
    use crate::PbesExpression;
    use crate::PbesExpressionRef;
    use crate::PbesFold;
    use crate::PbesKind;
    use crate::fold_pbes_expr;
    use crate::fold_pbes_expr_in_context;

    /// The formula that `text` describes, over the propositional variables `X`, `Y` and `Z`.
    fn formula(text: &str) -> PbesExpression {
        let pbes = Pbes::from_text(&format!("pbes mu A = {text}; mu X = X; mu Y = Y; mu Z = Z; init A;")).unwrap();
        pbes.equations[0].formula.clone()
    }

    const EXAMPLE: &str = "(X && Y) || !Z";

    #[test]
    #[cfg_attr(miri, ignore)] // Parsing and type checking are too slow under miri.
    fn test_visit_order_is_left_to_right() {
        let mut names = Vec::new();
        let result: Option<Infallible> = formula(EXAMPLE).copy().visit(|_expr, kind| {
            if let PbesKind::Instantiation(instantiation) = kind {
                names.push(instantiation.name().value().to_string());
            }
            ControlFlow::Continue(())
        });

        assert!(result.is_none());
        assert_eq!(names, ["X", "Y", "Z"]);
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Parsing and type checking are too slow under miri.
    fn test_visit_breaks_early() {
        let mut visited = 0;
        let found = formula(EXAMPLE).copy().visit_with((), |expr, _kind, context| {
            visited += 1;
            if format!("{expr}") == "Y" {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(Step::Into(context))
            }
        });

        assert!(found.is_some());
        assert_eq!(visited, 4, "expected ||, &&, X and Y to be visited");
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Parsing and type checking are too slow under miri.
    fn test_visit_prunes_and_threads_context() {
        // The context is the depth of the node; everything below the `&&` is skipped.
        let mut depths = Vec::new();
        let result: Option<Infallible> =
            formula(EXAMPLE)
                .copy()
                .visit_with(0, |expr: &PbesExpressionRef<'_>, _kind, depth| {
                    depths.push((format!("{expr}"), depth));
                    if format!("{expr}") == "X && Y" {
                        ControlFlow::Continue(Step::Prune)
                    } else {
                        ControlFlow::Continue(Step::Into(depth + 1))
                    }
                });

        assert!(result.is_none());
        assert_eq!(
            depths,
            [
                ("(X && Y) || !Z".to_string(), 0),
                ("X && Y".to_string(), 1),
                ("!Z".to_string(), 1),
                ("Z".to_string(), 2),
            ]
        );
    }

    /// Every distinct subexpression is folded once, operands before the node that contains them,
    /// and the cache is reused by later folds.
    #[test]
    #[cfg_attr(miri, ignore)] // Parsing and type checking are too slow under miri.
    fn test_fold_is_bottom_up_and_memoised() {
        let shared = formula("X && Y");
        let expr = formula("(X && Y) || !(X && Y)");

        let mut folded = Vec::new();
        let mut cache = HashMap::new();
        let size = |expr: &PbesExpressionRef<'_>, node: PbesFold<'_, usize>, folded: &mut Vec<String>| {
            folded.push(format!("{expr}"));
            match node {
                PbesFold::True | PbesFold::False | PbesFold::Data(_) | PbesFold::Instantiation(_) => 1,
                PbesFold::Not(body) | PbesFold::Forall(_, body) | PbesFold::Exists(_, body) => body + 1,
                PbesFold::And(lhs, rhs) | PbesFold::Or(lhs, rhs) | PbesFold::Imp(lhs, rhs) => lhs + rhs + 1,
            }
        };

        // The size of the tree, even though `shared` is folded only once.
        let result = fold_pbes_expr(&expr.copy(), &mut cache, |expr, node| size(expr, node, &mut folded));
        assert_eq!(result, 8);
        assert_eq!(folded, ["X", "Y", "X && Y", "!(X && Y)", "(X && Y) || !(X && Y)"]);

        folded.clear();
        let result = fold_pbes_expr(&shared.copy(), &mut cache, |expr, node| size(expr, node, &mut folded));
        assert_eq!(result, 3);
        assert!(folded.is_empty());
    }

    /// A subexpression is folded once for every context it occurs in, with the context that
    /// `enter` gives below its ancestors.
    #[test]
    #[cfg_attr(miri, ignore)] // Parsing and type checking are too slow under miri.
    fn test_fold_in_context_is_memoised_per_context() {
        let expr = formula("(X && (exists d: Bool . X)) && (exists d: Bool . X)");

        // The context is the number of quantifiers around a subexpression.
        let mut folded = Vec::new();
        let mut cache = HashMap::new();
        let enter = |kind: &PbesKind<'_>, depth: usize| match kind {
            PbesKind::Forall(..) | PbesKind::Exists(..) => depth + 1,
            _ => depth,
        };
        fold_pbes_expr_in_context(&expr.copy(), 0, &mut cache, enter, |expr, _node, depth| {
            folded.push((format!("{expr}"), depth));
        });

        assert_eq!(
            folded,
            [
                ("X".to_string(), 0),
                ("X".to_string(), 1),
                (formula("exists d: Bool . X").to_string(), 0),
                (formula("X && (exists d: Bool . X)").to_string(), 0),
                (format!("{expr}"), 0),
            ]
        );
    }
}
