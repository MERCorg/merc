use std::collections::HashMap;
use std::hash::BuildHasher;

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
    fn push_children<C: Copy>(&self, _outer: C, inner: C, stack: &mut Vec<(Self, C)>) {
        stack.extend(
            operands(self.kind())
                .into_iter()
                .flatten()
                .map(|operand| (operand, inner)),
        );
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
    // A post-order traversal with an explicit stack: a node is pushed again, marked as expanded,
    // below its operands, so that it is folded once all of them have been.
    let mut stack = vec![(expr.copy(), false)];
    while let Some((expr, expanded)) = stack.pop() {
        let key = expr.protect();
        if cache.contains_key(&key) {
            continue;
        }

        // A leaf has no operands to wait for, so it is folded right away.
        if !expanded && let [Some(lhs), rhs] = operands(expr.kind()) {
            stack.push((expr, true));
            stack.extend(rhs.map(|rhs| (rhs, false)));
            stack.push((lhs, false));
            continue;
        }

        let value = |operand: PbesExpressionRef<'_>| cache[&operand.protect()].clone();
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
        let value = fold(&expr, node);
        cache.insert(key, value);
    }

    cache[&expr.protect()].clone()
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

    use crate::PbesExpression;
    use crate::PbesExpressionRef;
    use crate::PbesFold;
    use crate::PbesKind;
    use crate::PropositionalVariableInstantiation;
    use crate::fold_pbes_expr;

    fn instantiation(name: &str) -> PbesExpression {
        PropositionalVariableInstantiation::new(name, &[]).into()
    }

    /// `(X && Y) || !Z`
    fn example() -> PbesExpression {
        PbesExpression::or(
            &PbesExpression::and(&instantiation("X"), &instantiation("Y")),
            &PbesExpression::not(&instantiation("Z")),
        )
    }

    #[test]
    fn test_visit_order_is_left_to_right() {
        let mut names = Vec::new();
        let result: Option<Infallible> = example().copy().visit(|expr| {
            if let PbesKind::Instantiation(instantiation) = expr.kind() {
                names.push(instantiation.name().value().to_string());
            }
            ControlFlow::Continue(())
        });

        assert!(result.is_none());
        assert_eq!(names, ["X", "Y", "Z"]);
    }

    #[test]
    fn test_visit_breaks_early() {
        let mut visited = 0;
        let found = example().copy().visit_with((), |expr, context| {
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
    fn test_visit_prunes_and_threads_context() {
        // The context is the depth of the node; everything below the `&&` is skipped.
        let mut depths = Vec::new();
        let result: Option<Infallible> = example().copy().visit_with(0, |expr: &PbesExpressionRef<'_>, depth| {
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
    fn test_fold_is_bottom_up_and_memoised() {
        let shared = PbesExpression::and(&instantiation("X"), &instantiation("Y"));
        let expr = PbesExpression::or(&shared, &PbesExpression::not(&shared));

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
}
