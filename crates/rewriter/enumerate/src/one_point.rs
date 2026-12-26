#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::ops::ControlFlow;

use merc_data::BoolConnective;
use merc_data::BoolKind;
use merc_data::DataExpression;
use merc_data::DataExpressionKind;
use merc_data::DataExpressionRef;
use merc_data::DataVariable;
use merc_sabre::Rewriter;
use merc_sabre::utilities::VecSubstitution;
use merc_utilities::ChainIter;
use merc_utilities::ChainStack;
use merc_utilities::TermTraverse;

use crate::QuantifierKind;
use crate::binding::BindingArena;
use crate::binding::BindingChain;
use crate::binding::BindingGuard;
use crate::binding::SingleSubstitution;

/// Applies the one-point rule to a fixpoint, for a quantifier of `kind` over `vars`, or a `sum` as
/// [`QuantifierKind::Exists`]. The rule eliminates a variable that a top-level (dis)equation
/// fixes to a term that does not mention it.
///
/// The [`Enumerator`](crate::Enumerator) never applies the rule itself, so this
/// is a preprocessing step for the caller.
///
/// `condition` is the goal body to search for one-point (dis)equations over
/// `vars`, rewritten to its residual form in place.
///
/// `condition` must already be in normal form, so that the `e` of a matched
/// equation can be substituted without rewriting it again.
///
/// Returns the variables that were not eliminated, in `vars` order, and the
/// substitution of the eliminated variables, in `vars` order, by their values.
/// No value mentions an eliminated variable, but a value may mention a remaining
/// one, as `n` in the value of `m` for `m == n`. The caller applies the
/// substitution with [`Rewriter::rewrite_with`] to the other terms in the
/// scope of `vars`, such as the assignments of a summand.
pub fn simplify_one_point<R: Rewriter>(
    rewriter: &mut R,
    kind: QuantifierKind,
    vars: &[DataVariable],
    condition: &mut DataExpression,
) -> (Vec<DataVariable>, VecSubstitution) {
    let mut arena = BindingArena::default();
    let arguments = &mut arena.arguments;
    arena.chain.write(|guard| {
        let (remaining, residual, bindings) =
            apply_one_point_rule(rewriter, guard, vars.to_vec(), condition.clone(), kind);
        *condition = residual;

        // The value of a binding may mention a variable that is bound after
        // it, as `m := n` before `n := 5`, so the values are resolved along the
        // chain. The remaining variables may occur in the values.
        let eliminated: Vec<DataVariable> = vars.iter().filter(|v| !remaining.contains(v)).cloned().collect();
        let mut values = Vec::with_capacity(eliminated.len());
        BindingArena::resolve(guard, rewriter, arguments, bindings, &eliminated, &mut values);
        debug_assert!(
            values.iter().all(|value| !mentions_any(&value.copy(), &eliminated)),
            "an eliminated variable occurs in the value of another"
        );

        (remaining, eliminated.into_iter().zip(values).collect())
    })
}

/// Applies the one-point rule for `kind` to `(vars, body)` to a fixpoint:
/// repeatedly finds a top-level (dis)equation `x == e` / `e == x` fixing one of
/// the still-unbound variables to a term that does not mention it, binds
/// `x := e` directly instead of enumerating its sort, and rewrites the residual
/// body under that binding. The term `e` may mention the other unbound
/// variables, as in `m == n`, which a communication creates.
///
/// Returns the narrowed variable list, the rewritten residual body, and the
/// accumulated bindings. The value of a binding mentions no variable bound
/// before it, but may mention one bound after it.
///
/// `body` must already be in normal form: every subterm of a normal form is
/// itself one, which is what makes the `e` side of a matched (dis)equation
/// usable directly as a substitution image without re-rewriting it.
fn apply_one_point_rule<R: Rewriter>(
    rewriter: &mut R,
    guard: &mut BindingGuard<'_, '_>,
    mut vars: Vec<DataVariable>,
    mut body: DataExpression,
    kind: QuantifierKind,
) -> (Vec<DataVariable>, DataExpression, BindingChain) {
    let mut bindings = BindingChain::default();

    while let Some((variable, value)) = find_one_point_equation(&vars, &body, kind) {
        let position = vars
            .iter()
            .position(|v| *v == variable)
            .expect("find_one_point_equation only returns variables from `vars`");
        vars.remove(position);

        bindings = BindingArena::extend(guard, bindings, &variable.copy(), &value.copy());
        body = rewriter.rewrite_with(&body, &SingleSubstitution::new(variable.copy(), value.copy()));
    }

    (vars, body, bindings)
}

/// Finds the first top-level (dis)equation of `body` fixing some `x ∈ vars` to
/// a term `e` that does not mention `x`, and returns `(x, e)`. Which connective is split on, and which shape counts, is decided
/// by `kind`.
fn find_one_point_equation<'a>(
    vars: &[DataVariable],
    body: &'a DataExpression,
    kind: QuantifierKind,
) -> Option<(DataVariable, DataExpression)> {
    let equation = |term: DataExpressionRef<'a>| match term.bool_kind() {
        BoolKind::Equal(lhs, rhs) => Some((lhs, rhs)),
        _ => None,
    };

    // The connective whose operands are searched: a conjunct of an existential, or a disjunct of a
    // universal, quantifier.
    let connective = match kind {
        QuantifierKind::Exists => BoolConnective::And,
        QuantifierKind::Forall => BoolConnective::Or,
    };

    let mut storage = ChainStack::<DataExpressionRef<'a>>::new();
    for term in ChainIter::new(body.copy(), connective, &mut storage) {
        let sides = match (kind, term.bool_kind()) {
            (QuantifierKind::Exists, _) => equation(term),
            // The shapes that deny an equality: `e1 != e2`, `e1 == e2 => φ` and `!(e1 == e2)`.
            (QuantifierKind::Forall, BoolKind::NotEqual(lhs, rhs)) => Some((lhs, rhs)),
            (QuantifierKind::Forall, BoolKind::Implies(operand, _) | BoolKind::Not(operand)) => equation(operand),
            (QuantifierKind::Forall, _) => None,
        };

        let Some((lhs, rhs)) = sides else {
            continue;
        };

        for (side, other) in [(&lhs, &rhs), (&rhs, &lhs)] {
            let DataExpressionKind::Variable(variable) = side.kind() else {
                continue;
            };

            if vars.iter().any(|v| v.copy() == variable) && !mentions_any(other, &[variable.protect()]) {
                return Some((variable.protect(), other.protect()));
            }
        }
    }
    None
}

/// Returns whether `term` mentions any variable in `vars`.
fn mentions_any(term: &DataExpressionRef<'_>, vars: &[DataVariable]) -> bool {
    term.copy()
        .visit_distinct(&mut HashSet::new(), |_expr, kind| {
            if let DataExpressionKind::Variable(variable) = kind
                && vars.iter().any(|v| v.copy() == *variable)
            {
                return ControlFlow::Break(());
            }
            ControlFlow::Continue(())
        })
        .is_some()
}

#[cfg(test)]
mod tests {
    use merc_data::BasicSort;
    use merc_data::BoolKind;
    use merc_data::DataApplication;
    use merc_data::DataExpression;
    use merc_data::DataExpressionKind;
    use merc_data::DataExpressionRef;
    use merc_data::DataFunctionSymbol;
    use merc_data::DataVariable;
    use merc_data::SortExpression;
    use merc_data::is_bool_literal;
    use merc_lowering::lower_data_specification;
    use merc_sabre::BoundRewriter;
    use merc_sabre::InnerRewriter;
    use merc_sabre::RewriteSpecification;
    use merc_sabre::Rule;
    use merc_sabre::SabreRewriter;
    use merc_syntax::DataExpr;
    use merc_syntax::DataExprBinaryOp;
    use merc_syntax::DataExprUnaryOp;
    use merc_syntax::IdDecl;
    use merc_syntax::Sort;
    use merc_syntax::SortExpressionKind;
    use merc_syntax::UntypedDataSpecification;
    use merc_typecheck::DataSpecification;
    use merc_utilities::Span;
    use merc_utilities::random_test;
    use rand::RngExt;
    use rand::rngs::StdRng;

    use super::mentions_any;
    use super::simplify_one_point;
    use crate::QuantifierKind;

    fn d_sort() -> SortExpression {
        SortExpression::from(BasicSort::new("D"))
    }

    fn constant(name: &str) -> DataExpression {
        DataFunctionSymbol::with_sort(name, d_sort().copy()).into()
    }

    fn variable(name: &str) -> DataVariable {
        DataVariable::with_sort(name, d_sort().copy())
    }

    fn equal<L: Into<DataExpression>, R: Into<DataExpression>>(lhs: L, rhs: R) -> DataExpression {
        DataExpression::equal(&d_sort(), &lhs.into(), &rhs.into())
    }

    /// `f(argument)` for a function `f: D -> D`.
    fn f<T: Into<DataExpression>>(argument: T) -> DataExpression {
        let symbol = DataFunctionSymbol::with_signature("f", &[d_sort()], &d_sort());
        DataApplication::with_args(&symbol, &[argument.into()]).into()
    }

    /// A small, hand-built rewrite system standing in for the `==`/`&&`
    /// fragment of the `Bool` prelude: `eq(x, x) = true`, `and(true, y) = y`,
    /// `and(false, y) = false`.
    fn rewriter() -> SabreRewriter {
        let x = variable("x");
        let y: DataExpression = DataVariable::with_sort("y", SortExpression::bool().copy()).into();

        let spec = RewriteSpecification::new(vec![
            Rule::new(equal(x.clone(), x), DataExpression::bool_literal(true)),
            Rule::new(DataExpression::and(&DataExpression::bool_literal(true), &y), y.clone()),
            Rule::new(
                DataExpression::and(&DataExpression::bool_literal(false), &y),
                DataExpression::bool_literal(false),
            ),
        ]);
        SabreRewriter::new(&spec)
    }

    /// Applies [simplify_one_point], and returns the remaining variables, the residual condition, and the eliminated
    /// variables with their values.
    fn simplify(
        kind: QuantifierKind,
        vars: &[DataVariable],
        mut condition: DataExpression,
    ) -> (Vec<DataVariable>, DataExpression, Vec<(DataVariable, DataExpression)>) {
        let rewriter = rewriter();
        let mut context = rewriter.create_context();
        let mut rewriter = BoundRewriter::new(&rewriter, &mut context);
        let (remaining, eliminated) = simplify_one_point(&mut rewriter, kind, vars, &mut condition);
        let values = eliminated
            .variables()
            .iter()
            .cloned()
            .zip(eliminated.values().iter().cloned());
        (remaining, condition, values.collect())
    }

    /// The shapes of a universal quantifier that fix `n`: `∀n. (n != five || φ(n))`, also with the inequality written as
    /// a negation or an implication, is `φ(five)`.
    #[test]
    fn test_universal_binds_a_denied_equality() {
        let n = variable("n");
        let five = constant("five");
        let phi = |term: DataExpression| equal(f(term), constant("six"));
        let shape = |index: usize, term: DataExpression| match index {
            0 => DataExpression::or(
                &DataExpression::negation(&equal(term.clone(), five.clone())),
                &phi(term),
            ),
            1 => DataExpression::or(&DataExpression::not_equal(&d_sort(), &term, &five), &phi(term)),
            _ => DataExpression::implies(&equal(term.clone(), five.clone()), &phi(term)),
        };

        for index in 0..3 {
            let body = shape(index, n.clone().into());
            let (remaining, residual, eliminated) = simplify(QuantifierKind::Forall, std::slice::from_ref(&n), body);

            assert!(remaining.is_empty(), "shape {index} must bind `n`");
            assert_eq!(eliminated, [(n.clone(), five.clone())]);
            let rewriter = rewriter();
            let expected = rewriter.rewrite(&mut rewriter.create_context(), &shape(index, five.clone()));
            assert_eq!(residual, expected);
        }
    }

    /// `n == five` as a conjunct does not fix `n` in a universal quantifier, nor `!(n == five)` as a disjunct in an
    /// existential one: binding `n` would turn a false quantifier true, and the other way around.
    #[test]
    fn test_shape_of_the_other_quantifier_is_ignored() {
        let n = variable("n");
        let equation = equal(n.clone(), constant("five"));
        let other = equal(f(n.clone()), constant("six"));

        for (kind, body) in [
            (QuantifierKind::Forall, DataExpression::and(&equation, &other)),
            (
                QuantifierKind::Exists,
                DataExpression::or(&DataExpression::negation(&equation), &other),
            ),
        ] {
            let (remaining, residual, eliminated) = simplify(kind, std::slice::from_ref(&n), body.clone());
            assert_eq!(remaining, std::slice::from_ref(&n));
            assert_eq!(residual, body);
            assert!(eliminated.is_empty());
        }
    }

    #[test]
    fn test_existential_binds_an_equality_on_either_side() {
        let n = variable("n");
        for equation in [equal(n.clone(), constant("five")), equal(constant("five"), n.clone())] {
            let body = DataExpression::and(&equation, &equal(f(n.clone()), constant("six")));
            let (remaining, residual, eliminated) = simplify(QuantifierKind::Exists, std::slice::from_ref(&n), body);

            assert!(remaining.is_empty());
            assert_eq!(residual, equal(f(constant("five")), constant("six")));
            assert_eq!(eliminated, [(n.clone(), constant("five"))]);
        }
    }

    #[test]
    fn test_remaining_variables_keep_their_order() {
        // Only `n` is fixed in `∃n, k, m. n == five && f(k) == f(m)`.
        let (n, k, m) = (variable("n"), variable("k"), variable("m"));
        let other = equal(f(k.clone()), f(m.clone()));
        let body = DataExpression::and(&equal(n.clone(), constant("five")), &other);

        let vars = [n.clone(), k.clone(), m.clone()];
        let (remaining, residual, eliminated) = simplify(QuantifierKind::Exists, &vars, body);
        assert_eq!(remaining, [k, m]);
        assert_eq!(residual, other);
        assert_eq!(eliminated, [(n, constant("five"))]);
    }

    #[test]
    fn test_self_referential_conjunct_is_not_a_one_point_rule() {
        // `n == f(n)` mentions `n` on both sides; binding it would be circular.
        let n = variable("n");
        let body = equal(n.clone(), f(n.clone()));

        let (remaining, residual, eliminated) =
            simplify(QuantifierKind::Exists, std::slice::from_ref(&n), body.clone());
        assert_eq!(remaining, [n]);
        assert_eq!(residual, body);
        assert!(eliminated.is_empty());
    }

    /// `m == n` binds `m` to the other bound variable `n`, which `n == five` then binds, so the
    /// value of `m` is resolved to `five`; with `k` left, `m == k` keeps `k` in the value.
    #[test]
    fn test_bound_variables_are_eliminated_in_terms_of_each_other() {
        let (n, m, k) = (variable("n"), variable("m"), variable("k"));

        let body = DataExpression::and(&equal(m.clone(), n.clone()), &equal(n.clone(), constant("five")));
        let (remaining, residual, eliminated) = simplify(QuantifierKind::Exists, &[n.clone(), m.clone()], body);
        assert!(remaining.is_empty());
        assert_eq!(residual, DataExpression::bool_literal(true));
        assert_eq!(eliminated, [(n, constant("five")), (m.clone(), constant("five"))]);

        let body = equal(m.clone(), k.clone());
        let (remaining, residual, eliminated) = simplify(QuantifierKind::Exists, &[m.clone(), k.clone()], body);
        assert_eq!(remaining, std::slice::from_ref(&k));
        assert_eq!(residual, DataExpression::bool_literal(true));
        assert_eq!(eliminated, [(m, k.into())]);
    }

    /// A value may mention a variable that is not quantified, such as that of an enclosing quantifier.
    #[test]
    fn test_value_may_mention_a_free_variable() {
        let (n, x) = (variable("n"), variable("x"));
        let body = equal(n.clone(), f(x.clone()));

        let (remaining, residual, eliminated) = simplify(QuantifierKind::Exists, std::slice::from_ref(&n), body);
        assert!(remaining.is_empty());
        assert_eq!(residual, DataExpression::bool_literal(true));
        assert_eq!(eliminated, [(n, f(x))]);
    }

    /// The variables of the random conditions, of which the last one is never quantified.
    const VARIABLES: [&str; 4] = ["n", "m", "k", "free"];

    /// The elements of `D` in the interpretation of [value_of].
    const ELEMENTS: [&str; 3] = ["a", "b", "c"];

    /// A random expression of sort `D`.
    fn random_term(rng: &mut StdRng) -> DataExpr {
        let leaf = DataExpr::id(if rng.random_bool(0.7) {
            VARIABLES[rng.random_range(0..VARIABLES.len())]
        } else {
            ELEMENTS[rng.random_range(0..ELEMENTS.len())]
        });
        if rng.random_bool(0.3) {
            DataExpr::call("f", vec![leaf])
        } else {
            leaf
        }
    }

    /// A random condition of at most the given depth.
    fn random_condition(rng: &mut StdRng, depth: usize) -> DataExpr {
        let operator = match rng.random_range(0..if depth == 0 { 2 } else { 6 }) {
            0 => return DataExpr::binary(DataExprBinaryOp::Equal, random_term(rng), random_term(rng)),
            1 => return DataExpr::binary(DataExprBinaryOp::NotEqual, random_term(rng), random_term(rng)),
            2 => return DataExpr::unary(DataExprUnaryOp::Negation, random_condition(rng, depth - 1)),
            3 => DataExprBinaryOp::Conj,
            4 => DataExprBinaryOp::Disj,
            _ => DataExprBinaryOp::Implies,
        };
        let lhs = random_condition(rng, depth - 1);
        DataExpr::binary(operator, lhs, random_condition(rng, depth - 1))
    }

    /// Random bodies of a quantifier of the given kind, over [VARIABLES]: equations of the shape that
    /// fixes a variable, next to an arbitrary condition. One specification declares all of them, since
    /// type checking it takes the most time.
    fn random_bodies(rng: &mut StdRng, count: usize) -> Vec<(QuantifierKind, DataExpression)> {
        let mut untyped = UntypedDataSpecification::parse("sort D; map a, b, c: D; f: D -> D;").unwrap();
        let mut kinds = Vec::new();
        for index in 0..count {
            let (kind, connective, equation) = if rng.random() {
                (QuantifierKind::Exists, DataExprBinaryOp::Conj, DataExprBinaryOp::Equal)
            } else {
                (
                    QuantifierKind::Forall,
                    DataExprBinaryOp::Disj,
                    DataExprBinaryOp::NotEqual,
                )
            };
            let mut body = random_condition(rng, 2);
            for _ in 0..rng.random_range(0..4) {
                let fixed = DataExpr::binary(equation.clone(), random_term(rng), random_term(rng));
                body = DataExpr::binary(connective.clone(), fixed, body);
            }

            let variables = VARIABLES.map(|name| {
                let sort = SortExpressionKind::Reference("D".to_string()).into();
                IdDecl::new(name.to_string(), sort, Span::default())
            });
            let bool_sort = SortExpressionKind::Simple(Sort::Bool).into();
            untyped.define(&format!("body{index}"), variables.to_vec(), bool_sort, body);
            kinds.push(kind);
        }

        let spec = lower_data_specification(&DataSpecification::from_untyped(untyped).unwrap());
        let bodies = spec
            .equations()
            .iter()
            .filter(|equation| equation.lhs().to_string().starts_with("body"))
            .map(|equation| equation.rhs().protect());
        let bodies: Vec<(QuantifierKind, DataExpression)> = kinds.into_iter().zip(bodies).collect();
        assert_eq!(bodies.len(), count);
        bodies
    }

    /// The value of a term of sort `D`, as an index in [ELEMENTS], given the values of [VARIABLES]. The function `f`
    /// maps every element to the next one.
    fn value_of(term: &DataExpressionRef<'_>, assignment: &[usize; 4]) -> usize {
        let index = |names: &[&str], name: &str| names.iter().position(|n| *n == name).expect("the name is known");
        match term.kind() {
            DataExpressionKind::Variable(variable) => assignment[index(&VARIABLES, variable.name())],
            DataExpressionKind::FunctionSymbol(symbol) => index(&ELEMENTS, symbol.name().value()),
            _ => (value_of(&term.data_arg(0), assignment) + 1) % ELEMENTS.len(),
        }
    }

    /// Whether a condition holds given the values of [VARIABLES].
    fn holds(condition: &DataExpressionRef<'_>, assignment: &[usize; 4]) -> bool {
        match condition.bool_kind() {
            BoolKind::And(lhs, rhs) => holds(&lhs, assignment) && holds(&rhs, assignment),
            BoolKind::Or(lhs, rhs) => holds(&lhs, assignment) || holds(&rhs, assignment),
            BoolKind::Implies(lhs, rhs) => !holds(&lhs, assignment) || holds(&rhs, assignment),
            BoolKind::Not(operand) => !holds(&operand, assignment),
            BoolKind::Equal(lhs, rhs) => value_of(&lhs, assignment) == value_of(&rhs, assignment),
            BoolKind::NotEqual(lhs, rhs) => value_of(&lhs, assignment) != value_of(&rhs, assignment),
            BoolKind::Other => is_bool_literal(condition, true),
        }
    }

    /// The witnesses of the condition, which satisfy it for an existential and falsify it for a universal quantifier,
    /// are exactly those of the residual condition in which the eliminated variables have their values.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_random_simplification_preserves_the_witnesses() {
        let mut num_of_chains = 0;
        random_test(10, |rng| {
            for (kind, condition) in random_bodies(rng, 100) {
                let rewriter = rewriter();
                let condition = rewriter.rewrite(&mut rewriter.create_context(), &condition);
                let vars = ["n", "m", "k"].map(variable);

                let (remaining, residual, eliminated) = simplify(kind, &vars, condition.clone());

                num_of_chains += usize::from(eliminated.len() > 1);
                let eliminated_vars: Vec<DataVariable> =
                    eliminated.iter().map(|(variable, _)| variable.clone()).collect();
                assert!(!mentions_any(&residual.copy(), &eliminated_vars));
                for (_, value) in &eliminated {
                    assert!(
                        !mentions_any(&value.copy(), &eliminated_vars),
                        "{value} is not resolved"
                    );
                }
                for variable in &vars {
                    assert_ne!(remaining.contains(variable), eliminated_vars.contains(variable));
                }

                for index in 0..ELEMENTS.len().pow(4) {
                    let assignment = [index % 3, index / 3 % 3, index / 9 % 3, index / 27];
                    let is_witness = |condition: &DataExpression| {
                        holds(&condition.copy(), &assignment) == (kind == QuantifierKind::Exists)
                    };
                    let has_values = eliminated.iter().all(|(variable, value)| {
                        value_of(&DataExpression::from(variable.clone()).copy(), &assignment)
                            == value_of(&value.copy(), &assignment)
                    });
                    assert_eq!(
                        is_witness(&condition),
                        has_values && is_witness(&residual),
                        "{kind:?} {condition} with {assignment:?}, residual {residual}"
                    );
                }
            }
        });
        assert!(num_of_chains > 0, "several variables must be eliminated at once");
    }
}
