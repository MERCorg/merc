//! Tests that the rewrite engines compute the same, correct normal forms: for rules whose
//! delayed equivalence or condition checks fail, for symbols without rules, for rules that are not
//! supported, and on random terms.

use ahash::AHashSet;
use rand::Rng;
use rand::RngExt;

use merc_aterm::ATerm;
use merc_data::BinderType;
use merc_data::DataAbstraction;
use merc_data::DataApplication;
use merc_data::DataExpression;
use merc_data::DataFunctionSymbol;
use merc_data::DataVariable;
use merc_data::to_untyped_data_expression;
use merc_sabre::Condition;
use merc_sabre::InnerRewriter;
use merc_sabre::InnermostRewriter;
use merc_sabre::JittyRewriter;
use merc_sabre::NaiveRewriter;
use merc_sabre::RewriteSpecification;
use merc_sabre::Rule;
use merc_sabre::SabreRewriter;
use merc_sabre::is_supported_rule;
use merc_sabre::test_utility::assert_contexts_are_independent;
use merc_sabre::test_utility::create_rewrite_rule;
use merc_utilities::random_test;

/// Parses `input` into an untyped data expression, treating `variables` as variables.
fn term(input: &str, variables: &[&str]) -> DataExpression {
    let vars: AHashSet<String> = variables.iter().map(|v| v.to_string()).collect();
    to_untyped_data_expression(ATerm::from_string(input).unwrap(), Some(&vars))
}

/// Asserts that all rewrite engines rewrite `input` to `expected`.
fn assert_all_engines(spec: &RewriteSpecification, input: &str, expected: &str) {
    let input = term(input, &[]);
    let expected = term(expected, &[]);

    let inner = InnermostRewriter::new(spec);
    let mut inner_context = inner.create_context();
    assert_eq!(
        inner.rewrite(&mut inner_context, &input),
        expected,
        "InnermostRewriter result mismatch"
    );

    if !cfg!(miri) {
        // Building its strategies uses bitvec, which violates Stacked Borrows.
        let jitty = JittyRewriter::new(spec);
        let mut jitty_context = jitty.create_context();
        assert_eq!(
            jitty.rewrite(&mut jitty_context, &input),
            expected,
            "JittyRewriter result mismatch"
        );
    }

    let naive = NaiveRewriter::new(spec);
    assert_eq!(
        naive.rewrite(&mut naive.create_context(), &input),
        expected,
        "NaiveRewriter result mismatch"
    );

    let sabre = SabreRewriter::new(spec);
    let mut sabre_context = sabre.create_context();
    assert_eq!(
        sabre.rewrite(&mut sabre_context, &input),
        expected,
        "SabreRewriter result mismatch"
    );
}

/// A non-linear rule `eq(x, x) -> t` whose equivalence-class check fails on
/// `eq(a, b)`; the term is already in normal form.
#[test]
fn test_failing_equivalence_check_terminates() {
    let spec = RewriteSpecification::new(vec![create_rewrite_rule("eq(x, x)", "t", &["x"]).unwrap()]);

    assert_all_engines(&spec, "eq(a, b)", "eq(a, b)");
}

/// A conditional rule `f(x) -> t` (with condition `x == a`) whose condition
/// check fails on `f(b)`; the term is already in normal form.
#[test]
fn test_failing_condition_check_terminates() {
    let rule = Rule::with_condition(
        vec![Condition::new(term("x", &["x"]), term("a", &["x"]), true)],
        term("f(x)", &["x"]),
        term("t", &["x"]),
    );
    let spec = RewriteSpecification::new(vec![rule]);

    assert_all_engines(&spec, "f(b)", "f(b)");
}

/// Subterms below a symbol that occurs in no rule, or only with another arity, are normalised.
#[test]
fn test_rewrites_below_a_symbol_without_rules() {
    let spec = RewriteSpecification::new(vec![
        create_rewrite_rule("f(a)", "b", &[]).unwrap(),
        create_rewrite_rule("g(c)", "c", &[]).unwrap(),
    ]);

    assert_all_engines(&spec, "h(f(a))", "h(b)");
    assert_all_engines(&spec, "h(a, f(a))", "h(a, b)");
    assert_all_engines(&spec, "h(k(f(a)), f(a))", "h(k(b), b)");
    assert_all_engines(&spec, "f(h(f(a)))", "f(h(b))");

    // `g` has a rule with one argument, the `g` with two arguments has none.
    assert_all_engines(&spec, "g(f(a), f(a))", "g(b, b)");
    assert_all_engines(&spec, "g(g(c), g(f(a)))", "g(c, g(b))");
}

/// A rule that does not inspect an argument matches whatever symbol is there, even one that
/// occurs in no rule.
#[test]
fn test_symbol_without_rules_below_a_variable() {
    let spec = RewriteSpecification::new(vec![
        create_rewrite_rule("k(a, b)", "c1", &[]).unwrap(),
        create_rewrite_rule("k(x, b)", "c2", &["x"]).unwrap(),
        create_rewrite_rule("f(a)", "b", &[]).unwrap(),
    ]);

    assert_all_engines(&spec, "k(g, b)", "c2");
    assert_all_engines(&spec, "k(g(f(a)), f(a))", "c2");
    assert_all_engines(&spec, "k(g(a, a), a)", "k(g(a, a), a)");
}

/// The occurrences of a non-linear variable are compared, and substituted, by their normal form:
/// with `f(x, h(x)) = g(x)`, the match of `f(c, h(a))` ends at `h(x)` before `c` is normalised.
#[test]
fn test_nonlinear_rule_compares_normal_forms() {
    let spec = RewriteSpecification::new(vec![
        create_rewrite_rule("f(x, h(x))", "g(x)", &["x"]).unwrap(),
        create_rewrite_rule("c", "a", &[]).unwrap(),
    ]);

    assert_all_engines(&spec, "f(c, h(a))", "g(a)");
    assert_all_engines(&spec, "f(a, h(c))", "g(a)");
    assert_all_engines(&spec, "f(c, h(b))", "f(a, h(b))");
    assert_all_engines(&spec, "f(f(c, h(a)), h(g(a)))", "g(g(a))");
}

/// The rules `g(f) -> b` and `f(a) -> c` use `f` both as a constant and applied, as the set
/// equations do with `@false_`. A symbol is matched together with its number of arguments, so
/// both rules are used.
#[test]
fn test_symbol_with_two_arities_is_matched_by_its_number_of_arguments() {
    let spec = RewriteSpecification::new(vec![
        create_rewrite_rule("g(f)", "b", &[]).unwrap(),
        create_rewrite_rule("f(a)", "c", &[]).unwrap(),
    ]);

    assert_all_engines(&spec, "g(f)", "b");
    assert_all_engines(&spec, "f(a)", "c");
    assert_all_engines(&spec, "g(f(a))", "g(c)");
    assert_all_engines(&spec, "f(f)", "f(f)");
}

/// As [test_symbol_with_two_arities_is_matched_by_its_number_of_arguments], for rules of different
/// head symbols, one of which rewrites its second argument only when the rule does not apply.
#[test]
fn test_symbol_with_two_arities_in_rules_of_different_symbols() {
    let spec = RewriteSpecification::new(vec![
        create_rewrite_rule("k(f, x)", "x", &["x"]).unwrap(),
        create_rewrite_rule("g(f(x))", "b", &["x"]).unwrap(),
        create_rewrite_rule("h(a)", "d", &[]).unwrap(),
    ]);

    assert_all_engines(&spec, "k(f, h(a))", "d");
    assert_all_engines(&spec, "k(f(a), h(a))", "k(f(a), d)");
    assert_all_engines(&spec, "g(f(h(a)))", "b");
    assert_all_engines(&spec, "g(f)", "g(f)");
}

/// A rule with a variable that has no value after matching, or with an applied variable in its
/// left-hand side, is not supported. The engines do not apply it, but still use the other rules.
#[test]
fn test_unsupported_rules_are_not_applied() {
    let variables = ["x", "y"];
    let lhs = term("f(x)", &variables);

    let unbound_rhs = Rule::new(lhs.clone(), term("y", &variables));
    let unbound_condition = Rule::with_condition(
        vec![Condition::new(term("y", &variables), term("x", &variables), true)],
        lhs.clone(),
        term("x", &variables),
    );
    let applied: DataExpression = DataApplication::with_args(&term("y", &variables), &[term("x", &variables)]).into();
    let higher_order = Rule::new(
        DataApplication::with_args(&DataFunctionSymbol::new("f"), &[applied]).into(),
        term("x", &variables),
    );

    for rule in [unbound_rhs, unbound_condition, higher_order] {
        assert!(!is_supported_rule(&rule), "{rule}");

        let spec = RewriteSpecification::new(vec![rule, create_rewrite_rule("h(x)", "x", &["x"]).unwrap()]);
        assert_all_engines(&spec, "f(h(a))", "f(a)");
    }
}

/// Every rewriter applies a rule with a binder in its right-hand side, and rewrites below a variable
/// that is applied.
#[test]
fn test_binder_in_right_hand_side_is_applied_by_all_engines() {
    for binder in [BinderType::Exists, BinderType::Lambda] {
        let variables = ["x", "y"];
        let y = DataVariable::new("y");
        let bind = |body: &str| -> DataExpression {
            DataAbstraction::new(binder, std::slice::from_ref(&y), term(body, &variables)).into()
        };
        let rule = Rule::new(term("f(x)", &variables), bind("p(x, y)"));
        assert!(is_supported_rule(&rule));

        let spec = RewriteSpecification::new(vec![rule, create_rewrite_rule("h(x)", "x", &["x"]).unwrap()]);
        let apply = |argument: DataExpression| -> DataExpression {
            DataApplication::with_args(&DataExpression::from(DataVariable::new("v")), &[argument]).into()
        };
        let input = apply(term("f(h(a))", &[]));
        let expected = apply(bind("p(a, y)"));

        let innermost = InnermostRewriter::new(&spec);
        assert_eq!(innermost.rewrite(&mut innermost.create_context(), &input), expected);
        if !cfg!(miri) {
            // Building its strategies uses bitvec, which violates Stacked Borrows.
            let jitty = JittyRewriter::new(&spec);
            assert_eq!(jitty.rewrite(&mut jitty.create_context(), &input), expected);
        }
        let sabre = SabreRewriter::new(&spec);
        assert_eq!(sabre.rewrite(&mut sabre.create_context(), &input), expected);
        let naive = NaiveRewriter::new(&spec);
        assert_eq!(naive.rewrite(&mut (), &input), expected);
    }
}

/// Natural numbers with addition, multiplication and truncated subtraction, an if-then-else, the
/// non-linear equality `eq` and successor test `issucc`, and a maximum defined by two conditional
/// rules.
fn arithmetic_spec() -> RewriteSpecification {
    let variables = ["x", "y"];
    let rules = vec![
        Rule::new(term("plus(d0, y)", &variables), term("y", &variables)),
        Rule::new(term("plus(s(x), y)", &variables), term("s(plus(x, y))", &variables)),
        Rule::new(term("times(d0, y)", &variables), term("d0", &variables)),
        Rule::new(
            term("times(s(x), y)", &variables),
            term("plus(y, times(x, y))", &variables),
        ),
        Rule::new(term("gt(d0, y)", &variables), term("false", &variables)),
        Rule::new(term("gt(s(x), d0)", &variables), term("true", &variables)),
        Rule::new(term("gt(s(x), s(y))", &variables), term("gt(x, y)", &variables)),
        Rule::new(term("minus(x, d0)", &variables), term("x", &variables)),
        Rule::new(term("minus(d0, s(y))", &variables), term("d0", &variables)),
        Rule::new(term("minus(s(x), s(y))", &variables), term("minus(x, y)", &variables)),
        Rule::new(term("eq(x, x)", &variables), term("true", &variables)),
        Rule::new(term("issucc(x, s(x))", &variables), term("true", &variables)),
        Rule::new(term("ite(true, x, y)", &variables), term("x", &variables)),
        Rule::new(term("ite(false, x, y)", &variables), term("y", &variables)),
        Rule::with_condition(
            vec![Condition::new(
                term("gt(x, y)", &variables),
                term("true", &variables),
                true,
            )],
            term("max(x, y)", &variables),
            term("x", &variables),
        ),
        Rule::with_condition(
            vec![Condition::new(
                term("gt(x, y)", &variables),
                term("true", &variables),
                false,
            )],
            term("max(x, y)", &variables),
            term("y", &variables),
        ),
    ];
    RewriteSpecification::new(rules)
}

/// Returns a random closed term of at most `depth` levels over the symbols of [arithmetic_spec] and the
/// symbols without rules `nil`, `box`, `pair` and the binary `s`.
fn random_term<R: Rng>(rng: &mut R, depth: usize) -> String {
    const LEAVES: [&str; 6] = ["d0", "s(d0)", "s(s(d0))", "true", "false", "nil"];
    const UNARY: [&str; 2] = ["s", "box"];
    const BINARY: [&str; 9] = ["plus", "times", "minus", "gt", "eq", "issucc", "max", "pair", "s"];

    if depth == 0 || rng.random_bool(0.2) {
        return LEAVES[rng.random_range(0..LEAVES.len())].to_string();
    }

    match rng.random_range(0..4) {
        // The occurrences of `x` in `issucc(x, s(x))` only agree after rewriting the first.
        3 => {
            let argument = random_term(rng, depth - 1);
            format!("issucc(plus(d0, {argument}), s({argument}))")
        }
        0 => format!(
            "{}({})",
            UNARY[rng.random_range(0..UNARY.len())],
            random_term(rng, depth - 1)
        ),
        1 => format!(
            "ite({}, {}, {})",
            random_term(rng, depth - 1),
            random_term(rng, depth - 1),
            random_term(rng, depth - 1)
        ),
        _ => format!(
            "{}({}, {})",
            BINARY[rng.random_range(0..BINARY.len())],
            random_term(rng, depth - 1),
            random_term(rng, depth - 1)
        ),
    }
}

/// The rules of [arithmetic_spec] combined, also with symbols that have no rules.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_engines_rewrite_arithmetic() {
    let spec = arithmetic_spec();
    for (input, expected) in [
        ("times(s(s(d0)), s(s(s(d0))))", "s(s(s(s(s(s(d0))))))"),
        ("max(s(d0), s(s(d0)))", "s(s(d0))"),
        ("max(s(s(d0)), plus(d0, s(d0)))", "s(s(d0))"),
        ("eq(plus(s(d0), d0), times(s(d0), s(d0)))", "true"),
        ("eq(s(d0), d0)", "eq(s(d0), d0)"),
        ("ite(gt(s(d0), d0), s(d0), d0)", "s(d0)"),
        // Symbols without rules.
        ("box(max(s(d0), d0))", "box(s(d0))"),
        ("pair(plus(s(d0), d0), box(times(d0, s(d0))))", "pair(s(d0), box(d0))"),
        ("s(plus(d0, d0), plus(d0, s(d0)))", "s(d0, s(d0))"),
        ("eq(box(plus(d0, d0)), box(d0))", "true"),
        // Of the rules for `minus`, only `minus(x, d0)` matches a symbol without rules as first argument.
        ("minus(box(plus(d0, d0)), d0)", "box(d0)"),
        ("minus(nil, plus(s(d0), d0))", "minus(nil, s(d0))"),
        // Non-linear rules whose first occurrence of `x` needs rewriting.
        ("issucc(plus(s(d0), d0), s(times(s(d0), s(d0))))", "true"),
        ("issucc(plus(d0, d0), s(s(d0)))", "issucc(d0, s(s(d0)))"),
        ("issucc(minus(s(d0), d0), plus(d0, s(s(d0))))", "true"),
    ] {
        assert_all_engines(&spec, input, expected);
    }
}

/// The engines compute the same normal form of random terms.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_random_engines_agree_with_innermost() {
    let spec = arithmetic_spec();
    let inner = InnermostRewriter::new(&spec);
    let mut inner_context = inner.create_context();
    let jitty = JittyRewriter::new(&spec);
    let mut jitty_context = jitty.create_context();
    let sabre = SabreRewriter::new(&spec);
    let mut sabre_context = sabre.create_context();
    let naive = NaiveRewriter::new(&spec);

    random_test(300, |rng| {
        let input = term(&random_term(rng, 3), &[]);
        let expected = inner.rewrite(&mut inner_context, &input);

        assert_eq!(jitty.rewrite(&mut jitty_context, &input), expected, "jitty on {input}");
        assert_eq!(sabre.rewrite(&mut sabre_context, &input), expected, "sabre on {input}");
        assert_eq!(
            naive.rewrite(&mut naive.create_context(), &input),
            expected,
            "naive on {input}"
        );
    });
}

/// Asserts [assert_contexts_are_independent] for all rewrite engines.
fn assert_contexts_of_all_engines_are_independent(
    spec: &RewriteSpecification,
    terms: &[DataExpression],
    threads: usize,
) {
    assert_contexts_are_independent(&InnermostRewriter::new(spec), terms, threads);
    if !cfg!(miri) {
        // Building its strategies uses bitvec, which violates Stacked Borrows.
        assert_contexts_are_independent(&JittyRewriter::new(spec), terms, threads);
    }
    assert_contexts_are_independent(&SabreRewriter::new(spec), terms, threads);
    assert_contexts_are_independent(&NaiveRewriter::new(spec), terms, threads);
}

/// Threads can share every engine, and a context can be reused, on random terms.
#[test]
#[cfg_attr(miri, ignore)] // Test is too slow under miri
fn test_random_contexts_are_independent() {
    let spec = arithmetic_spec();

    random_test(4, |rng| {
        let terms: Vec<DataExpression> = (0..12).map(|_| term(&random_term(rng, 3), &[])).collect();
        assert_contexts_of_all_engines_are_independent(&spec, &terms, 4);
    });
}

/// As [test_random_contexts_are_independent], but small enough for miri. The condition of `f` and
/// the non-linear `eq` use the condition caches.
#[test]
fn test_contexts_are_independent() {
    let spec = RewriteSpecification::new(vec![
        Rule::with_condition(
            vec![Condition::new(term("g(x)", &["x"]), term("a", &[]), true)],
            term("f(x)", &["x"]),
            term("h(x)", &["x"]),
        ),
        create_rewrite_rule("g(b)", "a", &[]).unwrap(),
        create_rewrite_rule("eq(x, x)", "t", &["x"]).unwrap(),
    ]);
    let terms = ["f(b)", "eq(f(b), h(b))", "f(a)"].map(|input| term(input, &[]));

    assert_contexts_of_all_engines_are_independent(&spec, &terms, 2);
}

/// The caches of a context hold normal forms for the rules of its own rewriter.
#[test]
#[cfg(debug_assertions)]
#[should_panic(expected = "the context belongs to another rewriter")]
fn test_context_of_another_rewriter_is_rejected() {
    let spec = RewriteSpecification::new(vec![create_rewrite_rule("a", "b", &[]).unwrap()]);
    let mut context = JittyRewriter::new(&spec).create_context();
    JittyRewriter::new(&spec).rewrite(&mut context, &term("a", &[]));
}
