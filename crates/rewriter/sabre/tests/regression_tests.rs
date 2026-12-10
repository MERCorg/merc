//! Regression tests for the Sabre rewriter that exercise rules whose delayed
//! equivalence/condition checks fail. A failing delayed check used to leave the
//! configuration untouched, causing `SabreRewriter` to loop forever while
//! `InnermostRewriter` returned immediately.

use ahash::AHashSet;

use merc_aterm::ATerm;
use merc_data::DataExpression;
use merc_data::to_untyped_data_expression;
use merc_sabre::Condition;
use merc_sabre::InnermostRewriter;
use merc_sabre::NaiveRewriter;
use merc_sabre::RewriteEngine;
use merc_sabre::RewriteSpecification;
use merc_sabre::Rule;
use merc_sabre::SabreRewriter;
use merc_sabre::test_utility::create_rewrite_rule;

/// Parses `input` into an untyped data expression, treating `variables` as variables.
fn term(input: &str, variables: &[&str]) -> DataExpression {
    let vars: AHashSet<String> = variables.iter().map(|v| v.to_string()).collect();
    to_untyped_data_expression(ATerm::from_string(input).unwrap(), Some(&vars))
}

/// Asserts that all rewrite engines rewrite `input` to `expected`.
fn assert_all_engines(spec: &RewriteSpecification, input: &str, expected: &str) {
    let input = term(input, &[]);
    let expected = term(expected, &[]);

    let mut inner = InnermostRewriter::new(spec);
    assert_eq!(inner.rewrite(&input), expected, "InnermostRewriter result mismatch");

    let mut naive = NaiveRewriter::new(spec);
    assert_eq!(naive.rewrite(&input), expected, "NaiveRewriter result mismatch");

    let mut sabre = SabreRewriter::new(spec);
    assert_eq!(sabre.rewrite(&input), expected, "SabreRewriter result mismatch");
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
/// equations do with `@false_`. Such a symbol cannot be indexed with one arity, so the rules that
/// mention it are not used, but the other rules still are.
#[test]
fn test_symbol_with_two_arities_disables_only_its_rules() {
    let spec = RewriteSpecification::new(vec![
        create_rewrite_rule("g(f)", "b", &[]).unwrap(),
        create_rewrite_rule("f(a)", "c", &[]).unwrap(),
        create_rewrite_rule("h(a)", "d", &[]).unwrap(),
    ]);

    assert_all_engines(&spec, "h(a)", "d");
}
