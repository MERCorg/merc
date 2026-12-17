//! Effectiveness and correctness of `matching::condition_cache`: two
//! *unrelated* rules (different root symbols) each have a condition on the
//! same subterm, called for the same concrete argument from a common
//! caller — a large-enough cache normalises that subterm once instead of
//! twice, and a cache too small to retain it must still produce the correct
//! result, just without the speedup.

use ahash::AHashSet;

use merc_aterm::ATerm;
use merc_data::DataExpression;
use merc_data::to_untyped_data_expression;
use merc_sabre::Condition;
use merc_sabre::InnerRewriter;
use merc_sabre::InnermostRewriter;
use merc_sabre::RewriteSpecification;
use merc_sabre::Rule;
use merc_sabre::SabreRewriter;

/// Parses `input` into an untyped data expression, treating `variables` as variables.
fn term(input: &str, variables: &[&str]) -> DataExpression {
    let vars: AHashSet<String> = variables.iter().map(|v| v.to_string()).collect();
    to_untyped_data_expression(ATerm::from_string(input).unwrap(), Some(&vars))
}

/// Builds `s(s(...d0...))` with `n` applications of `s`.
fn nat_literal(n: u32) -> String {
    let mut result = String::from("d0");
    for _ in 0..n {
        result = format!("s({result})");
    }
    result
}

const N: u32 = 100;

/// `slow(N)` takes `n` rewrite steps to reach `true`; `p`/`q` are two
/// unrelated rules (different root symbols) whose only condition is on
/// `slow` of their argument; `check` calls both on the same argument.
fn spec() -> RewriteSpecification {
    let rules = vec![
        Rule::new(term("slow(d0)", &[]), term("true", &[])),
        Rule::new(term("slow(s(n))", &["n"]), term("slow(n)", &["n"])),
        Rule::with_condition(
            vec![Condition::new(term("slow(x)", &["x"]), term("true", &["x"]), true)],
            term("p(x)", &["x"]),
            term("ok", &["x"]),
        ),
        Rule::with_condition(
            vec![Condition::new(term("slow(x)", &["x"]), term("true", &["x"]), true)],
            term("q(x)", &["x"]),
            term("ok", &["x"]),
        ),
        Rule::new(term("check(x)", &["x"]), term("and(p(x), q(x))", &["x"])),
        Rule::new(term("and(ok, ok)", &[]), term("ok", &[])),
    ];
    RewriteSpecification::new(rules)
}

#[test]
fn test_condition_cache_reduces_steps_across_unrelated_rules() {
    let spec = spec();
    let input = term(&format!("check({})", nat_literal(N)), &[]);
    let expected = term("ok", &[]);

    let uncached = InnermostRewriter::with_condition_cache_capacity(&spec, None);
    let mut uncached_context = uncached.create_context();
    let result = uncached.rewrite(&mut uncached_context, &input);
    let uncached_stats = uncached_context.metrics().clone();
    assert_eq!(result, expected, "InnermostRewriter: uncached result mismatch");

    let cached = InnermostRewriter::new(&spec);
    let mut cached_context = cached.create_context();
    let result = cached.rewrite(&mut cached_context, &input);
    let cached_stats = cached_context.metrics().clone();
    assert_eq!(result, expected, "InnermostRewriter: default-capacity result mismatch");

    assert!(
        cached_stats.rewrite_steps < uncached_stats.rewrite_steps,
        "InnermostRewriter: sharing slow(x) across p and q should take fewer rewrite steps ({} >= {})",
        cached_stats.rewrite_steps,
        uncached_stats.rewrite_steps
    );
    // At least one hit is `slow(nat)` itself, recognised by whichever of p/q
    // is checked second; a normalised condition side's literal `true` right-
    // hand side is also, incidentally, looked up and cached the same way, so
    // this is `>=` rather than an exact count.
    assert!(
        cached_stats.condition_cache_hits >= 1,
        "slow(x) should be recognised as already cached by whichever of p/q runs second, got {} hits",
        cached_stats.condition_cache_hits
    );

    let uncached_sabre = SabreRewriter::with_condition_cache_capacity(&spec, None);
    let mut uncached_sabre_context = uncached_sabre.create_context();
    let result = uncached_sabre.rewrite(&mut uncached_sabre_context, &input);
    let uncached_stats = uncached_sabre_context.metrics().clone();
    assert_eq!(result, expected, "SabreRewriter: uncached result mismatch");

    let cached_sabre = SabreRewriter::new(&spec);
    let mut cached_sabre_context = cached_sabre.create_context();
    let result = cached_sabre.rewrite(&mut cached_sabre_context, &input);
    let cached_stats = cached_sabre_context.metrics().clone();
    assert_eq!(result, expected, "SabreRewriter: default-capacity result mismatch");

    assert!(
        cached_stats.rewrite_steps < uncached_stats.rewrite_steps,
        "SabreRewriter: sharing slow(x) across p and q should take fewer rewrite steps ({} >= {})",
        cached_stats.rewrite_steps,
        uncached_stats.rewrite_steps
    );
}

#[test]
fn test_condition_cache_correct_under_heavy_eviction() {
    // A cache too small to hold even one of the (many) distinct subterms
    // `slow` recurses through must still produce the right answer: eviction
    // can only cost the speedup, never correctness.
    let spec = spec();
    let input = term(&format!("check({})", nat_literal(N)), &[]);
    let expected = term("ok", &[]);

    let inner = InnermostRewriter::with_condition_cache_capacity(&spec, Some(1));
    let mut inner_context = inner.create_context();
    let result = inner.rewrite(&mut inner_context, &input);
    let _ = inner_context.metrics().clone();
    assert_eq!(
        result, expected,
        "a 1-entry cache must still be correct, just ineffective"
    );

    let sabre = SabreRewriter::with_condition_cache_capacity(&spec, Some(1));
    let mut sabre_context = sabre.create_context();
    let result = sabre.rewrite(&mut sabre_context, &input);
    let _ = sabre_context.metrics().clone();
    assert_eq!(
        result, expected,
        "a 1-entry cache must still be correct, just ineffective"
    );
}
