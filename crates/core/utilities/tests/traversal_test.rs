use std::collections::HashSet;
use std::convert::Infallible;
use std::ops::ControlFlow;

use merc_utilities::Scopes;
use merc_utilities::TermTraverse;

/// The term `t(n)` with `t(0) = a` and `t(n + 1) = f(t(n), t(n))`, whose tree has `2^(n+1) - 1`
/// nodes but which has only `n + 1` distinct subterms.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Shared(usize);

impl TermTraverse for Shared {
    type Kind = ();

    fn classify(&self) {}

    fn push_children<C: Copy>(&self, _kind: (), _outer: C, inner: C, stack: &mut Vec<(Self, C)>) {
        if let Some(child) = self.0.checked_sub(1) {
            stack.push((Shared(child), inner));
            stack.push((Shared(child), inner));
        }
    }
}

#[test]
fn test_visit_distinct_visits_every_distinct_subterm_once() {
    let mut visited = HashSet::new();
    let mut order = Vec::new();
    let mut visit = |term: Shared| {
        let _: Option<Infallible> = term.visit_distinct(&mut visited, |term, ()| {
            order.push(term.0);
            ControlFlow::Continue(())
        });
    };
    visit(Shared(64));
    // The subterms that were visited for the first term are skipped.
    visit(Shared(65));

    let expected: Vec<usize> = (0..=64).rev().chain([65]).collect();
    assert_eq!(order, expected);
}

#[test]
fn test_visit_distinct_stops_at_a_break_or_an_error() {
    let found = Shared(64).visit_distinct(&mut HashSet::new(), |term, ()| {
        if term.0 == 60 {
            ControlFlow::Break("found")
        } else {
            assert!(term.0 > 60, "no node is visited after the break");
            ControlFlow::Continue(())
        }
    });
    assert_eq!(found, Some("found"));

    let failed = Shared(64).try_visit_distinct::<Infallible, _, _, _>(&mut HashSet::new(), |term, ()| {
        if term.0 == 60 {
            Err("failed")
        } else {
            Ok(ControlFlow::Continue(()))
        }
    });
    assert_eq!(failed, Err("failed"));
}

#[test]
fn test_scopes_chain_gives_the_enclosing_scopes_innermost_first() {
    let mut scopes = Scopes::new();
    let outer = scopes.enter(None, "x");
    let left = scopes.enter(Some(outer), "y");
    let right = scopes.enter(Some(outer), "z");

    let chain = |scope| scopes.chain(scope).copied().collect::<Vec<_>>();
    assert!(chain(None).is_empty());
    assert_eq!(chain(Some(left)), ["y", "x"]);
    assert_eq!(chain(Some(right)), ["z", "x"], "a sibling does not affect the chain");
}

#[test]
fn test_scopes_are_equal_iff_their_chains_are() {
    let mut scopes = Scopes::new();
    let outer = scopes.enter(None, "x");
    let inner = scopes.enter(Some(outer), "y");

    assert_eq!(scopes.enter(None, "x"), outer);
    assert_eq!(scopes.enter(Some(outer), "y"), inner);
    assert_ne!(scopes.enter(None, "y"), inner, "the enclosing scopes differ");
    assert_ne!(scopes.enter(Some(outer), "x"), outer, "the enclosing scopes differ");
}
