#![forbid(unsafe_code)]

use std::sync::Barrier;
use std::thread;

use ahash::AHashSet;
use merc_aterm::ATerm;
use merc_aterm::GarbageCollectionPause;
use merc_aterm::storage::THREAD_TERM_POOL;
use merc_data::DataExpression;
use merc_data::to_untyped_data_expression;
use merc_utilities::MercError;

use crate::InnerRewriter;
use crate::Rule;

/// Create a rewrite rule lhs -> rhs with the given names being variables.
pub fn create_rewrite_rule(lhs: &str, rhs: &str, variables: &[&str]) -> Result<Rule, MercError> {
    let lhs = ATerm::from_string(lhs)?;
    let rhs = ATerm::from_string(rhs)?;
    let mut vars = AHashSet::new();
    for var in variables {
        vars.insert(var.to_string());
    }

    Ok(Rule {
        conditions: vec![],
        lhs: to_untyped_data_expression(lhs, Some(&vars)),
        rhs: to_untyped_data_expression(rhs, Some(&vars)),
    })
}

/// Asserts the postconditions of [InnerRewriter::rewrite_with] for every term in `terms`: `threads`
/// threads that share `rewriter`, each with a single context, find the normal form that a new
/// context gives.
///
/// The threads rewrite the terms in different orders, and collect garbage in between, which must
/// not remove a term that another thread or the rewriter uses. The normal forms are compared
/// exactly, so rewriting a term in `terms` must not rename bound variables.
pub fn assert_contexts_are_independent<R: InnerRewriter>(rewriter: &R, terms: &[DataExpression], threads: usize) {
    let expected: Vec<DataExpression> = terms
        .iter()
        .map(|term| rewriter.rewrite(&mut rewriter.create_context(), term))
        .collect();
    let expected = &expected;

    let collect_garbage = || THREAD_TERM_POOL.with(|pool| pool.force_collect_garbage());

    // Miri rejects a collection while a thread enters or leaves `Protected::write`, and is slow in
    // collecting. There, one thread therefore collects once, while the others wait.
    let barrier = &Barrier::new(threads);
    let _pause = cfg!(miri).then(GarbageCollectionPause::new);

    thread::scope(|scope| {
        for offset in 0..threads {
            scope.spawn(move || {
                let mut context = rewriter.create_context();
                for step in 0..terms.len() {
                    let index = (step + offset * terms.len() / threads) % terms.len();
                    let result = rewriter.rewrite(&mut context, &terms[index]);
                    assert_eq!(result, expected[index], "thread {offset} on {}", terms[index]);

                    if !cfg!(miri) {
                        collect_garbage();
                    } else if step == 0 {
                        if barrier.wait().is_leader() {
                            collect_garbage();
                        }
                        barrier.wait();
                    }
                }
            });
        }
    });
}
