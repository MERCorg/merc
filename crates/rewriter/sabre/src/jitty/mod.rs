use merc_data::DataExpression;

use crate::Enumerator;
use crate::InnerRewriter;
use crate::NoQuantifierEnumerator;
use crate::RewriteMetrics;
use crate::RewriteSpecification;
use crate::higher_order::HigherOrder;
use crate::matching::condition_cache::DEFAULT_MAX_ENTRIES;
use crate::rewrite_machine::MachineContext;
use crate::rewrite_machine::RewriteMachine;
use crate::strategies::CompiledRules;
use crate::strategies::Strategies;
use crate::utilities::EmptySubstitution;
use crate::utilities::RewriteSubstitution;

mod environment;
mod scheduler;

/// A just-in-time rewriter: it rewrites an argument only when a rule needs it, following a
/// strategy per function symbol (van de Pol, "Just-in-time: on strategy annotations", 2001), as
/// mCRL2's jitty rewriter does. For `if(b, x, y)` it rewrites `b`, tries `if(true, x, y) = x`
/// and `if(false, x, y) = y`, and then rewrites only the selected branch.
///
/// It is the rewriting machine of the [crate::InnermostRewriter], with the strategies deciding
/// when arguments are rewritten.
pub struct JittyRewriter<E: Enumerator = NoQuantifierEnumerator> {
    machine: RewriteMachine<E, Strategies>,
}

/// The [InnerRewriter::Context] of a [JittyRewriter].
pub struct JittyContext<E: Enumerator = NoQuantifierEnumerator> {
    machine: MachineContext<E, Strategies>,
}

impl<E: Enumerator> JittyContext<E> {
    /// Returns the metrics of the last rewrite, see [RewriteMetrics].
    pub fn metrics(&self) -> &RewriteMetrics {
        self.machine.metrics()
    }
}

impl<E: Enumerator> InnerRewriter for JittyRewriter<E> {
    type Context = JittyContext<E>;

    fn create_context(&self) -> Self::Context {
        JittyContext {
            machine: self.machine.create_context(),
        }
    }

    fn rewrite(&self, context: &mut Self::Context, t: &DataExpression) -> DataExpression {
        self.machine.rewrite_under(&mut context.machine, t, &EmptySubstitution)
    }

    fn rewrite_with<S: RewriteSubstitution>(
        &self,
        context: &mut Self::Context,
        t: &DataExpression,
        sigma: &S,
    ) -> DataExpression {
        self.machine.rewrite_under(&mut context.machine, t, sigma)
    }
}

impl JittyRewriter<NoQuantifierEnumerator> {
    /// Creates a new rewriter for the given rewrite specification, which leaves quantifiers
    /// undecided, see [crate::InnermostRewriter::new].
    pub fn new(spec: &RewriteSpecification) -> Self {
        Self::with_condition_cache_capacity(spec, Some(DEFAULT_MAX_ENTRIES))
    }

    /// Like [JittyRewriter::new], but `max_entries` sets the condition cache's capacity, see
    /// [crate::InnermostRewriter::with_condition_cache_capacity].
    pub fn with_condition_cache_capacity(spec: &RewriteSpecification, max_entries: Option<usize>) -> Self {
        Self::with_enumerator_and_condition_cache_capacity(spec, NoQuantifierEnumerator, max_entries)
    }
}

impl<E: Enumerator> JittyRewriter<E> {
    /// Like [JittyRewriter::new], but `enumerator` decides the `exists`/`forall` quantifiers
    /// that the rewriter reaches.
    pub fn with_enumerator(spec: &RewriteSpecification, enumerator: E) -> Self {
        Self::with_enumerator_and_condition_cache_capacity(spec, enumerator, Some(DEFAULT_MAX_ENTRIES))
    }

    /// Like [JittyRewriter::with_enumerator], with the condition cache capacity of
    /// [JittyRewriter::with_condition_cache_capacity].
    pub fn with_enumerator_and_condition_cache_capacity(
        spec: &RewriteSpecification,
        enumerator: E,
        max_entries: Option<usize>,
    ) -> Self {
        let (spec, higher_order) = HigherOrder::prepare(spec);

        let rules = CompiledRules::jitty(&spec, &higher_order);
        JittyRewriter {
            machine: RewriteMachine::new(
                rules.automaton,
                rules.term_stacks,
                higher_order,
                rules.strategies,
                max_entries,
                enumerator,
            ),
        }
    }
}
