use merc_data::DataExpression;
use merc_enumerate::Enumerator;
use merc_sabre::InnerRewriter;
use merc_sabre::InnermostContext;
use merc_sabre::InnermostRewriter;
use merc_sabre::JittyContext;
use merc_sabre::JittyRewriter;
use merc_sabre::NaiveRewriter;
use merc_sabre::RewriteMetrics;
use merc_sabre::RewriteSpecification;
use merc_sabre::SabreContext;
use merc_sabre::SabreRewriter;
use merc_sabre::utilities::RewriteSubstitution;
#[cfg(feature = "compiling")]
use merc_sabre_compiling::SabreCompilingRewriter;
use merc_utilities::MercError;

use crate::RewriterKind;

/// The rewriter of a selected [RewriterKind].
pub enum RewriterEngine {
    Naive(NaiveRewriter),
    Innermost(InnermostRewriter<Enumerator>),
    Jitty(JittyRewriter<Enumerator>),
    #[cfg(feature = "compiling")]
    InnermostCompiling(SabreCompilingRewriter),
    Sabre(SabreRewriter<Enumerator>),
}

/// The [InnerRewriter::Context] of a [RewriterEngine], of the same variant.
pub enum RewriterEngineContext {
    Naive,
    Innermost(InnermostContext<Enumerator>),
    Jitty(JittyContext<Enumerator>),
    #[cfg(feature = "compiling")]
    InnermostCompiling,
    Sabre(Box<SabreContext<Enumerator>>),
}

impl RewriterEngine {
    /// Constructs the rewriter of the given `kind`, which decides quantifiers with `enumerator` if
    /// it supports them.
    pub(crate) fn new(
        kind: RewriterKind,
        specification: &RewriteSpecification,
        enumerator: Enumerator,
    ) -> Result<Self, MercError> {
        Ok(match kind {
            RewriterKind::Naive => RewriterEngine::Naive(NaiveRewriter::new(specification)),
            RewriterKind::Innermost => {
                RewriterEngine::Innermost(InnermostRewriter::with_enumerator(specification, enumerator))
            }
            RewriterKind::Jitty => RewriterEngine::Jitty(JittyRewriter::with_enumerator(specification, enumerator)),
            #[cfg(feature = "compiling")]
            RewriterKind::InnermostCompiling => {
                RewriterEngine::InnermostCompiling(SabreCompilingRewriter::new(specification, true, false)?)
            }
            RewriterKind::Sabre => RewriterEngine::Sabre(SabreRewriter::with_enumerator(specification, enumerator)),
        })
    }
}

impl RewriterEngineContext {
    /// Returns the metrics of the last rewrite, for the engines that gather them.
    pub fn metrics(&self) -> Option<&RewriteMetrics> {
        match self {
            RewriterEngineContext::Naive => None,
            RewriterEngineContext::Innermost(context) => Some(context.metrics()),
            RewriterEngineContext::Jitty(context) => Some(context.metrics()),
            #[cfg(feature = "compiling")]
            RewriterEngineContext::InnermostCompiling => None,
            RewriterEngineContext::Sabre(context) => Some(context.metrics()),
        }
    }
}

impl InnerRewriter for RewriterEngine {
    type Context = RewriterEngineContext;

    fn create_context(&self) -> RewriterEngineContext {
        match self {
            RewriterEngine::Naive(_) => RewriterEngineContext::Naive,
            RewriterEngine::Innermost(rewriter) => RewriterEngineContext::Innermost(rewriter.create_context()),
            RewriterEngine::Jitty(rewriter) => RewriterEngineContext::Jitty(rewriter.create_context()),
            #[cfg(feature = "compiling")]
            RewriterEngine::InnermostCompiling(_) => RewriterEngineContext::InnermostCompiling,
            RewriterEngine::Sabre(rewriter) => RewriterEngineContext::Sabre(Box::new(rewriter.create_context())),
        }
    }

    fn rewrite(&self, context: &mut RewriterEngineContext, term: &DataExpression) -> DataExpression {
        match (self, context) {
            (RewriterEngine::Naive(rewriter), RewriterEngineContext::Naive) => rewriter.rewrite(&mut (), term),
            (RewriterEngine::Innermost(rewriter), RewriterEngineContext::Innermost(context)) => {
                rewriter.rewrite(context, term)
            }
            (RewriterEngine::Jitty(rewriter), RewriterEngineContext::Jitty(context)) => rewriter.rewrite(context, term),
            #[cfg(feature = "compiling")]
            (RewriterEngine::InnermostCompiling(rewriter), RewriterEngineContext::InnermostCompiling) => {
                rewriter.rewrite(&mut (), term)
            }
            (RewriterEngine::Sabre(rewriter), RewriterEngineContext::Sabre(context)) => rewriter.rewrite(context, term),
            _ => panic!("the context belongs to another rewriter"),
        }
    }

    fn rewrite_with<S: RewriteSubstitution>(
        &self,
        context: &mut RewriterEngineContext,
        term: &DataExpression,
        sigma: &S,
    ) -> DataExpression {
        match (self, context) {
            (RewriterEngine::Naive(rewriter), RewriterEngineContext::Naive) => {
                rewriter.rewrite_with(&mut (), term, sigma)
            }
            (RewriterEngine::Innermost(rewriter), RewriterEngineContext::Innermost(context)) => {
                rewriter.rewrite_with(context, term, sigma)
            }
            (RewriterEngine::Jitty(rewriter), RewriterEngineContext::Jitty(context)) => {
                rewriter.rewrite_with(context, term, sigma)
            }
            #[cfg(feature = "compiling")]
            (RewriterEngine::InnermostCompiling(rewriter), RewriterEngineContext::InnermostCompiling) => {
                rewriter.rewrite_with(&mut (), term, sigma)
            }
            (RewriterEngine::Sabre(rewriter), RewriterEngineContext::Sabre(context)) => {
                rewriter.rewrite_with(context, term, sigma)
            }
            _ => panic!("the context belongs to another rewriter"),
        }
    }
}
