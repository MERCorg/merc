use crate::InnermostRewriter;
use crate::NaiveRewriter;
use crate::RewriteSpecification;
use crate::Rewriter;
use crate::SabreRewriter;
use crate::utilities::RewriteSubstitution;
use merc_data::DataExpression;

/// The rewrite engines that can drive the exploration of an LPS.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[cfg_attr(feature = "clap", derive(clap::ValueEnum))]
pub enum RewriterKind {
    Naive,
    /// An innermost rewriter that uses set automata for efficient matching.
    #[default]
    Innermost,
    /// A set automaton-based rewriter that applies rules outermost.
    Sabre,
}

/// A rewriter of the selected [RewriterKind].
pub enum DataRewriter {
    Naive(NaiveRewriter),
    Innermost(InnermostRewriter),
    // InnermostCompiling(InnermostCompilingRewriter),
    Sabre(SabreRewriter),
}

impl DataRewriter {
    /// Constructs the rewriter of the given `kind` for `specification`.
    pub fn new(kind: RewriterKind, specification: &RewriteSpecification) -> Self {
        match kind {
            RewriterKind::Naive => DataRewriter::Naive(NaiveRewriter::new(specification)),
            RewriterKind::Innermost => DataRewriter::Innermost(InnermostRewriter::new(specification)),
            // RewriterKind::InnermostCompiling => DataRewriter::InnermostCompiling(InnermostCompilingRewriter::new(specification)),
            RewriterKind::Sabre => DataRewriter::Sabre(SabreRewriter::new(specification)),
        }
    }
}

impl Rewriter for DataRewriter {
    fn rewrite(&mut self, term: &DataExpression) -> DataExpression {
        match self {
            DataRewriter::Naive(rewriter) => rewriter.rewrite(term),
            DataRewriter::Innermost(rewriter) => rewriter.rewrite(term),
            // DataRewriter::InnermostCompiling(rewriter) => rewriter.rewrite(term),
            DataRewriter::Sabre(rewriter) => rewriter.rewrite(term),
        }
    }

    fn rewrite_with<S: RewriteSubstitution>(&mut self, term: &DataExpression, sigma: &S) -> DataExpression {
        match self {
            DataRewriter::Naive(rewriter) => rewriter.rewrite_with(term, sigma),
            DataRewriter::Innermost(rewriter) => rewriter.rewrite_with(term, sigma),
            // DataRewriter::InnermostCompiling(rewriter) => rewriter.rewrite_with(term, sigma),
            DataRewriter::Sabre(rewriter) => rewriter.rewrite_with(term, sigma),
        }
    }
}
