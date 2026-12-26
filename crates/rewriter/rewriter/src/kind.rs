/// The rewrite engines that a [crate::DataRewriter] can use.
///
/// [RewriterKind::Innermost], [RewriterKind::Jitty] and [RewriterKind::Sabre] decide quantifiers, up to the
/// default [merc_enumerate::EnumerationLimits]. The others leave quantifiers undecided.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[cfg_attr(feature = "clap", derive(clap::ValueEnum))]
pub enum RewriterKind {
    /// A simple innermost rewriter, to compare the other rewriters with.
    Naive,
    /// An innermost rewriter that uses set automata for efficient matching.
    Innermost,
    /// As innermost, but rewrites an argument only when a rule needs it.
    #[default]
    Jitty,
    /// A variant of innermost that generates Rust code for the rewrite rules and compiles it to a
    /// dynamic library.
    #[cfg(feature = "compiling")]
    InnermostCompiling,
    /// A set automaton-based rewriter that applies rules outermost.
    Sabre,
}
