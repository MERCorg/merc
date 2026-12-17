/// The rewrite engines that a [crate::DataRewriter] can use.
///
/// Only [RewriterKind::Innermost] and [RewriterKind::Jitty] decide quantifiers, up to the default
/// [merc_enumerate::EnumerationLimits]. The others ignore the rules with a binder in their
/// right-hand side.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[cfg_attr(feature = "clap", derive(clap::ValueEnum))]
pub enum RewriterKind {
    /// A simple innermost rewriter, to compare the other rewriters with.
    Naive,
    /// An innermost rewriter that uses set automata for efficient matching.
    #[default]
    Innermost,
    /// As innermost, but rewrites an argument only when a rule needs it.
    Jitty,
    /// A variant of innermost that generates Rust code for the rewrite rules and compiles it to a
    /// dynamic library.
    #[cfg(feature = "compiling")]
    InnermostCompiling,
    /// A set automaton-based rewriter that applies rules outermost.
    Sabre,
}
