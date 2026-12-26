//! What the just-in-time rewriters decide before they rewrite: in which order the arguments of every
//! symbol are rewritten and its rules are tried, and the right-hand sides compiled for that order.
//!
//! The [JittyRewriter](crate::JittyRewriter) executes this on the stacks of its rewriting machine, and
//! the compiling rewriter generates code from it. It is public for the latter, which is in another
//! crate, and is an implementation detail otherwise.

mod compile;
mod strategy;
mod term_stacks;

pub use compile::*;
pub use strategy::*;
pub use term_stacks::*;
