#![doc = include_str!("../README.md")]

mod binder;
mod innermost_rewriter;
mod naive_rewriter;
mod quantifier;
mod rewrite_specification;
mod rewriter;
mod sabre_rewriter;
mod set_automaton;

pub mod matching;
pub mod test_utility;
pub mod utilities;

pub use innermost_rewriter::AnnouncementInnermost;
pub use innermost_rewriter::InnermostRewriter;
pub use naive_rewriter::NaiveRewriter;
pub use quantifier::Enumerator;
pub use quantifier::NoQuantifierEnumerator;
pub use rewrite_specification::Condition;
pub use rewrite_specification::RewriteSpecification;
pub use rewrite_specification::Rule;
pub use rewriter::DataRewriter;
pub use rewriter::Rewriter;
pub use sabre_rewriter::RewriteEngine;
pub use sabre_rewriter::RewritingStatistics;
pub use sabre_rewriter::SabreRewriter;
pub use set_automaton::SetAutomaton;
pub use set_automaton::is_first_order;
pub use set_automaton::is_supported_rule;
