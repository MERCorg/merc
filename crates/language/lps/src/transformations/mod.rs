//! Transformations of linear process specifications.
//!
//! The functions map an LPS to another complete LPS, so the caller can apply them in any order. The
//! explorers do not need them: they prepare their input with [TransformedLps::new], which applies a
//! list of [LpsTransformation]s.

mod cluster_summands;
mod complete_data_specification;
mod eliminate_constant_parameters;
mod instantiate_global_variables;
mod map_summand;
mod normalise_sorts;
mod one_point_rule_rewrite;
mod order_summand_variables;
mod parameterised_system;
mod remove_duplicate_summands;
mod remove_unreachable_summands;
mod remove_unused_parameters;
mod resolve_name_clashes;
mod rewrite_conditions;
mod simplify;
mod transformed_lps;

pub use cluster_summands::cluster_action_summands;
pub use cluster_summands::cluster_summands;
pub use complete_data_specification::complete_data_specification;
pub use eliminate_constant_parameters::eliminate_constant_parameters;
pub use instantiate_global_variables::instantiate_global_variables;
pub use normalise_sorts::normalise_sorts;
pub use one_point_rule_rewrite::OnePointEliminations;
pub use one_point_rule_rewrite::one_point_rule_rewrite;
pub use remove_duplicate_summands::remove_duplicate_summands;
pub use remove_unreachable_summands::remove_unreachable_summands;
pub use remove_unreachable_summands::remove_unreachable_summands_explicit;
pub use remove_unused_parameters::remove_unused_parameters;
pub use resolve_name_clashes::resolve_name_clashes;
pub use rewrite_conditions::remove_false_summands;
pub use rewrite_conditions::rewrite_conditions;
pub use simplify::simplify;
pub use transformed_lps::AppliedLpsTransformation;
pub use transformed_lps::EXPLICIT_LPS_PREPROCESSING;
pub use transformed_lps::LpsTransformation;
pub use transformed_lps::SYMBOLIC_LPS_PREPROCESSING;
pub use transformed_lps::TransformedLps;
