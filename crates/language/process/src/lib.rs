#![doc = include_str!("../README.md")]

mod check;
mod disambiguation;
mod error;
mod process_specification;
mod typing;
mod variable_resolution;

pub use disambiguation::disambiguate_process_specification;
pub use error::ProcessError;
pub use error::SortMismatch;
pub use process_specification::ProcessSpecification;
pub use typing::ActionTyping;
pub use typing::BodyTyping;
pub use typing::CheckedExpression;
pub use typing::NodeTyping;
pub use typing::ProcessTyping;
