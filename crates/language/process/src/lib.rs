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
pub use typing::ActionId;
pub use typing::ActionTag;
pub use typing::ActionTyping;
pub use typing::Declaration;
pub use typing::ProcessId;
pub use typing::ProcessTag;
pub use typing::ProcessTyping;
