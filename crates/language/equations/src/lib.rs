#![doc = include_str!("../README.md")]
#![forbid(unsafe_code)]

mod constant_elimination;
mod constants;
mod global_variables;
mod parameter_elimination;
mod system;

pub use constant_elimination::eliminate_constant_parameters;
pub use constants::replace_constants_by_variables;
pub use constants::restore_constants;
pub use global_variables::instantiate_global_variables;
pub use global_variables::remove_unused_global_variables;
pub use parameter_elimination::remove_unused_parameters;
pub use system::EquationIndex;
pub use system::EquationTag;
pub use system::ParameterIndex;
pub use system::ParameterisedSystem;
pub use system::Visitor;
