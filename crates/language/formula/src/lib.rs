#![doc = include_str!("../README.md")]

mod check;
mod error;
mod modal_equation_system;
mod modal_specification;
#[cfg(test)]
mod test_utility;
mod variable_resolution;

pub use error::ModalError;
pub use modal_equation_system::Equation;
pub use modal_equation_system::ModalEquationSystem;
pub use modal_specification::FormulaType;
pub use modal_specification::ModalSpecification;
