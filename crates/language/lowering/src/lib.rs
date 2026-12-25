#![doc = include_str!("../README.md")]

mod complete_data_specification;
mod lowering;
mod number_encoding;
mod raise;
mod system_symbols;

#[cfg(test)]
mod instantiation_tests;

pub use complete_data_specification::complete_data_specification;
pub use lowering::lower_data_specification;
pub use lowering::lower_data_specification_with;
pub use lowering::lower_expression;
pub use lowering::lower_expression_against;
pub use lowering::lower_pos_literal;
pub use lowering::lower_resolved_sort;
pub use number_encoding::number_encoding;
pub use raise::Pretty;
pub use raise::PrettyDataSpecification;
pub use raise::RaiseContext;
pub use raise::raise_data_expression;
pub use raise::raise_sort;
pub use raise::try_raise_data_expression;
