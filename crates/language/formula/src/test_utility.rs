//! Functions that the unit tests share.

use merc_syntax::UntypedStateFrmSpec;

use crate::FormulaType;
use crate::ModalSpecification;

/// Parses and type checks the modal formula `text` with Boolean values.
#[track_caller]
pub(crate) fn check(text: &str) -> ModalSpecification {
    let spec = UntypedStateFrmSpec::parse(text).expect("the formula should parse");
    ModalSpecification::from_untyped(spec, FormulaType::Bool).expect("the formula should type check")
}
