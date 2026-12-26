//! Functions that the unit tests share.

use merc_syntax::UntypedDataSpecification;

use crate::DataSpecification;
use crate::WellTypedError;

/// Parses and type checks the data specification `text`.
#[track_caller]
pub(crate) fn typed(text: &str) -> DataSpecification {
    DataSpecification::from_untyped(UntypedDataSpecification::parse(text).unwrap())
        .unwrap_or_else(|err| panic!("expected {text} to typecheck, got {err}"))
}

/// The error of type checking the data specification `text`.
#[track_caller]
pub(crate) fn typecheck_err(text: &str) -> WellTypedError {
    match DataSpecification::from_untyped(UntypedDataSpecification::parse(text).unwrap()) {
        Err(err) => err,
        Ok(_) => panic!("expected {text} to be rejected"),
    }
}
