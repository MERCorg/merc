#![doc = include_str!("../README.md")]
#![forbid(unsafe_code)]

mod error;
mod file;
mod linear;
mod linearise;
mod normal_form;
mod operators;
mod options;
mod preprocess;
mod process;
#[cfg(test)]
mod test_utilities;
mod utilities;

pub use error::LinearisationError;
pub use error::ProcessOperator;
pub use file::linearise_mcrl2_file;
pub use linearise::Lineariser;
pub use options::ControlState;
pub use options::DEFAULT_CLUSTER_ABOVE;
pub use options::LineariseOptions;
pub use process::CommunicationExpression;
pub use process::Mcrl2ProcessSpecification;
pub use process::MultiActionName;
pub use process::ProcessEquation;
pub use process::ProcessExpression;
pub use process::ProcessId;
pub use process::ProcessTag;
pub use process::RenameExpression;
pub use process::lower_process_specification;
