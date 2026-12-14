//! A backend independent interface to list decision diagrams (LDDs). See [`LddBackend`].

mod ldd_backend;
mod oxidd_backend;
#[cfg(feature = "sylvan")]
mod sylvan_backend;

#[cfg(test)]
mod tests;

pub use ldd_backend::BackendRelationMeta;
pub use ldd_backend::LddBackend;
pub use ldd_backend::LddOf;
pub use ldd_backend::LddOps;
pub use ldd_backend::Level;
pub use ldd_backend::OxiddBackend;
pub use ldd_backend::PredecessorEvent;
pub use ldd_backend::ProgressCallback;
pub use ldd_backend::RelationCallback;
pub use ldd_backend::SaturationEpoch;
pub use ldd_backend::SaturationEvent;
pub use ldd_backend::Value;
#[cfg(feature = "sylvan")]
pub use sylvan_backend::SylvanBackend;
