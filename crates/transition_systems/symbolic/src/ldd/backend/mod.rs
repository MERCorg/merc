//! A backend independent interface to list decision diagrams (LDDs). See [`LddBackend`].

mod ldd_backend;
mod oxidd_backend;
#[cfg(feature = "sylvan")]
mod sylvan_backend;

#[cfg(test)]
mod tests;

pub use ldd_backend::*;
#[cfg(feature = "sylvan")]
pub use sylvan_backend::SylvanBackend;
