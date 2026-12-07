//! A backend independent interface to binary decision diagrams (BDDs). See [`BddBackend`].

mod bdd_backend;
mod oxidd_backend;
#[cfg(feature = "sylvan")]
mod sylvan_backend;

#[cfg(test)]
mod tests;

pub use bdd_backend::*;
