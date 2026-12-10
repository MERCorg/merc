#![doc = include_str!("../README.md")]
mod evidence;

pub use evidence::Evidence;
pub use evidence::EvidenceGuide;
pub use evidence::EvidenceTransition;
pub use evidence::Retained;
pub use evidence::evidence_lts;
pub use evidence::solve_with_evidence;
