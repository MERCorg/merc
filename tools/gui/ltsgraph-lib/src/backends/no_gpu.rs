//! Replaces the GPU context when the `gpu` feature is disabled.

use merc_utilities::MercError;

/// Stands in for the GPU context when GPU support is disabled, it cannot be constructed.
pub enum GpuContext {}

impl GpuContext {
    /// Always fails, since GPU support was not enabled.
    pub fn new() -> Result<GpuContext, MercError> {
        Err("GPU support was not enabled in this build".into())
    }
}
