//! The render backends, which all draw a [`FrameGeometry`](crate::FrameGeometry) into an RGBA8 image.

#[cfg(feature = "gpu")]
mod femtovg;
#[cfg(feature = "gpu")]
mod gpu;
#[cfg(not(feature = "gpu"))]
mod no_gpu;
mod render_backend;
mod skia;
mod vello_cpu;
#[cfg(feature = "gpu")]
mod vello_gpu;

#[cfg(feature = "gpu")]
pub use gpu::GpuContext;
#[cfg(not(feature = "gpu"))]
pub use no_gpu::GpuContext;
pub use render_backend::BackendKind;
pub use render_backend::RenderBackend;
