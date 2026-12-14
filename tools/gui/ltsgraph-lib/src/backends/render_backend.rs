use std::fmt;

use merc_utilities::MercError;

use crate::Camera;
use crate::FrameGeometry;
use crate::GpuContext;

#[cfg(feature = "gpu")]
use super::femtovg::FemtovgBackend;
use super::skia::SkiaBackend;
use super::vello_cpu::VelloCpuBackend;
#[cfg(feature = "gpu")]
use super::vello_gpu::VelloGpuBackend;

/// Draws frames into an image.
pub trait RenderBackend {
    /// Draws the frame as seen by the camera, and returns the resulting image as tightly packed RGBA8
    /// pixels of `camera.width` by `camera.height`, with premultiplied alpha.
    fn render(&mut self, frame: &FrameGeometry, camera: &Camera) -> Result<&[u8], MercError>;
}

/// Identifies one of the render backends.
///
/// The CPU backends are always available. The GPU backends, for which [`BackendKind::requires_gpu`]
/// holds, need the `gpu` feature (enabled by default): without it, [`BackendKind::create`] fails for them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(feature = "clap", derive(clap::ValueEnum))]
pub enum BackendKind {
    /// Uses `tiny-skia` to render the graph on the CPU.
    #[cfg_attr(feature = "clap", value(alias = "cpu"))]
    TinySkia,
    /// Uses `vello_cpu` to render the graph on the CPU.
    VelloCpu,
    /// Uses `femtovg` to render the graph on the GPU, with wgpu. Requires the `gpu` feature.
    #[cfg_attr(feature = "clap", value(alias = "gpu"))]
    Femtovg,
    /// Uses `vello` to render the graph on the GPU, with wgpu. Requires the `gpu` feature.
    VelloGpu,
}

impl BackendKind {
    /// All backends, in the order in which they are presented to the user.
    pub const ALL: [BackendKind; 4] = [
        BackendKind::TinySkia,
        BackendKind::VelloCpu,
        BackendKind::Femtovg,
        BackendKind::VelloGpu,
    ];

    /// Returns true iff this backend renders using wgpu.
    pub fn requires_gpu(self) -> bool {
        matches!(self, BackendKind::Femtovg | BackendKind::VelloGpu)
    }

    /// Creates the backend, the GPU context must be given for backends that [require](Self::requires_gpu) it.
    pub fn create(self, gpu: Option<&GpuContext>) -> Result<Box<dyn RenderBackend>, MercError> {
        let require_gpu = || gpu.ok_or_else(|| MercError::from(format!("The {self} backend requires a GPU context")));

        Ok(match self {
            BackendKind::TinySkia => Box::new(SkiaBackend::default()),
            BackendKind::VelloCpu => Box::new(VelloCpuBackend::default()),
            #[cfg(feature = "gpu")]
            BackendKind::Femtovg => Box::new(FemtovgBackend::new(require_gpu()?)?),
            #[cfg(feature = "gpu")]
            BackendKind::VelloGpu => Box::new(VelloGpuBackend::new(require_gpu()?)?),
            #[cfg(not(feature = "gpu"))]
            BackendKind::Femtovg | BackendKind::VelloGpu => {
                require_gpu()?;
                unreachable!("A GpuContext cannot be constructed without the gpu feature");
            }
        })
    }
}

impl fmt::Display for BackendKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            BackendKind::TinySkia => "tiny-skia (CPU)",
            BackendKind::VelloCpu => "vello (CPU)",
            BackendKind::Femtovg => "femtovg (GPU)",
            BackendKind::VelloGpu => "vello (GPU)",
        })
    }
}
