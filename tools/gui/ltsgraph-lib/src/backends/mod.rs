//! The render backends, which all draw a [`FrameGeometry`] into an RGBA8 image.

use std::fmt;

use merc_utilities::MercError;

use crate::Camera;
use crate::FrameGeometry;

#[cfg(feature = "gpu")]
mod femtovg;
#[cfg(feature = "gpu")]
mod gpu;
mod skia;
mod vello_cpu;
#[cfg(feature = "gpu")]
mod vello_gpu;

#[cfg(not(feature = "gpu"))]
mod no_gpu {
    use merc_utilities::MercError;

    /// Stands in for the GPU context when GPU support is disabled, it cannot be constructed.
    pub enum GpuContext {}

    impl GpuContext {
        /// Always fails, since GPU support was not enabled.
        pub fn new() -> Result<GpuContext, MercError> {
            Err("GPU support was not enabled in this build".into())
        }
    }
}

#[cfg(feature = "gpu")]
pub use gpu::GpuContext;
#[cfg(not(feature = "gpu"))]
pub use no_gpu::GpuContext;
use skia::SkiaBackend;
use vello_cpu::VelloCpuBackend;

/// Draws frames into an image.
pub trait RenderBackend {
    /// Draws the frame as seen by the camera, and returns the resulting image as tightly packed RGBA8
    /// pixels of `camera.width` by `camera.height`, with premultiplied alpha.
    fn render(&mut self, frame: &FrameGeometry, camera: &Camera) -> Result<&[u8], MercError>;
}

/// Identifies one of the render backends.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(feature = "clap", derive(clap::ValueEnum))]
pub enum BackendKind {
    /// Uses `tiny-skia` to render the graph on the CPU.
    #[cfg_attr(feature = "clap", value(alias = "cpu"))]
    TinySkia,
    /// Uses `vello_cpu` to render the graph on the CPU.
    VelloCpu,
    /// Uses `femtovg` to render the graph on the GPU, with wgpu.
    #[cfg_attr(feature = "clap", value(alias = "gpu"))]
    Femtovg,
    /// Uses `vello` to render the graph on the GPU, with wgpu.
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
            BackendKind::Femtovg => Box::new(femtovg::FemtovgBackend::new(require_gpu()?)?),
            #[cfg(feature = "gpu")]
            BackendKind::VelloGpu => Box::new(vello_gpu::VelloGpuBackend::new(require_gpu()?)?),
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

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use glam::Vec2;
    use glam::Vec3;
    use kurbo::Point;
    use merc_lts::read_aut;

    use crate::BackendKind;
    use crate::Camera;
    use crate::GpuContext;
    use crate::GraphLayout;
    use crate::RenderSettings;
    use crate::Scene;
    use crate::Viewer;

    /// Renders two states with a zoomed and translated camera, and checks that every backend draws the
    /// initial state at the screen position given by the camera.
    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_backends_agree_on_camera() {
        let lts = Arc::new(read_aut("des (0,1,2)\n(0,\"a\",1)\n".as_bytes()).unwrap());

        let mut layout = GraphLayout::new(lts.clone());
        layout.layout_states[0].position = Vec3::new(-20.0, 0.0, 0.0);
        layout.layout_states[1].position = Vec3::new(20.0, 0.0, 0.0);

        let mut viewer = Viewer::new(lts.clone());
        viewer.update(&layout);

        let settings = RenderSettings {
            camera: Camera {
                translation: Vec2::new(10.0, -5.0),
                zoom: 2.0,
                width: 203,
                height: 101,
            },
            state_radius: 5.0,
            label_text_size: 14.0,
            draw_action_labels: true,
        };
        let frame = Scene::new(lts).geometry(&viewer, &settings);

        let initial = settings.camera.world_to_screen() * Point::new(-20.0, 0.0);
        let index = (initial.y.round() as usize * settings.camera.width as usize + initial.x.round() as usize) * 4;

        let gpu = GpuContext::new().ok();

        for kind in BackendKind::ALL {
            if kind.requires_gpu() && gpu.is_none() {
                // Skip when no GPU adapter is available, such as on CI.
                continue;
            }

            let mut backend = kind.create(gpu.as_ref()).unwrap();
            let image = backend.render(&frame, &settings.camera).unwrap();
            assert_eq!(
                image.len(),
                (settings.camera.width * settings.camera.height * 4) as usize,
                "{kind}"
            );

            let pixel = &image[index..index + 4];
            assert!(
                pixel[0] < 200 && pixel[1] > 200 && pixel[2] < 200,
                "{kind} should draw the initial state at {initial:?}, but found {pixel:?}"
            );
        }
    }
}
