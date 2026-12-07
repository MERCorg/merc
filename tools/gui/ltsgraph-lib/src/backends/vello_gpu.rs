use kurbo::Affine;
use kurbo::BezPath;
use merc_utilities::MercError;
use vello::AaConfig;
use vello::AaSupport;
use vello::RenderParams;
use vello::Renderer;
use vello::RendererOptions;
use vello::Scene;
use vello::peniko::Color;
use vello::peniko::Fill;

use super::gpu::GpuContext;
use super::gpu::ReadbackTarget;
use crate::Camera;
use crate::FrameGeometry;
use crate::Painter;
use crate::RenderBackend;
use crate::Rgba8;

/// Renders on the GPU using `vello`.
pub(super) struct VelloGpuBackend {
    gpu: GpuContext,
    renderer: Renderer,
    scene: Scene,
    target: ReadbackTarget,
}

impl VelloGpuBackend {
    pub(super) fn new(gpu: &GpuContext) -> Result<Self, MercError> {
        let renderer = Renderer::new(
            &gpu.device,
            RendererOptions {
                antialiasing_support: AaSupport::area_only(),
                ..Default::default()
            },
        )
        .map_err(|e| MercError::from(format!("Failed to create the vello renderer: {e}")))?;

        // Vello renders using compute shaders, so it requires a storage texture without sRGB conversion.
        let target = ReadbackTarget::new(
            &gpu.device,
            wgpu::TextureFormat::Rgba8Unorm,
            wgpu::TextureUsages::STORAGE_BINDING,
        );

        Ok(VelloGpuBackend {
            gpu: gpu.clone(),
            renderer,
            scene: Scene::new(),
            target,
        })
    }
}

impl RenderBackend for VelloGpuBackend {
    fn render(&mut self, frame: &FrameGeometry, camera: &Camera) -> Result<&[u8], MercError> {
        let mut painter = VelloPainter {
            scene: &mut self.scene,
            transform: camera.world_to_screen(),
            base_color: Color::WHITE,
        };
        painter.scene.reset();
        frame.paint(&mut painter);
        let base_color = painter.base_color;

        let view = self
            .target
            .texture(&self.gpu.device, camera.width, camera.height)
            .create_view(&wgpu::TextureViewDescriptor::default());
        self.renderer
            .render_to_texture(
                &self.gpu.device,
                &self.gpu.queue,
                &self.scene,
                &view,
                &RenderParams {
                    base_color,
                    width: camera.width,
                    height: camera.height,
                    antialiasing_method: AaConfig::Area,
                },
            )
            .map_err(|e| MercError::from(format!("Failed to render with vello: {e}")))?;

        self.target.read(&self.gpu, None)
    }
}

struct VelloPainter<'a> {
    scene: &'a mut Scene,
    transform: Affine,
    /// The background color, which vello applies when rendering the scene.
    base_color: Color,
}

impl Painter for VelloPainter<'_> {
    fn clear(&mut self, color: Rgba8) {
        self.base_color = vello_color(color);
    }

    fn fill(&mut self, path: &BezPath, color: Rgba8) {
        self.scene
            .fill(Fill::NonZero, self.transform, vello_color(color), None, path);
    }

    fn stroke(&mut self, path: &BezPath, color: Rgba8) {
        self.scene
            .stroke(&kurbo::Stroke::new(1.0), self.transform, vello_color(color), None, path);
    }
}

fn vello_color(color: Rgba8) -> Color {
    Color::from_rgba8(color.r, color.g, color.b, color.a)
}
