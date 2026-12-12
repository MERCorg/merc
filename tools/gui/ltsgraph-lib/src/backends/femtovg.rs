use femtovg::Canvas;
use femtovg::Paint;
use femtovg::Path;
use femtovg::Transform2D;
use femtovg::renderer::WGPURenderer;
use kurbo::BezPath;
use kurbo::PathEl;
use merc_utilities::MercError;

use super::gpu::GpuContext;
use super::gpu::ReadbackTarget;
use crate::Camera;
use crate::FrameGeometry;
use crate::Painter;
use crate::RenderBackend;
use crate::Rgba8;

/// Renders on the GPU using `femtovg`.
pub(super) struct FemtovgBackend {
    gpu: GpuContext,
    canvas: Canvas<WGPURenderer>,
    target: ReadbackTarget,
}

impl FemtovgBackend {
    pub(super) fn new(gpu: &GpuContext) -> Result<Self, MercError> {
        let canvas = Canvas::new(WGPURenderer::new(gpu.device.clone(), gpu.queue.clone()))?;
        let target = ReadbackTarget::new(
            &gpu.device,
            wgpu::TextureFormat::Rgba8UnormSrgb,
            wgpu::TextureUsages::RENDER_ATTACHMENT,
        );

        Ok(FemtovgBackend {
            gpu: gpu.clone(),
            canvas,
            target,
        })
    }
}

impl RenderBackend for FemtovgBackend {
    fn render(&mut self, frame: &FrameGeometry, camera: &Camera) -> Result<&[u8], MercError> {
        paint_frame(&mut self.canvas, frame, camera);

        let texture = self.target.texture(&self.gpu.device, camera.width, camera.height);
        let commands = self
            .canvas
            .flush_to_output(texture)
            .ok_or("Failed to flush the femtovg canvas")?;

        self.target.read(&self.gpu, Some(commands))
    }
}

/// Paints the frame into the canvas, generic over the renderer so it can be tested without a GPU.
fn paint_frame<T: femtovg::Renderer>(canvas: &mut Canvas<T>, frame: &FrameGeometry, camera: &Camera) {
    canvas.set_size(camera.width, camera.height, 1.0);
    canvas.reset();
    frame.paint(&mut FemtovgPainter { canvas, camera });
}

struct FemtovgPainter<'a, T: femtovg::Renderer> {
    canvas: &'a mut Canvas<T>,
    camera: &'a Camera,
}

impl<T: femtovg::Renderer> Painter for FemtovgPainter<'_, T> {
    fn clear(&mut self, color: Rgba8) {
        self.canvas
            .clear_rect(0, 0, self.camera.width, self.camera.height, femtovg_color(color));

        // The canvas transformation is premultiplied, so set it once instead of composing translations
        // and scales, which would be applied in the reverse order.
        let [a, b, c, d, x, y] = self.camera.world_to_screen().as_coeffs().map(|c| c as f32);
        self.canvas.reset_transform();
        self.canvas.set_transform(&Transform2D::new(a, b, c, d, x, y));
    }

    fn fill(&mut self, path: &BezPath, color: Rgba8) {
        self.canvas
            .fill_path(&femtovg_path(path), &Paint::color(femtovg_color(color)));
    }

    fn stroke(&mut self, path: &BezPath, color: Rgba8) {
        let mut paint = Paint::color(femtovg_color(color));
        paint.set_line_width(1.0);
        self.canvas.stroke_path(&femtovg_path(path), &paint);
    }
}

fn femtovg_color(color: Rgba8) -> femtovg::Color {
    femtovg::Color::rgba(color.r, color.g, color.b, color.a)
}

fn femtovg_path(path: &BezPath) -> Path {
    let mut result = Path::new();
    for element in path.elements() {
        match *element {
            PathEl::MoveTo(p) => result.move_to(p.x as f32, p.y as f32),
            PathEl::LineTo(p) => result.line_to(p.x as f32, p.y as f32),
            PathEl::QuadTo(p1, p2) => result.quad_to(p1.x as f32, p1.y as f32, p2.x as f32, p2.y as f32),
            PathEl::CurveTo(p1, p2, p3) => result.bezier_to(
                p1.x as f32,
                p1.y as f32,
                p2.x as f32,
                p2.y as f32,
                p3.x as f32,
                p3.y as f32,
            ),
            PathEl::ClosePath => result.close(),
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use femtovg::Canvas;
    use femtovg::renderer::Void;
    use merc_lts::read_aut;

    use super::paint_frame;
    use crate::RenderSettings;
    use crate::Scene;
    use crate::Viewer;

    #[test]
    fn test_femtovg_paint_frame() {
        let file = include_str!("../../../../../examples/lts/abp.aut");
        let lts = Arc::new(read_aut(file.as_bytes()).unwrap());

        let viewer = Viewer::new(lts.clone());
        let mut settings = RenderSettings {
            state_radius: 10.0,
            label_text_size: 12.0,
            ..Default::default()
        };
        settings.camera.width = 800;
        settings.camera.height = 600;
        let frame = Scene::new(lts).geometry(&viewer, &settings);

        let mut canvas = Canvas::new(Void).unwrap();
        paint_frame(&mut canvas, &frame, &settings.camera);
    }
}
