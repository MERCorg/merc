use kurbo::Affine;
use kurbo::BezPath;
use merc_utilities::MercError;
use vello_cpu::Pixmap;
use vello_cpu::RenderContext;
use vello_cpu::Resources;
use vello_cpu::color::AlphaColor;
use vello_cpu::color::Srgb;
use vello_cpu::peniko::Fill;

use crate::Camera;
use crate::FrameGeometry;
use crate::Painter;
use crate::RenderBackend;
use crate::Rgba8;

/// Renders on the CPU using `vello_cpu`.
pub(super) struct VelloCpuBackend {
    context: RenderContext,
    resources: Resources,
    pixmap: Pixmap,
}

impl Default for VelloCpuBackend {
    fn default() -> Self {
        VelloCpuBackend {
            context: RenderContext::new(1, 1),
            resources: Resources::new(),
            pixmap: Pixmap::new(1, 1),
        }
    }
}

impl RenderBackend for VelloCpuBackend {
    fn render(&mut self, frame: &FrameGeometry, camera: &Camera) -> Result<&[u8], MercError> {
        let (Ok(width), Ok(height)) = (u16::try_from(camera.width), u16::try_from(camera.height)) else {
            return Err(format!("Canvas size {}x{} is too large for vello", camera.width, camera.height).into());
        };

        if self.context.width() != width || self.context.height() != height {
            self.context = RenderContext::new(width, height);
            self.pixmap = Pixmap::new(width, height);
        } else {
            self.context.reset();
        }

        self.context.set_fill_rule(Fill::NonZero);
        self.context.set_stroke(kurbo::Stroke::new(1.0));
        frame.paint(&mut VelloCpuPainter {
            context: &mut self.context,
            camera,
        });

        self.context.flush();
        self.context.render(&mut self.pixmap, &mut self.resources);

        Ok(self.pixmap.data_as_u8_slice())
    }
}

struct VelloCpuPainter<'a> {
    context: &'a mut RenderContext,
    camera: &'a Camera,
}

impl Painter for VelloCpuPainter<'_> {
    fn clear(&mut self, color: Rgba8) {
        self.context.set_transform(Affine::IDENTITY);
        self.context.set_paint(vello_color(color));
        self.context.fill_rect(&kurbo::Rect::new(
            0.0,
            0.0,
            self.camera.width as f64,
            self.camera.height as f64,
        ));
        self.context.set_transform(self.camera.world_to_screen());
    }

    fn fill(&mut self, path: &BezPath, color: Rgba8) {
        self.context.set_paint(vello_color(color));
        self.context.fill_path(path);
    }

    fn stroke(&mut self, path: &BezPath, color: Rgba8) {
        self.context.set_paint(vello_color(color));
        self.context.stroke_path(path);
    }
}

fn vello_color(color: Rgba8) -> AlphaColor<Srgb> {
    AlphaColor::from_rgba8(color.r, color.g, color.b, color.a)
}
