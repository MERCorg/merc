use kurbo::BezPath;
use kurbo::PathEl;
use merc_utilities::MercError;
use tiny_skia::FillRule;
use tiny_skia::Paint;
use tiny_skia::PathBuilder;
use tiny_skia::Pixmap;
use tiny_skia::Stroke;
use tiny_skia::Transform;

use crate::Camera;
use crate::FrameGeometry;
use crate::Painter;
use crate::RenderBackend;
use crate::Rgba8;

/// Renders on the CPU using `tiny-skia`.
pub(super) struct SkiaBackend {
    pixmap: Pixmap,
}

impl Default for SkiaBackend {
    fn default() -> Self {
        SkiaBackend {
            pixmap: Pixmap::new(1, 1).expect("A 1x1 pixmap is valid"),
        }
    }
}

impl RenderBackend for SkiaBackend {
    fn render(&mut self, frame: &FrameGeometry, camera: &Camera) -> Result<&[u8], MercError> {
        if self.pixmap.width() != camera.width || self.pixmap.height() != camera.height {
            self.pixmap = Pixmap::new(camera.width, camera.height)
                .ok_or_else(|| format!("Invalid canvas size {}x{}", camera.width, camera.height))?;
        }

        let [sx, ky, kx, sy, tx, ty] = camera.world_to_screen().as_coeffs().map(|c| c as f32);
        frame.paint(&mut SkiaPainter {
            pixmap: &mut self.pixmap,
            transform: Transform::from_row(sx, ky, kx, sy, tx, ty),
        });

        Ok(self.pixmap.data())
    }
}

struct SkiaPainter<'a> {
    pixmap: &'a mut Pixmap,
    transform: Transform,
}

impl Painter for SkiaPainter<'_> {
    fn clear(&mut self, color: Rgba8) {
        self.pixmap.fill(skia_color(color));
    }

    fn fill(&mut self, path: &BezPath, color: Rgba8) {
        if let Some(path) = skia_path(path) {
            self.pixmap
                .fill_path(&path, &skia_paint(color), FillRule::Winding, self.transform, None);
        }
    }

    fn stroke(&mut self, path: &BezPath, color: Rgba8) {
        if let Some(path) = skia_path(path) {
            self.pixmap
                .stroke_path(&path, &skia_paint(color), &Stroke::default(), self.transform, None);
        }
    }
}

fn skia_color(color: Rgba8) -> tiny_skia::Color {
    tiny_skia::Color::from_rgba8(color.r, color.g, color.b, color.a)
}

fn skia_paint(color: Rgba8) -> Paint<'static> {
    let mut paint = Paint::default();
    paint.set_color(skia_color(color));
    paint
}

/// Converts the path, returns `None` for an empty path.
fn skia_path(path: &BezPath) -> Option<tiny_skia::Path> {
    let point = |p: kurbo::Point| (p.x as f32, p.y as f32);

    let mut builder = PathBuilder::new();
    for element in path.elements() {
        match *element {
            PathEl::MoveTo(p) => {
                let (x, y) = point(p);
                builder.move_to(x, y);
            }
            PathEl::LineTo(p) => {
                let (x, y) = point(p);
                builder.line_to(x, y);
            }
            PathEl::QuadTo(p1, p2) => {
                let ((x1, y1), (x, y)) = (point(p1), point(p2));
                builder.quad_to(x1, y1, x, y);
            }
            PathEl::CurveTo(p1, p2, p3) => {
                let ((x1, y1), (x2, y2), (x, y)) = (point(p1), point(p2), point(p3));
                builder.cubic_to(x1, y1, x2, y2, x, y);
            }
            PathEl::ClosePath => builder.close(),
        }
    }
    builder.finish()
}
