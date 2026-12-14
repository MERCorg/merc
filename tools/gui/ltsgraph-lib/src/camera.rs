use glam::Vec2;
use kurbo::Affine;
use kurbo::Point;

/// Describes which part of the graph is visible on a screen of a given size.
///
/// This is the single definition of the transformation from graph (world) coordinates to screen
/// (pixel) coordinates, used by every render backend and for mapping mouse positions back to the
/// graph.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Camera {
    /// Translation applied to the graph before zooming, the graph point `-translation` is shown at
    /// the center of the screen.
    pub translation: Vec2,
    /// The zoom level, where one unit in the graph is `zoom` pixels on the screen.
    pub zoom: f32,
    /// The width of the screen in pixels.
    pub width: u32,
    /// The height of the screen in pixels.
    pub height: u32,
}

impl Default for Camera {
    /// Shows the graph origin unscaled on a screen of a single pixel.
    fn default() -> Self {
        Camera::new(Vec2::ZERO, 1.0, 1, 1)
    }
}

impl Camera {
    /// Creates a camera with the given translation and zoom, for a screen of `width` by `height` pixels.
    pub fn new(translation: Vec2, zoom: f32, width: u32, height: u32) -> Camera {
        Camera {
            translation,
            zoom,
            width,
            height,
        }
    }

    /// Returns the transformation from graph coordinates to screen coordinates.
    pub fn world_to_screen(&self) -> Affine {
        Affine::translate((self.width as f64 / 2.0, self.height as f64 / 2.0))
            * Affine::scale(self.zoom as f64)
            * Affine::translate((self.translation.x as f64, self.translation.y as f64))
    }

    /// Maps a point in screen coordinates to graph coordinates.
    pub fn screen_to_world(&self, position: Vec2) -> Vec2 {
        let point = self.world_to_screen().inverse() * Point::new(position.x as f64, position.y as f64);
        Vec2::new(point.x as f32, point.y as f32)
    }
}

#[cfg(test)]
mod tests {
    use glam::Vec2;
    use kurbo::Point;

    use super::Camera;

    #[test]
    fn test_screen_to_world_inverts_world_to_screen() {
        let camera = Camera::new(Vec2::new(12.0, -7.5), 3.25, 801, 599);

        for point in [Vec2::ZERO, Vec2::new(-100.0, 42.0), Vec2::new(3.5, 1000.0)] {
            let screen = camera.world_to_screen() * Point::new(point.x as f64, point.y as f64);
            let world = camera.screen_to_world(Vec2::new(screen.x as f32, screen.y as f32));
            assert!(world.distance(point) < 1e-3, "{world} differs from {point}");
        }
    }

    #[test]
    fn test_negated_translation_shows_point_at_screen_center() {
        let point = Vec2::new(30.0, -20.0);
        let camera = Camera::new(-point, 2.0, 200, 100);

        let screen = camera.world_to_screen() * Point::new(point.x as f64, point.y as f64);
        assert!((screen.x - 100.0).abs() < 1e-3 && (screen.y - 50.0).abs() < 1e-3);
    }
}
