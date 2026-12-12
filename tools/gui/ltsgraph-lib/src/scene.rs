use std::sync::Arc;

use cosmic_text::Metrics;
use glam::Vec2;
use glam::Vec3Swizzles;
use kurbo::Affine;
use kurbo::BezPath;
use kurbo::Circle;
use kurbo::Point;
use kurbo::Shape;
use merc_lts::LTS;
use merc_lts::LabelledTransitionSystem;

use crate::Camera;
use crate::Viewer;
use crate::text_cache::TextCache;

/// Settings controlling how the graph is drawn for a single frame.
#[derive(Clone, Debug, Default)]
pub struct RenderSettings {
    /// The visible part of the graph.
    pub camera: Camera,
    /// The radius of a state, in graph coordinates.
    pub state_radius: f32,
    /// The height of the action labels, in graph coordinates.
    pub label_text_size: f32,
    /// Whether the action labels of the transitions are drawn.
    pub draw_action_labels: bool,
}

/// A straight (not premultiplied) sRGB color with 8 bits per channel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rgba8 {
    pub r: u8,
    pub g: u8,
    pub b: u8,
    pub a: u8,
}

impl Rgba8 {
    pub const BLACK: Rgba8 = Rgba8::opaque(0, 0, 0);
    pub const WHITE: Rgba8 = Rgba8::opaque(255, 255, 255);
    pub const GREEN: Rgba8 = Rgba8::opaque(100, 255, 100);

    pub const fn opaque(r: u8, g: u8, b: u8) -> Rgba8 {
        Rgba8 { r, g, b, a: 255 }
    }
}

/// Determines how a state is drawn. Every style is a separate layer of the [`FrameGeometry`], drawn in
/// the order of [`StateStyle::ALL`] so later styles end up on top.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StateStyle {
    Normal,
    Initial,
}

impl StateStyle {
    /// All styles in drawing order.
    pub const ALL: [StateStyle; 2] = [StateStyle::Normal, StateStyle::Initial];

    /// The fill color of a state with this style.
    pub fn fill(self) -> Rgba8 {
        match self {
            StateStyle::Normal => Rgba8::WHITE,
            StateStyle::Initial => Rgba8::GREEN,
        }
    }
}

/// The geometry of a single frame in graph coordinates, independent of the render backend.
#[derive(Default)]
pub struct FrameGeometry {
    /// Edge lines, edge handles and self loops.
    pub edges: BezPath,
    /// Arrow heads of the edges.
    pub arrows: BezPath,
    /// The outlines of all action labels.
    pub labels: BezPath,
    /// The states for every style, indexed by `StateStyle as usize`.
    pub states: [BezPath; StateStyle::ALL.len()],
}

/// The drawing operations that a render backend provides, all paths are in graph coordinates.
pub trait Painter {
    /// Fills the whole screen with the given color.
    fn clear(&mut self, color: Rgba8);

    /// Fills the given path using the non-zero fill rule.
    fn fill(&mut self, path: &BezPath, color: Rgba8);

    /// Strokes the given path with a line width of one.
    fn stroke(&mut self, path: &BezPath, color: Rgba8);
}

impl FrameGeometry {
    /// Draws the frame using the given painter. This defines the drawing order for all backends.
    pub fn paint(&self, painter: &mut impl Painter) {
        painter.clear(Rgba8::WHITE);

        painter.stroke(&self.edges, Rgba8::BLACK);
        painter.fill(&self.arrows, Rgba8::BLACK);
        painter.fill(&self.labels, Rgba8::BLACK);

        // Draw the states on top of the edges.
        for style in StateStyle::ALL {
            let path = &self.states[style as usize];
            painter.fill(path, style.fill());
            painter.stroke(path, Rgba8::BLACK);
        }
    }
}

/// Computes the [`FrameGeometry`] of an LTS, caching the outlines of the action labels.
pub struct Scene {
    lts: Arc<LabelledTransitionSystem<String>>,
    text_cache: TextCache,

    /// The shaped label buffers.
    buffers: Vec<cosmic_text::Buffer>,

    /// The outlines of the labels, with the origin at the label position.
    outlines: Vec<BezPath>,

    /// The text size for which the outlines were generated.
    outline_size: f32,
}

impl Scene {
    pub fn new(lts: Arc<LabelledTransitionSystem<String>>) -> Self {
        let mut text_cache = TextCache::new();
        let buffers: Vec<_> = lts
            .labels()
            .iter()
            .map(|label| text_cache.create_buffer(label, Metrics::new(12.0, 12.0)))
            .collect();

        Scene {
            lts,
            text_cache,
            buffers,
            outlines: vec![],
            outline_size: 0.0,
        }
    }

    /// Computes the geometry of the graph as shown by the viewer.
    pub fn geometry(&mut self, viewer: &Viewer, settings: &RenderSettings) -> FrameGeometry {
        if settings.draw_action_labels {
            self.update_labels(settings.label_text_size);
        }

        let mut geometry = FrameGeometry::default();
        let state_radius = settings.state_radius;
        let circle = |path: &mut BezPath, center: Vec2, r: f32| {
            path.extend(Circle::new((center.x as f64, center.y as f64), r as f64).path_elements(0.1));
        };
        let point = |v: Vec2| Point::new(v.x as f64, v.y as f64);

        for state_index in self.lts.iter_states() {
            let state_view = &viewer.state_view()[state_index];

            // For now we only draw 2D graphs properly
            debug_assert!(state_view.position.z.abs() < 0.01);

            for (transition_index, transition) in self.lts.outgoing_transitions(state_index).enumerate() {
                let to_state_view = &viewer.state_view()[transition.to];
                let transition_view = &state_view.outgoing[transition_index];

                let label_position = if transition.to != state_index {
                    geometry.edges.move_to(point(state_view.position.xy()));
                    geometry.edges.line_to(point(to_state_view.position.xy()));

                    // The arrow head is just outside the target state, pointing along the edge.
                    let direction = (state_view.position - to_state_view.position).normalize();
                    let angle = -direction.xy().angle_to(Vec2::new(0.0, -1.0));
                    let transform =
                        Affine::translate(point(to_state_view.position.xy()).to_vec2()) * Affine::rotate(angle as f64);
                    let r = state_radius as f64;
                    geometry.arrows.move_to(transform * Point::new(0.0, -r - 0.5));
                    geometry.arrows.line_to(transform * Point::new(2.0, -r - 5.5));
                    geometry.arrows.line_to(transform * Point::new(-2.0, -r - 5.5));
                    geometry.arrows.close_path();

                    // The edge handle
                    let middle = (to_state_view.position + state_view.position) / 2.0;
                    circle(&mut geometry.edges, (middle + transition_view.handle_offset).xy(), 1.0);

                    middle
                } else {
                    // A self loop: a circle through the state and the handle.
                    let middle = (2.0 * state_view.position + transition_view.handle_offset) / 2.0;
                    circle(
                        &mut geometry.edges,
                        middle.xy(),
                        transition_view.handle_offset.length() / 2.0,
                    );
                    circle(
                        &mut geometry.edges,
                        (state_view.position + transition_view.handle_offset).xy(),
                        1.0,
                    );
                    state_view.position + transition_view.handle_offset
                };

                if settings.draw_action_labels {
                    let offset = Affine::translate(point(label_position.xy()).to_vec2());
                    geometry.labels.extend(
                        self.outlines[*transition.label]
                            .elements()
                            .iter()
                            .map(|el| offset * *el),
                    );
                }
            }
        }

        for (index, state_view) in viewer.state_view().iter().enumerate() {
            let style = if index != *self.lts.initial_state_index() {
                StateStyle::Normal
            } else {
                StateStyle::Initial
            };
            circle(
                &mut geometry.states[style as usize],
                state_view.position.xy(),
                state_radius,
            );
        }

        geometry
    }

    /// Regenerates the label outlines when the text size has changed.
    fn update_labels(&mut self, label_text_size: f32) {
        if self.outlines.len() == self.buffers.len() && self.outline_size == label_text_size {
            return;
        }

        let metrics = Metrics::new(label_text_size, label_text_size);
        self.outlines.clear();
        for buffer in &mut self.buffers {
            self.text_cache.resize(buffer, metrics);
            self.outlines.push(self.text_cache.outline(buffer));
        }
        self.outline_size = label_text_size;
    }
}
