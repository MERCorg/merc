use std::sync::Arc;

use log::info;

use merc_lts::LabelledTransitionSystem;
use merc_ltsgraph_lib::BackendKind;
use merc_ltsgraph_lib::Camera;
use merc_ltsgraph_lib::FrameGeometry;
use merc_ltsgraph_lib::GpuContext;
use merc_ltsgraph_lib::RenderBackend;
use merc_ltsgraph_lib::RenderSettings;
use merc_ltsgraph_lib::Scene;
use merc_ltsgraph_lib::Viewer;
use merc_utilities::MercError;

/// Owns the scene of the loaded LTS and the active render backend, which can be switched at any time.
pub struct Renderer {
    kind: BackendKind,
    backend: Box<dyn RenderBackend>,

    /// The GPU context, initialized when a GPU backend is first requested. A failed initialization is
    /// remembered so it is not retried.
    gpu: Option<Result<GpuContext, String>>,

    /// The scene of the currently loaded LTS.
    scene: Option<Scene>,
}

impl Default for Renderer {
    /// Starts with the tiny-skia backend, which is always available.
    fn default() -> Self {
        Renderer {
            kind: BackendKind::TinySkia,
            backend: BackendKind::TinySkia
                .create(None)
                .expect("The CPU backend can always be created"),
            gpu: None,
            scene: None,
        }
    }
}

impl Renderer {
    /// Returns the active backend.
    pub fn kind(&self) -> BackendKind {
        self.kind
    }

    /// Switches to the given backend, the active backend is kept when the new backend cannot be created.
    pub fn switch(&mut self, kind: BackendKind) -> Result<(), MercError> {
        if kind == self.kind {
            return Ok(());
        }

        let gpu = if kind.requires_gpu() {
            let gpu = self
                .gpu
                .get_or_insert_with(|| GpuContext::new().map_err(|e| e.to_string()));
            Some(gpu.as_ref().map_err(|e| MercError::from(e.clone()))?)
        } else {
            None
        };

        info!("Switching to the {kind} renderer");
        self.backend = kind.create(gpu)?;
        self.kind = kind;
        Ok(())
    }

    /// Replaces the scene by one for the given LTS.
    pub fn reload(&mut self, lts: Arc<LabelledTransitionSystem<String>>) {
        self.scene = Some(Scene::new(lts));
    }

    /// Computes the geometry of the viewer, returns `None` when no LTS has been loaded.
    pub fn geometry(&mut self, viewer: &Viewer, settings: &RenderSettings) -> Option<FrameGeometry> {
        Some(self.scene.as_mut()?.geometry(viewer, settings))
    }

    /// Renders the frame with the active backend, returning premultiplied RGBA8 pixels.
    pub fn render(&mut self, frame: &FrameGeometry, camera: &Camera) -> Result<&[u8], MercError> {
        self.backend.render(frame, camera)
    }
}
