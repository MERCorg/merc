use std::sync::Arc;

use glam::Vec2;
use glam::Vec3;
use kurbo::Point;
use merc_lts::read_aut;

use merc_ltsgraph_lib::BackendKind;
use merc_ltsgraph_lib::Camera;
use merc_ltsgraph_lib::GpuContext;
use merc_ltsgraph_lib::GraphLayout;
use merc_ltsgraph_lib::RenderSettings;
use merc_ltsgraph_lib::Scene;
use merc_ltsgraph_lib::Viewer;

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
        camera: Camera::new(Vec2::new(10.0, -5.0), 2.0, 203, 101),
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
