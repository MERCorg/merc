use std::hint::black_box;
use std::sync::Arc;

use criterion::Criterion;
use criterion::criterion_group;
use criterion::criterion_main;
use merc_lts::read_aut;
use merc_ltsgraph_lib::BackendKind;
use merc_ltsgraph_lib::GraphLayout;
use merc_ltsgraph_lib::RenderSettings;
use merc_ltsgraph_lib::Scene;
use merc_ltsgraph_lib::Viewer;

/// Render the alternating bit protocol with some settings, using the scene construction and the CPU backends.
pub fn criterion_benchmark_viewer(c: &mut Criterion) {
    let file = include_str!("../../../../../examples/lts/abp.aut");
    let lts = Arc::new(read_aut(file.as_bytes()).unwrap());

    let viewer = Viewer::new(lts.clone());
    let mut scene = Scene::new(lts);

    for (name, draw_action_labels) in [("", true), (" (no text)", false)] {
        let mut settings = RenderSettings {
            state_radius: 5.0,
            label_text_size: 14.0,
            draw_action_labels,
            ..Default::default()
        };
        settings.camera.width = 800;
        settings.camera.height = 600;

        c.bench_function(&format!("ltsgraph scene{name}"), |bencher| {
            bencher.iter(|| black_box(scene.geometry(&viewer, &settings)));
        });

        let frame = scene.geometry(&viewer, &settings);
        for kind in BackendKind::ALL.into_iter().filter(|kind| !kind.requires_gpu()) {
            let mut backend = kind.create(None).unwrap();
            c.bench_function(&format!("ltsgraph viewer {kind}{name}"), |bencher| {
                bencher.iter(|| {
                    black_box(backend.render(&frame, &settings.camera).unwrap());
                });
            });
        }
    }
}

/// Perform layouting the alternating bit protocol with some settings.
pub fn criterion_benchmark_layout(c: &mut Criterion) {
    let file = include_str!("../../../../../examples/lts/abp.aut");
    let lts = Arc::new(read_aut(file.as_bytes()).unwrap());

    let mut layout = GraphLayout::new(lts);

    c.bench_function("ltsgraph layout", |bencher| {
        bencher.iter(|| {
            layout.update(5.0, 1.0, 0.01);
        });
    });
}

criterion_group!(benches, criterion_benchmark_viewer, criterion_benchmark_layout,);
criterion_main!(benches);
