// This is a GUI application
#![windows_subsystem = "windows"]
// Suppress unreachable_pub for Slint-generated code (binary crate has no external API).
#![allow(unreachable_pub)]

slint::include_modules!();

use std::path::Path;
use std::process::ExitCode;
use std::sync::Arc;
use std::sync::Mutex;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::Ordering;
use std::time::Instant;

use clap::Parser;
use glam::Vec2;
use log::debug;
use log::info;
use log::warn;
use slint::Image;
use slint::ModelRc;
use slint::Rgba8Pixel;
use slint::SharedPixelBuffer;
use slint::SharedString;
use slint::VecModel;
use slint::invoke_from_event_loop;
use slint::quit_event_loop;

use merc_io::LargeFormatter;
use merc_lts::LTS;
use merc_lts::LabelledTransitionSystem;
use merc_lts::LtsFormat;
use merc_lts::apply_lts;
use merc_lts::guess_lts_format_from_extension;
use merc_lts::read_explicit_lts;
use merc_ltsgraph_lib::BackendKind;
use merc_ltsgraph_lib::Camera;
use merc_ltsgraph_lib::GraphLayout;
use merc_ltsgraph_lib::RenderSettings;
use merc_ltsgraph_lib::Viewer;
use merc_tools::VerbosityFlag;
use merc_tools::Version;
use merc_tools::VersionFlag;
use merc_tools::init_console;
use merc_tools::report_error;
use merc_utilities::MercError;
use merc_utilities::Timing;

use merc_ltsgraph::PauseableThread;
use merc_ltsgraph::Renderer;
use merc_ltsgraph::show_error_dialog;

/// A GUI tool to view labelled transition systems.
#[derive(Parser, Debug)]
#[command(about = "A labelled transition system GUI tool")]
pub struct Cli {
    #[command(flatten)]
    version: VersionFlag,

    #[command(flatten)]
    verbosity: VerbosityFlag,

    /// Path to the labelled transition system to load on startup.
    #[arg(value_name = "FILE")]
    labelled_transition_system: Option<String>,

    /// Explicitly specify the LTS format.
    #[arg(long)]
    lts_format: Option<LtsFormat>,

    /// The initial render backend, which can be changed in the View menu.
    #[arg(long, default_value_t = BackendKind::TinySkia, value_enum)]
    viewer: BackendKind,

    /// Print timing information after loading an LTS.
    #[arg(long)]
    timings: bool,
}

/// The graph layout, viewer state and cached LTS for the LTS currently being displayed.
struct ReloadState {
    graph_layout: Option<GraphLayout>,
    viewer: Option<Viewer>,
    lts: Option<Arc<LabelledTransitionSystem<String>>>,
    /// Set when `lts` has changed and the render thread's cached renderer still needs rebuilding.
    reload_lts: bool,
}

/// Contains all the GUI related state information, both the graph layout and the viewer state.
struct State {
    reload: Mutex<ReloadState>,
    canvas: Arc<Mutex<SharedPixelBuffer<Rgba8Pixel>>>,
    /// Whether the layout simulation is enabled, so layout-parameter changes only restart it while running.
    simulation_enabled: AtomicBool,
    /// The render backend that the render thread should switch to.
    requested_backend: Mutex<Option<BackendKind>>,
}

#[derive(Clone, Default)]
pub struct GuiSettings {
    // Layout related settings
    pub handle_length: f32,
    pub repulsion_strength: f32,
    pub delta: f32,

    // View related settings
    pub width: u32,
    pub height: u32,
    pub state_radius: f32,
    pub label_text_size: f32,
    pub draw_action_labels: bool,

    pub zoom_level: f32,
    pub view_x: f32,
    pub view_y: f32,
}

impl GuiSettings {
    pub fn new() -> GuiSettings {
        GuiSettings {
            width: 1,
            height: 1,
            zoom_level: 1.0,
            ..Default::default()
        }
    }

    /// Converts the GUI settings to the render settings, which are used for
    /// rendering the graph.
    pub fn to_render_settings(&self) -> RenderSettings {
        RenderSettings {
            camera: Camera::new(
                Vec2::new(self.view_x, self.view_y),
                self.zoom_level,
                self.width,
                self.height,
            ),
            state_radius: self.state_radius,
            label_text_size: self.label_text_size,
            draw_action_labels: self.draw_action_labels,
        }
    }
}

/// Returns the entries of the renderer menu, a new model is needed to reset the checkmarks that
/// activating a checkable menu item toggles.
fn backend_entries(active: BackendKind) -> ModelRc<BackendEntry> {
    ModelRc::new(VecModel::from(
        BackendKind::ALL
            .iter()
            .map(|kind| BackendEntry {
                name: SharedString::from(kind.to_string()),
                active: *kind == active,
            })
            .collect::<Vec<_>>(),
    ))
}

fn main() -> ExitCode {
    report_error(run())
}

fn run() -> Result<(), MercError> {
    // Attach the standard output to the command line.
    let _console = init_console()?;

    let cli = Cli::parse();

    env_logger::Builder::new()
        .filter_level(cli.verbosity.log_level_filter())
        .parse_default_env()
        .init();

    if cli.version.into() {
        eprintln!("{}", Version);
        return Ok(());
    }

    // Stores the shared state of the GUI components.
    let settings = Arc::new(Mutex::new(GuiSettings::new()));
    let state = Arc::new(State {
        reload: Mutex::new(ReloadState {
            graph_layout: None,
            viewer: None,
            lts: None,
            reload_lts: false,
        }),
        canvas: Arc::new(Mutex::new(SharedPixelBuffer::new(1, 1))),
        simulation_enabled: AtomicBool::new(true),
        // The render thread starts with the CPU backend and switches to the requested one, which
        // reports failures in the same way as switching from the menu.
        requested_backend: Mutex::new(Some(cli.viewer)),
    });

    // Initialize the GUI, but show it later.
    let app = Application::new()?;
    {
        let app_weak = app.as_weak();
        let settings = settings.clone();

        app.on_settings_changed(move || {
            // Request the settings for the next simulation tick.
            if let Some(app) = app_weak.upgrade() {
                let mut settings = settings.lock().expect("Lock poisoned!");
                settings.handle_length = app.global::<Settings>().get_handle_length();
                settings.repulsion_strength = app.global::<Settings>().get_repulsion_strength();
                settings.delta = app.global::<Settings>().get_timestep();
                settings.state_radius = app.global::<Settings>().get_state_radius();

                settings.draw_action_labels = app.global::<Settings>().get_draw_action_labels();
                settings.zoom_level = app.global::<Settings>().get_zoom_level();
                settings.view_x = app.global::<Settings>().get_view_x();
                settings.view_y = app.global::<Settings>().get_view_y();
                settings.label_text_size = app.global::<Settings>().get_label_text_height();
            }
        });
    };

    // Trigger it once to set the default values.
    app.invoke_settings_changed();

    // Render the view continuously, but only update the canvas when necessary
    let render_handle = {
        let state = state.clone();
        let app_weak: slint::Weak<Application> = app.as_weak();
        let settings = settings.clone();

        Arc::new(PauseableThread::new(
            "ltsgraph canvas worker",
            || Ok(Renderer::default()),
            move |renderer| {
                let requested_backend = state.requested_backend.lock().expect("Lock poisoned!").take();
                if let Some(kind) = requested_backend {
                    if let Err(e) = renderer.switch(kind) {
                        let message = format!("Cannot use the {kind} renderer, keeping {}: {e}", renderer.kind());
                        let _ = invoke_from_event_loop(move || {
                            let _ = show_error_dialog("Renderer error", &message);
                        });
                    }

                    // Always report the active backend, so the menu reflects a failed switch.
                    let active = renderer.kind();
                    let app_weak = app_weak.clone();
                    let _ = invoke_from_event_loop(move || {
                        if let Some(app) = app_weak.upgrade() {
                            app.set_backends(backend_entries(active));
                        }
                    });
                }

                let render_settings = settings.lock().expect("Lock poisoned!").to_render_settings();
                let camera = render_settings.camera;

                // Only hold the lock while computing the geometry, so the renderer rebuild (from `lts`) and
                // the geometry (from `viewer`) see a pair from the same load, and the layout thread can
                // continue while the frame is being drawn.
                let frame = {
                    let mut reload_state = state.reload.lock().expect("Lock poisoned!");
                    if reload_state.reload_lts {
                        if let Some(lts) = reload_state.lts.clone() {
                            renderer.reload(lts);
                        }
                        reload_state.reload_lts = false;
                    }

                    // Nothing is drawn on an empty canvas, for example when the window is minimized.
                    let empty = camera.width == 0 || camera.height == 0;
                    reload_state
                        .viewer
                        .as_ref()
                        .filter(|_| !empty)
                        .and_then(|viewer| renderer.geometry(viewer, &render_settings))
                };

                let start = Instant::now();
                let canvas = match &frame {
                    Some(frame) => SharedPixelBuffer::clone_from_slice(
                        renderer.render(frame, &camera)?,
                        camera.width,
                        camera.height,
                    ),
                    None => SharedPixelBuffer::<Rgba8Pixel>::new(camera.width, camera.height),
                };
                *state.canvas.lock().expect("Lock poisoned!") = canvas;
                debug!(
                    "Rendering step ({} by {}) took {} ms",
                    camera.width,
                    camera.height,
                    start.elapsed().as_millis()
                );

                // Request the canvas to be updated. This fails when the event loop has already
                // terminated during shutdown, in which case there is nothing left to update.
                let app_weak = app_weak.clone();
                let _ = invoke_from_event_loop(move || {
                    if let Some(app) = app_weak.upgrade() {
                        // Update the canvas
                        app.global::<Settings>()
                            .set_refresh(!app.global::<Settings>().get_refresh());
                    };
                });

                Ok(false)
            },
            |e: &MercError| {
                let message = e.to_string();
                let _ = invoke_from_event_loop(move || {
                    let _ = show_error_dialog("Rendering error", &message);
                });
            },
        )?)
    };

    // Run the graph layout algorithm in a separate thread to avoid blocking the UI.
    let layout_handle = {
        let state = state.clone();
        let settings = settings.clone();
        let render_handle = render_handle.clone();

        Arc::new(PauseableThread::new(
            "ltsgraph layout worker",
            || Ok(()),
            move |_| {
                let mut is_stable = true;

                // Held across both the layout step and the viewer copy below so the layout thread
                // never copies a `GraphLayout` into a `Viewer` from a different (already-reloaded,
                // differently-sized) load, or vice versa.
                let mut reload_state = state.reload.lock().expect("Lock poisoned!");
                let ReloadState {
                    graph_layout, viewer, ..
                } = &mut *reload_state;

                if let Some(layout) = graph_layout.as_mut() {
                    // Read the settings and free the lock since otherwise the callback above blocks.
                    let settings = settings.lock().expect("Lock poisoned!").clone();

                    let start = Instant::now();
                    is_stable = layout.update(settings.handle_length, settings.repulsion_strength, settings.delta);
                    if is_stable {
                        info!("Layout is stable!");
                    }

                    let duration = Instant::now() - start;
                    debug!("Layout step took {} ms", duration.as_millis());

                    // Copy layout into the view.
                    if let Some(viewer) = viewer.as_mut() {
                        viewer.update(layout);
                    }

                    // Request a redraw (if not already in progress).
                    render_handle.resume();
                }

                // If stable pause the thread.
                Ok(!is_stable)
            },
            |e: &MercError| {
                let message = e.to_string();
                let _ = invoke_from_event_loop(move || {
                    let _ = show_error_dialog("Layout error", &message);
                });
            },
        )?)
    };

    // Load an LTS from the given path and updates the state.
    let load_lts = {
        let state = state.clone();
        let layout_handle = layout_handle.clone();
        let render_handle = render_handle.clone();
        let timings = cli.timings;

        move |path: &Path, format: Option<LtsFormat>| -> Result<(), MercError> {
            debug!("Loading LTS {} ...", path.to_string_lossy());

            let format = guess_lts_format_from_extension(path, format).ok_or("Unknown LTS file format.")?;
            let mut timing = Timing::new();
            match read_explicit_lts(path, format, &mut timing) {
                Ok(lts) => {
                    // Ensure that the labels are strings, such that they can displayed.
                    let lts: Arc<LabelledTransitionSystem<String>> =
                        apply_lts!(lts, (), |lts, _data_spec, _| -> Result<_, MercError> {
                            Ok(Arc::new(
                                lts.with_state_labels(()).relabel(|label| Ok(label.to_string()))?,
                            ))
                        })?;

                    info!(
                        "Loaded lts with {} states and {} transitions",
                        LargeFormatter(lts.num_of_states()),
                        LargeFormatter(lts.num_of_transitions())
                    );

                    // Create the layout and viewer separately to make the initial state sensible.
                    let layout = GraphLayout::new(lts.clone());
                    let mut viewer = Viewer::new(lts.clone());

                    // Update view to the initial layout.
                    viewer.update(&layout);

                    // Replace the viewer, layout and cached LTS as a single atomic update: taking
                    // the lock once, rather than once per field, is what prevents a background
                    // thread from ever observing a partially-updated combination of the three (see
                    // `ReloadState`'s documentation).
                    {
                        let mut reload_state = state.reload.lock().expect("Lock poisoned!");
                        reload_state.viewer = Some(viewer);
                        reload_state.graph_layout = Some(layout);
                        reload_state.lts = Some(lts);
                        reload_state.reload_lts = true;
                    }

                    // Enable the layout and rendering threads.
                    layout_handle.resume();
                    render_handle.resume();

                    if timings {
                        timing.print();
                    }
                    Ok(())
                }
                Err(x) => show_error_dialog("Failed to load LTS!", &format!("{x}")),
            }
        }
    };

    // When the simulation is toggled enable the layout thread.
    {
        let layout_handle = layout_handle.clone();
        let state = state.clone();
        app.on_run_simulation(move |enabled| {
            state.simulation_enabled.store(enabled, Ordering::Relaxed);
            if enabled {
                layout_handle.resume();
            } else {
                layout_handle.pause();
            }
        })
    }

    // When a layout parameter changes, restart the layout simulation so the
    // change takes effect, but only while the simulation is enabled.
    {
        let layout_handle = layout_handle.clone();
        let state = state.clone();
        app.on_request_relayout(move || {
            if state.simulation_enabled.load(Ordering::Relaxed) {
                layout_handle.resume();
            }
        })
    }

    // Simply return the current canvas, can be updated in the meantime.
    {
        let state = state.clone();
        let settings = settings.clone();
        let render_handle = render_handle.clone();

        app.on_update_canvas(move |width, height, _| {
            let mut settings = settings.lock().expect("Lock poisoned!");
            settings.width = width as u32;
            settings.height = height as u32;

            let canvas = state.canvas.lock().expect("Lock poisoned!").clone();
            if canvas.width() != settings.width || canvas.height() != settings.height {
                // Request another redraw when the size has changed.
                debug!(
                    "Canvas size changed from {}x{} to {width}x{height}",
                    canvas.width(),
                    canvas.height()
                );
                render_handle.resume();
            }

            debug!("Updating canvas");
            Image::from_rgba8_premultiplied(canvas)
        });
    }

    // If a redraw was requested resume the render thread.
    {
        let render_handle = render_handle.clone();
        app.on_request_redraw(move || {
            render_handle.resume();
        })
    }

    // Open the file dialog and load another LTS if necessary.
    {
        let load_lts = load_lts.clone();
        app.on_open_filedialog(move || {
            let load_lts = load_lts.clone();

            invoke_from_event_loop(move || {
                slint::spawn_local(async move {
                    if let Some(handle) = rfd::AsyncFileDialog::new()
                        .add_filter("", &["aut", "lts", "bcg"])
                        .pick_file()
                        .await
                        && load_lts(handle.path(), cli.lts_format).is_err()
                    {
                        warn!("Failed to load LTS from file dialog.");
                    }
                })
                .expect("The event loop is running");
            })
            .expect("The event loop is running");
        });
    }

    // Focus on the graph
    {
        let settings = settings.clone();
        let state = state.clone();
        let render_handle = render_handle.clone();
        let app_weak = app.as_weak();
        let settings = settings.clone();

        app.on_focus_view(move || {
            if let Some(app) = app_weak.upgrade()
                && let Some(viewer) = state.reload.lock().expect("Lock poisoned!").viewer.as_ref()
            {
                debug!("Centering view on graph.");

                // Translate the view such that the center of the graph is in the middle of the screen.
                let center = viewer.center();

                app.global::<Settings>().set_view_x(-center.x);
                app.global::<Settings>().set_view_y(-center.y);

                let mut settings = settings.lock().expect("Lock poisoned!");
                settings.view_x = -center.x;
                settings.view_y = -center.y;

                render_handle.resume();
            }
        });
    }

    // Switch the render backend from the View menu.
    {
        // The render thread reports the backend that is actually active once it has switched.
        app.set_backends(backend_entries(BackendKind::TinySkia));

        let state = state.clone();
        let render_handle = render_handle.clone();
        app.on_select_backend(move |index| {
            if let Some(kind) = usize::try_from(index)
                .ok()
                .and_then(|index| BackendKind::ALL.get(index))
            {
                *state.requested_backend.lock().expect("Lock poisoned!") = Some(*kind);
                render_handle.resume();
            }
        });
    }

    // Show the about dialog
    {
        app.on_show_about_dialog(|| {
            let dialog = AboutDialog::new().expect("Creating the AboutDialog failed");
            dialog.show().expect("Showing the AboutDialog failed");
        })
    }

    app.on_quit(move || {
        // Stop the layout and quit.
        let _ = quit_event_loop();
    });

    // Loads the LTS given on the command line.
    if let Some(path) = &cli.labelled_transition_system {
        load_lts(Path::new(path), cli.lts_format)?;
    }

    app.run()?;

    // Stop the layout and quit.
    layout_handle.stop();
    render_handle.stop();

    Ok(())
}
