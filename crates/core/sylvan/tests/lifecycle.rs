//! Tests for starting and stopping Sylvan. They observe the process-global state, so they live in their own test
//! binary, away from the unit tests that hold handles, and take turns through `SERIAL`.

use std::sync::Mutex;
use std::sync::MutexGuard;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::Ordering;
use std::sync::mpsc;
use std::time::Duration;

use merc_sylvan::Ldd;
use merc_sylvan::SaturationEvent;
use merc_sylvan::Sylvan;
use merc_sylvan::SylvanConfig;

static SERIAL: Mutex<()> = Mutex::new(());

/// Takes the turn of a test, and stops Sylvan if an earlier test left it running without a handle.
fn serial() -> MutexGuard<'static, ()> {
    let guard = SERIAL.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    drop(Sylvan::initialise(&first()));
    guard
}

fn first() -> SylvanConfig {
    SylvanConfig {
        workers: 2,
        memory_cap: 64 << 20,
        ..Default::default()
    }
}

fn second() -> SylvanConfig {
    SylvanConfig {
        workers: 1,
        memory_cap: 32 << 20,
        ..Default::default()
    }
}

/// Dropping the last handle stops Sylvan, and the next handle starts it with its own configuration.
#[test]
#[cfg_attr(miri, ignore)]
fn test_restart_with_another_config() {
    let _serial = serial();

    let sylvan = Sylvan::initialise(&first());
    assert_eq!(sylvan.workers(), 2);
    assert_eq!(sylvan.singleton(&[1, 2]).union(&sylvan.singleton(&[3, 4])).len(), 2.0);
    drop(sylvan);

    let sylvan = Sylvan::initialise(&second());
    assert_eq!(sylvan.config().workers, 1);
    assert_eq!(sylvan.config().memory_cap, 32 << 20);
    assert_eq!(sylvan.workers(), 1);
    assert_eq!(sylvan.singleton(&[1, 2]).union(&sylvan.singleton(&[3, 4])).len(), 2.0);
}

/// A set that outlives the last handle keeps Sylvan running, and valid, until a handle is dropped without sets.
#[test]
#[cfg_attr(miri, ignore)]
fn test_set_outlives_handle() {
    let _serial = serial();

    let sylvan = Sylvan::initialise(&first());
    let set = sylvan.singleton(&[1, 2]).union(&sylvan.singleton(&[3, 4]));
    drop(sylvan);

    // Sylvan still runs, so operations on the set work.
    assert_eq!(set.union(&set).len(), 2.0);
    assert!(set.node_count() > 0);

    let sylvan = Sylvan::initialise(&second());
    assert_eq!(sylvan.config().workers, 2, "the running instance is reused");
    drop(sylvan);

    // The set keeps Sylvan running, now without any handle.
    drop(set);
    let sylvan = Sylvan::initialise(&second());
    assert_eq!(
        sylvan.config().workers,
        2,
        "nothing stopped Sylvan since the set was dropped"
    );
    drop(sylvan);

    let sylvan = Sylvan::initialise(&second());
    assert_eq!(sylvan.config().workers, 1, "the last handle stopped Sylvan");
}

/// Constants own no reference, so they outlive Sylvan, and counting their nodes must not touch its freed table.
#[test]
#[cfg_attr(miri, ignore)]
fn test_constants_after_stop() {
    let _serial = serial();

    let (empty, vector, yes, no) = {
        let sylvan = Sylvan::initialise(&first());
        (
            sylvan.empty_set(),
            sylvan.empty_vector(),
            sylvan.bdd_true(),
            sylvan.bdd_false(),
        )
    };

    assert_eq!(empty.node_count(), 0);
    assert_eq!(vector.node_count(), 0);
    assert_eq!(yes.node_count(), 1);
    assert_eq!(no.node_count(), 1);
    assert!(empty.is_empty());
    assert!(yes.not().is_false());
}

/// Dropping the last handle while an operation runs a callback that calls `Sylvan::initialise` must not deadlock:
/// the drop holds the lock of the instance, and the operation the lock of Lace.
#[test]
#[cfg_attr(miri, ignore)]
fn test_drop_last_handle_during_callback() {
    let _serial = serial();

    let sylvan = Sylvan::initialise(&first());
    let set = sylvan.singleton(&[1]);
    let meta = sylvan.relation_meta(&[0], &[0]).0;
    let no_transitions = sylvan.empty_set();

    let (inside_sender, inside) = mpsc::channel();
    let (dropped_sender, dropped) = mpsc::channel::<()>();
    let dropped = Mutex::new(dropped);
    let handshake = AtomicBool::new(true);

    let relation = |_: usize, _: &Ldd| -> Result<Ldd, ()> {
        if handshake.swap(false, Ordering::Relaxed) {
            inside_sender.send(()).unwrap();
            dropped
                .lock()
                .unwrap()
                .recv_timeout(Duration::from_secs(10))
                .expect("dropping the last handle blocks on the running operation");
            drop(Sylvan::initialise(&first()));
        }
        Ok(no_transitions.clone())
    };

    std::thread::scope(|scope| {
        let saturation = scope.spawn(|| {
            set.saturate(
                &[SaturationEvent { meta: &meta, top: 0 }],
                &relation,
                None::<&(dyn Fn(&Ldd) + Sync)>,
                false,
            )
        });

        inside.recv().unwrap();
        drop(sylvan);
        dropped_sender.send(()).unwrap();

        let result = saturation.join().expect("the callback did not time out");
        assert_eq!(result.unwrap().len(), 1.0);
    });
}

/// The BDD variables are numbered process wide, and numbered from zero again once Sylvan stopped.
#[test]
#[cfg_attr(miri, ignore)]
fn test_bdd_vars_are_shared_and_reset() {
    let _serial = serial();

    let first_handle = Sylvan::initialise(&first());
    let second_handle = Sylvan::initialise(&first());
    assert_eq!(first_handle.add_bdd_vars(2), Some(0..2));
    assert_eq!(second_handle.add_bdd_vars(3), Some(2..5));
    assert_eq!(first_handle.bdd_var_count(), 5);
    assert_eq!(first_handle.add_bdd_vars(merc_sylvan::MAX_BDD_VARS), None);
    assert_eq!(first_handle.bdd_var_count(), 5, "a failed reservation reserves nothing");
    drop((first_handle, second_handle));

    let sylvan = Sylvan::initialise(&first());
    assert_eq!(sylvan.bdd_var_count(), 0);
}
