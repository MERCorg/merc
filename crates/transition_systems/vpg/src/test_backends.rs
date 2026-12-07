//! The backends that the tests of this crate run on, see [`backend_tests`] and [`bdd_backend_tests`].

use merc_symbolic::BDD_CACHE_CAPACITY;
use merc_symbolic::BDD_NODE_CAPACITY;
use merc_symbolic::LDD_CACHE_CAPACITY;
use merc_symbolic::LDD_NODE_CAPACITY;
use merc_symbolic::OxiddBackend;
use merc_symbolic::OxiddBddBackend;

/// An OxiDD LDD manager with the default test capacity and one worker.
pub fn oxidd_backend() -> OxiddBackend {
    oxidd::ldd::new_manager(LDD_NODE_CAPACITY, LDD_CACHE_CAPACITY, 1)
}

/// An OxiDD BDD manager without variables, with the default test capacity and one worker.
pub fn oxidd_bdd_backend() -> OxiddBddBackend {
    oxidd::bdd::new_manager(BDD_NODE_CAPACITY, BDD_CACHE_CAPACITY, 1)
}

/// A handle to Sylvan. All handles in a process share one instance, so the tests share its table.
#[cfg(feature = "sylvan")]
pub fn sylvan_backend() -> merc_symbolic::SylvanBackend {
    merc_symbolic::SylvanBackend::new(&merc_sylvan::SylvanConfig {
        workers: 2,
        memory_cap: 256 << 20,
        ..Default::default()
    })
}

/// Defines a module `<name>` with a test `oxidd`, and with the `sylvan` feature a test `sylvan`, that call the
/// generic function `check(&backend)` for that backend: `backend_tests!(test_solver => check_solver);`.
macro_rules! backend_tests {
    ($($name:ident => $check:ident),* $(,)?) => {
        $(
            mod $name {
                #[test]
                #[cfg_attr(miri, ignore)] // Neither OxiDD nor Sylvan works with miri.
                fn oxidd() {
                    super::$check(&$crate::test_backends::oxidd_backend());
                }

                #[cfg(feature = "sylvan")]
                #[test]
                #[cfg_attr(miri, ignore)]
                fn sylvan() {
                    super::$check(&$crate::test_backends::sylvan_backend());
                }
            }
        )*
    };
}

pub(crate) use backend_tests;

/// Like [`backend_tests`] for the BDD backends: `bdd_backend_tests!(test_submap => check_submap);` calls
/// `check(new_backend)`, where `new_backend()` returns a backend without variables. Every Sylvan backend starts
/// without variables, while it shares the node table with the others.
macro_rules! bdd_backend_tests {
    ($($name:ident => $check:ident),* $(,)?) => {
        $(
            mod $name {
                #[test]
                #[cfg_attr(miri, ignore)] // Neither OxiDD nor Sylvan works with miri.
                fn oxidd() {
                    super::$check($crate::test_backends::oxidd_bdd_backend);
                }

                #[cfg(feature = "sylvan")]
                #[test]
                #[cfg_attr(miri, ignore)]
                fn sylvan() {
                    super::$check($crate::test_backends::sylvan_backend);
                }
            }
        )*
    };
}

pub(crate) use bdd_backend_tests;
