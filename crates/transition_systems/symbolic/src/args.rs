//! Default sizes of the decision diagram managers, and the command-line arguments shared by the
//! tools that build a decision diagram, so that they can be adapted in a single place.

/// The number of inner nodes that a BDD manager is initialised with.
pub const BDD_NODE_CAPACITY: usize = 1 << 22;

/// The capacity of the apply cache that a BDD manager is initialised with.
pub const BDD_CACHE_CAPACITY: usize = 1 << 22;

/// The number of inner nodes that an LDD manager is initialised with.
pub const LDD_NODE_CAPACITY: usize = 1 << 22;

/// The capacity of the apply cache that an LDD manager is initialised with.
pub const LDD_CACHE_CAPACITY: usize = 1 << 22;

#[cfg(feature = "clap")]
pub use cli::BackendKind;
#[cfg(feature = "clap")]
pub use cli::ExplorationArgs;
#[cfg(feature = "clap")]
pub use cli::MaxIterationsArgs;
#[cfg(feature = "clap")]
pub use cli::ReorderArgs;
#[cfg(feature = "clap")]
pub use cli::SymbolicArgs;
#[cfg(feature = "clap")]
pub use cli::WithBackend;
#[cfg(feature = "clap")]
pub use cli::WithBddBackend;

#[cfg(feature = "clap")]
mod cli {
    use std::ops::ControlFlow;
    use std::time::Duration;

    use merc_utilities::MercError;

    use crate::BddBackend;
    use crate::ExplorationStrategy;
    use crate::KaHyParArgs;
    use crate::LddBackend;
    use crate::Order;
    use crate::VariableOrder;
    use crate::parse_order;

    /// The decision diagram library that explores the state space symbolically.
    #[derive(clap::ValueEnum, Clone, Copy, Debug, Default, PartialEq, Eq)]
    pub enum BackendKind {
        /// OxiDD.
        #[default]
        Oxidd,
        /// Sylvan, which needs a build with the `sylvan` feature.
        Sylvan,
    }

    /// Code that runs on the backends of `--backend`, see [`SymbolicArgs::with_backend`]. A trait, since a closure
    /// cannot be generic over the backend types.
    pub trait WithBackend {
        /// The result of [`WithBackend::run`].
        type Output;

        /// Runs with the LDD backend `storage`; `new_bdd_backend` returns a BDD backend without variables, created on
        /// demand since a BDD manager of OxiDD allocates its tables up front.
        fn run<L: LddBackend, B: BddBackend>(
            self,
            storage: &L,
            new_bdd_backend: &dyn Fn() -> B,
        ) -> Result<Self::Output, MercError>;
    }

    /// Code that runs on the BDD backend of `--backend` only, see [`SymbolicArgs::with_bdd_backend`], so that no LDD
    /// manager is created for it.
    pub trait WithBddBackend {
        /// The result of [`WithBddBackend::run`].
        type Output;

        /// Runs with `new_bdd_backend`, which returns a BDD backend without variables, created on demand since a BDD manager
        /// of OxiDD allocates its tables up front.
        fn run<B: BddBackend>(self, new_bdd_backend: &dyn Fn() -> B) -> Result<Self::Output, MercError>;
    }

    /// The error for `--backend sylvan` in a build without Sylvan.
    #[cfg(not(feature = "sylvan"))]
    const NO_SYLVAN: &str =
        "This build does not include Sylvan, rebuild with `--features sylvan` to use --backend sylvan";

    /// The default memory limit of a decision diagram manager, in gigabytes.
    const DEFAULT_MEMORY_GIB: f64 = 3.0;

    /// Command-line arguments for initialising the decision diagram backend.
    #[derive(clap::Args, Debug)]
    pub struct SymbolicArgs {
        /// Number of worker threads, for the decision diagram manager and for explicit exploration.
        #[arg(long = "threads", global = true, default_value_t = 1)]
        threads: u32,

        /// The decision diagram library to use for symbolic exploration.
        #[arg(long = "backend", global = true, value_enum, default_value_t = BackendKind::Oxidd)]
        backend: BackendKind,

        /// Approximate memory limit of the decision diagram manager in gigabytes, split between the
        /// node table and the apply cache. This is only an estimate based on the entry sizes, not a
        /// hard limit.
        #[arg(long = "memory", short = 'm', global = true, default_value_t = DEFAULT_MEMORY_GIB)]
        memory_gib: f64,

        /// Number of inner nodes in millions, overriding the amount derived from `--memory`.
        #[arg(long = "node-capacity", global = true, value_parser = clap::value_parser!(u64).range(1..))]
        capacity: Option<u64>,

        /// Number of apply cache entries in millions, overriding the amount derived from `--memory`.
        #[arg(long = "cache-capacity", global = true, value_parser = clap::value_parser!(u64).range(1..))]
        cache_capacity: Option<u64>,
    }

    impl SymbolicArgs {
        /// The number of worker threads given by `--threads`.
        pub fn threads(&self) -> usize {
            self.threads.max(1) as usize
        }

        /// Runs `code` with the LDD backend of `--backend`, initialised from these arguments.
        ///
        /// With Sylvan the backend is a handle to the one Sylvan instance of the process, which is stopped when the last
        /// handle and set are dropped; a call while it runs reuses it and ignores the arguments.
        pub fn with_backend<C: WithBackend>(&self, code: C) -> Result<C::Output, MercError> {
            match self.backend {
                BackendKind::Oxidd => code.run(&self.init_ldd_manager(), &|| self.init_bdd_manager()),
                #[cfg(feature = "sylvan")]
                BackendKind::Sylvan => {
                    let config = self.sylvan_config();
                    code.run(&crate::SylvanBackend::new(&config), &|| {
                        crate::SylvanBackend::new(&config)
                    })
                }
                #[cfg(not(feature = "sylvan"))]
                BackendKind::Sylvan => Err(NO_SYLVAN.into()),
            }
        }

        /// Runs `code` with the BDD backend of `--backend`, initialised from these arguments, see
        /// [`SymbolicArgs::with_backend`].
        pub fn with_bdd_backend<C: WithBddBackend>(&self, code: C) -> Result<C::Output, MercError> {
            match self.backend {
                BackendKind::Oxidd => code.run(&|| self.init_bdd_manager()),
                #[cfg(feature = "sylvan")]
                BackendKind::Sylvan => {
                    let config = self.sylvan_config();
                    code.run(&|| crate::SylvanBackend::new(&config))
                }
                #[cfg(not(feature = "sylvan"))]
                BackendKind::Sylvan => Err(NO_SYLVAN.into()),
            }
        }

        /// The configuration of Sylvan given by these arguments.
        #[cfg(feature = "sylvan")]
        fn sylvan_config(&self) -> merc_sylvan::SylvanConfig {
            merc_sylvan::SylvanConfig {
                workers: self.threads.max(1),
                memory_cap: (self.memory_gib.max(0.0) * GIB) as usize,
                ..Default::default()
            }
        }

        /// Initializes a BDD backend based on these arguments.
        pub fn init_bdd_manager(&self) -> oxidd::bdd::BDDManagerRef {
            let (nodes, cache) = self.capacities(BDD_TABLE_BYTES);
            oxidd::bdd::new_manager(nodes, cache, self.threads)
        }

        /// Initializes an LDD backend based on these arguments.
        pub fn init_ldd_manager(&self) -> oxidd::ldd::LDDManagerRef {
            let (nodes, cache) = self.capacities(LDD_TABLE_BYTES);
            oxidd::ldd::new_manager(nodes, cache, self.threads)
        }

        /// Returns the node and apply cache capacities that fit in the memory limit, unless they
        /// are given explicitly.
        fn capacities(&self, bytes: TableBytes) -> (usize, usize) {
            let (nodes, cache) = bytes.capacities((self.memory_gib.max(0.0) * GIB) as usize);
            let nodes = self.capacity.map_or(nodes, |m| (m * 1_000_000) as usize);
            let cache = self.cache_capacity.map_or(cache, |m| (m * 1_000_000) as usize);
            log::info!(
                "oxidd tables: {nodes} inner nodes ({:.2} GiB at most), {cache} apply cache entries ({:.2} GiB)",
                (nodes * bytes.node) as f64 / GIB,
                (cache * bytes.cache_entry) as f64 / GIB,
            );
            (nodes, cache)
        }
    }

    /// The number of bytes in a gigabyte (GiB).
    const GIB: f64 = (1u64 << 30) as f64;

    /// Approximate bytes per entry of the oxidd tables, measured with `size_of` on the current oxidd
    /// version.
    #[derive(Clone, Copy, Debug)]
    struct TableBytes {
        /// Bytes per inner node, including its share of the unique table.
        node: usize,
        /// Bytes per apply cache entry.
        cache_entry: usize,
    }

    /// Node: 16 byte node + 8 byte slot. Cache entry: 4 + 4 * 4.
    #[cfg(not(feature = "oxidd-pointer"))]
    const BDD_TABLE_BYTES: TableBytes = TableBytes {
        node: 25,
        cache_entry: 20,
    };

    /// Node: 16 byte node + 8 byte slot. Cache entry: 4 + 6 * 4.
    #[cfg(not(feature = "oxidd-pointer"))]
    const LDD_TABLE_BYTES: TableBytes = TableBytes {
        node: 25,
        cache_entry: 28,
    };

    /// Node: 32 byte node + 16 byte slot. Cache entry: 8 + 4 * 8.
    #[cfg(feature = "oxidd-pointer")]
    const BDD_TABLE_BYTES: TableBytes = TableBytes {
        node: 49,
        cache_entry: 40,
    };

    /// Node: 32 byte node + 16 byte slot. Cache entry: 8 + 6 * 8.
    #[cfg(feature = "oxidd-pointer")]
    const LDD_TABLE_BYTES: TableBytes = TableBytes {
        node: 49,
        cache_entry: 56,
    };

    impl TableBytes {
        /// Returns the number of nodes and apply cache entries that fit in `memory` bytes. The cache
        /// gets the largest power of two `c` such that `c` nodes and `c` cache entries fit (oxidd
        /// rounds the cache capacity up to a power of two anyway), and the nodes get the rest.
        fn capacities(&self, memory: usize) -> (usize, usize) {
            let pairs = (memory / (self.node + self.cache_entry)).max(1);
            let cache = 1usize << pairs.ilog2();
            let nodes = memory.saturating_sub(cache * self.cache_entry) / self.node;
            (nodes, cache)
        }
    }

    /// Command-line arguments selecting how the parameters of the structure being encoded (the
    /// process parameters of an LPS, or the equation parameters of a PBES) are ordered before it is
    /// turned into a decision diagram.
    #[derive(clap::Args, Debug)]
    pub struct ReorderArgs {
        /// Reorder the parameters before exploring: 'mince' runs the MINCE algorithm, which requires
        /// the KaHyPar tool, or an explicit order can be given as a whitespace separated string of
        /// numbers. The reachable states are unaffected, only the size of the decision diagrams.
        /// Without this option the parameters keep their order, except that for a PBES the equation
        /// index (position 0) is stored last.
        #[arg(long, default_value_t = Order::None, value_parser = parse_order)]
        reorder: Order,

        #[command(flatten)]
        kahypar: KaHyParArgs,
    }

    impl ReorderArgs {
        /// Returns the variable order to explore with, resolving the KaHyPar tool when `--reorder`
        /// is set.
        pub fn variable_order(&self) -> Result<VariableOrder, MercError> {
            self.reorder.resolve(|| self.kahypar.resolve())
        }
    }

    /// Command-line argument selecting the strategy used to apply the transition groups during
    /// LDD-based reachability, see [`crate::reachability_with_options`].
    #[derive(clap::Args, Debug)]
    pub struct ExplorationArgs {
        /// Strategy used to apply the transition groups during reachability.
        #[arg(long, short('s'), value_enum, default_value_t = ExplorationStrategy::default())]
        pub strategy: ExplorationStrategy,

        /// Saturate in rounds that learn transitions on the fly for at most this many seconds. When a
        /// round's time is up, the states reached so far are saturated with the transitions learned so
        /// far, without learning, before the next round learns again. Requires '--strategy saturation';
        /// the reachable states are unaffected.
        #[arg(long, value_name = "SECONDS")]
        pub saturation_rounds: Option<u64>,
    }

    impl ExplorationArgs {
        /// Returns the learning time of a saturation round, see
        /// [`crate::ReachabilityOptions::saturation_rounds`].
        pub fn saturation_rounds(&self) -> Option<Duration> {
            self.saturation_rounds.map(Duration::from_secs)
        }
    }

    /// Command-line argument that stops reachability early after a fixed number of iterations.
    #[derive(clap::Args, Debug)]
    pub struct MaxIterationsArgs {
        /// Stop the exploration after this many iterations (rounds for saturation), and report what
        /// has been found until then. The reported states and deadlocks may then be incomplete.
        #[arg(long, value_parser = clap::value_parser!(u32).range(1..))]
        pub max_iterations: Option<u32>,
    }

    impl MaxIterationsArgs {
        /// Returns an `on_iteration` callback for [`crate::reachability_with_callback`] that stops
        /// the exploration once `--max-iterations` iterations have completed. Whether it stopped
        /// before the fixpoint is reported by [`crate::ReachabilityResult::complete`].
        pub fn on_iteration<S: ?Sized>(&self) -> impl FnMut(usize, &S) -> ControlFlow<()> + use<S> {
            let max_iterations = self.max_iterations;
            move |iteration, _states| match max_iterations {
                Some(max) if iteration >= max as usize => ControlFlow::Break(()),
                _ => ControlFlow::Continue(()),
            }
        }

        /// Logs a warning when the exploration did not reach the fixpoint, i.e. `--max-iterations`
        /// cut it short, so the reported states and deadlocks may be incomplete.
        pub fn warn_if_incomplete(&self, complete: bool) {
            if !complete {
                log::warn!(
                    "Stopped after {} iteration(s) because of --max-iterations, the reported states and \
                     deadlocks may be incomplete",
                    self.max_iterations.unwrap_or_default()
                );
            }
        }
    }
}
