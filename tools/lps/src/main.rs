use std::fs::File;
use std::io::BufReader;
use std::io::BufWriter;
use std::path::Path;
use std::path::PathBuf;
use std::process::ExitCode;

use clap::Parser;
use clap::Subcommand;
use log::info;

use merc_explore::CachingStrategy;
use merc_explore::ExplorationStrategy;
use merc_linearisation::DEFAULT_CLUSTER_ABOVE;
use merc_linearisation::LineariseOptions;
use merc_linearisation::Lineariser;
use merc_linearisation::lower_process_specification;
use merc_lts::AutFormat;
use merc_lts::AutStream;
use merc_lts::LtsFormat;
use merc_lts::LtsStream;
use merc_lts::MutexLtsBuilder;
use merc_lts::guess_lts_output_format;
use merc_process::ProcessSpecification;
use merc_symbolic::BddBackend;
use merc_symbolic::ExplorationArgs;
use merc_symbolic::LddBackend;
use merc_symbolic::MaxIterationsArgs;
use merc_symbolic::ReachabilityOptions;
use merc_symbolic::ReorderArgs;
use merc_symbolic::SummandGrouping;
use merc_symbolic::SymbolicArgs;
use merc_symbolic::SymbolicLTS;
use merc_symbolic::SymbolicLpsOptions;
use merc_symbolic::WithBackend;
use merc_symbolic::write_symbolic_lts;
use merc_syntax::SourceMap;
use merc_syntax::UntypedProcessSpecification;
use merc_tools::VerbosityFlag;
use merc_tools::Version;
use merc_tools::VersionFlag;
use merc_tools::report_error;
use merc_typecheck::NumberEncoding;
use merc_unsafety::print_allocator_metrics;
use merc_utilities::MercError;
use merc_utilities::Timing;

use merc_lps::DataRewriter;
use merc_lps::EXPLICIT_LPS_PREPROCESSING;
use merc_lps::InnerDataRewriter;
use merc_lps::LinearProcessSpecification;
use merc_lps::LpsMultiActionLabel;
use merc_lps::LpsTransformation;
use merc_lps::RewriterKind;
use merc_lps::SYMBOLIC_LPS_PREPROCESSING;
use merc_lps::TransformedLps;
use merc_lps::explore_lps_explicit;
use merc_lps::explore_lps_explicit_parallel;
use merc_lps::explore_lps_symbolic;
use merc_lps::explore_lps_symbolic_to_sym;
use merc_lps::read_lps;
use merc_lps::write_lps;

/// A command line tool for linear process specifications (LPSs)
#[derive(clap::Parser, Debug)]
#[command(arg_required_else_help = true)]
struct Cli {
    #[command(flatten)]
    version: VersionFlag,

    #[command(flatten)]
    verbosity: VerbosityFlag,

    #[arg(long, global = true)]
    timings: bool,

    /// Skip the transformations that only make the exploration faster. The global variables of the
    /// LPS are still instantiated, so its behaviour must not depend on their values.
    #[arg(long, global = true, default_value_t = false)]
    no_preprocess: bool,

    /// The rewrite engine used to evaluate data expressions.
    #[arg(long, global = true, value_enum, default_value_t = RewriterKind::default())]
    rewriter: RewriterKind,

    #[command(flatten)]
    symbolic: SymbolicArgs,

    #[command(subcommand)]
    commands: Option<Commands>,
}

#[derive(Debug, Subcommand)]
enum Commands {
    /// Explores the state space of an LPS explicitly
    Explore(ExploreExplicitArgs),
    /// Explores the state space of an LPS symbolically
    ExploreSymbolic(ExploreSymbolicArgs),
    /// Prints an LPS as mCRL2 text
    Print(InputArgs),
    /// Linearises an mCRL2 process specification, and writes the LPS
    Linearise(LineariseArgs),
    /// Applies transformations to an LPS, in the given order, and writes the result
    Transform(TransformArgs),
}

/// The input LPS shared by every subcommand.
#[derive(clap::Args, Debug)]
struct InputArgs {
    /// The input LPS file, or an mCRL2 process specification (`.mcrl2`), which is linearised
    /// first with the default options.
    filename: String,
}

/// Reads the mCRL2 process specification at `path`, with every specification that it `%import`s,
/// type checks it, and linearises it with `options`, deciding the conditions with a rewriter of
/// kind `rewriter`. Numbers use the machine-word encoding of the mCRL2 toolset, so that the
/// toolset can read the resulting LPS.
fn linearise_mcrl2_file(
    path: &Path,
    options: &LineariseOptions,
    rewriter: RewriterKind,
) -> Result<LinearProcessSpecification, MercError> {
    let text = std::fs::read_to_string(path)?;
    let mut sources = SourceMap::new();
    let (untyped, _) = UntypedProcessSpecification::parse_with_imports(path, &text, &mut sources)?;
    let spec = ProcessSpecification::from_untyped_with(untyped, NumberEncoding::MachineWord, &mut sources)
        .map_err(|error| MercError::from(error.to_string()))?;
    let lowered = lower_process_specification(&spec);
    let rewriter = DataRewriter::new(rewriter, &lowered.data_specification)?;
    Ok(Lineariser::new(rewriter, options.clone()).linearise(&lowered)?)
}

/// Reads the binary LPS at `path`, or linearises it with the default options when it is an mCRL2
/// process specification (`.mcrl2`), deciding the conditions with a rewriter of kind `rewriter`.
fn load_lps(path: &Path, rewriter: RewriterKind) -> Result<LinearProcessSpecification, MercError> {
    if path.extension().is_some_and(|extension| extension == "mcrl2") {
        linearise_mcrl2_file(path, &LineariseOptions::default(), rewriter)
    } else {
        read_lps(BufReader::new(File::open(path)?))
    }
}

impl InputArgs {
    /// Reads the LPS, see [load_lps].
    fn read(&self, timing: &Timing, rewriter: RewriterKind) -> Result<LinearProcessSpecification, MercError> {
        timing.measure("load LPS", || load_lps(Path::new(&self.filename), rewriter))
    }
}

/// The arguments of the `linearise` subcommand. The flags that `mcrl22lps` also has keep its
/// names. The conditions are decided by the rewriter of the global `--rewriter`.
#[derive(clap::Args, Debug)]
struct LineariseArgs {
    /// The input mCRL2 process specification.
    input: PathBuf,

    /// The output LPS, in mCRL2's binary `.lps` format.
    output: PathBuf,

    /// Do not rewrite the conditions of the summands.
    #[arg(long, short('o'))]
    no_rewrite: bool,

    /// Do not eliminate the parameters that never change.
    #[arg(long)]
    no_constelm: bool,

    /// Do not eliminate the summation variables that a communication fixes.
    #[arg(long, short('m'))]
    no_sumelm: bool,

    /// Do not merge the summands with the same action labels of the operands of a parallel
    /// composition before composing them.
    #[arg(long, short('n'))]
    no_cluster: bool,

    /// Merge the summands of the operands of a parallel composition when they have more than this
    /// many pairs of summands; 0 merges them before every parallel composition, as `mcrl22lps`
    /// does.
    #[arg(long, default_value_t = DEFAULT_CLUSTER_ABOVE)]
    cluster_above: usize,

    /// Add a summand `true -> delta`, as `mcrl22lps` does.
    #[arg(long, short('D'))]
    delta: bool,

    /// Disable every optimisation: the textbook linearisation.
    #[arg(long)]
    naive: bool,
}

impl LineariseArgs {
    /// The options of the linearisation that these arguments select.
    fn options(&self) -> LineariseOptions {
        let options = if self.naive {
            LineariseOptions::naive()
        } else {
            LineariseOptions::default()
        };
        LineariseOptions {
            rewrite_conditions: options.rewrite_conditions && !self.no_rewrite,
            eliminate_constant_parameters: options.eliminate_constant_parameters && !self.no_constelm,
            eliminate_sums: options.eliminate_sums && !self.no_sumelm,
            cluster_above: if self.no_cluster || options.cluster_above.is_none() {
                None
            } else {
                Some(self.cluster_above)
            },
            keep_deadlock_summand: self.delta,
            ..options
        }
    }
}

/// The arguments of the `transform` subcommand. The transformations that rewrite use the rewriter
/// of the global `--rewriter`.
#[derive(clap::Args, Debug)]
struct TransformArgs {
    /// The input LPS, in mCRL2's binary `.lps` format, or an mCRL2 process specification
    /// (`.mcrl2`), which is linearised first with the default options.
    input: PathBuf,

    /// The output LPS, in mCRL2's binary `.lps` format.
    output: PathBuf,

    /// The transformations, separated by commas, which are applied in this order.
    #[arg(long, short('a'), value_enum, value_delimiter = ',', required = true)]
    apply: Vec<LpsTransformation>,
}

#[derive(clap::Args, Debug)]
struct ExploreSymbolicArgs {
    #[command(flatten)]
    input: InputArgs,

    #[command(flatten)]
    exploration: ExplorationArgs,

    /// How the summands are distributed over the transition groups: 'none' (one group per summand),
    /// 'used' (join summands using the same parameters), 'simple' (join summands with the same
    /// read/write pattern) or a partition of the summand indices, e.g. '0; 1 3 4; 2 5'.
    #[arg(long, default_value_t = SummandGrouping::default(), value_parser = parse_grouping)]
    groups: SummandGrouping,

    #[command(flatten)]
    reorder: ReorderArgs,

    /// Detect and report deadlock states (reachable states with no outgoing transition).
    #[arg(long)]
    deadlocks: bool,

    /// Cache the domain of every transition relation, so that successors are only learned for
    /// process parameter values that a group has not seen before.
    #[arg(long)]
    cached: bool,

    #[command(flatten)]
    max_iterations: MaxIterationsArgs,

    /// Write the reachable symbolic LTS to this .sym file, including the data specification,
    /// process parameters, parameter values and action labels. If not given, the LTS is not written.
    #[arg(long, short('o'))]
    output: Option<PathBuf>,
}

/// Parses the `--groups` argument, since [`MercError`] is not a [`std::error::Error`] that clap accepts.
fn parse_grouping(text: &str) -> Result<SummandGrouping, String> {
    text.parse::<SummandGrouping>().map_err(|error| error.to_string())
}

#[derive(clap::Args, Debug)]
struct ExploreExplicitArgs {
    #[command(flatten)]
    input: InputArgs,

    /// Explicitly specify the output LTS file format.
    #[arg(long, short('o'), value_enum)]
    out_format: Option<LtsFormat>,

    /// Specify the output LTS. If not given, the LTS is not written.
    #[arg(long)]
    output: Option<PathBuf>,

    #[arg(long, short('c'), value_enum, default_value_t = CachingStrategy::None)]
    caching: CachingStrategy,

    /// Order in which discovered states are explored.
    #[arg(long, short('s'), value_enum, default_value_t = ExplorationStrategy::Dfs)]
    strategy: ExplorationStrategy,

    /// Use a control flow graph analysis to prune summands whose control flow
    /// guard cannot hold in the current state. The explored transition system is
    /// unchanged.
    #[arg(long)]
    control_flow: bool,

    /// Number of worker threads, taken from the global `--threads`.
    #[arg(skip)]
    threads: usize,

    /// Pin each worker thread round-robin to the available CPU cores.
    #[arg(long, default_value_t = false)]
    pinned: bool,
}

fn main() -> ExitCode {
    let mut cli = Cli::parse();
    let threads = cli.symbolic.threads();
    if let Some(Commands::Explore(args)) = &mut cli.commands {
        args.threads = threads;
    }

    env_logger::Builder::new()
        .filter_level(cli.verbosity.log_level_filter())
        .parse_default_env()
        .init();

    if cli.version.into() {
        eprintln!("{}", Version);
        return ExitCode::SUCCESS;
    }

    let timing = Timing::new();
    let result = handle_command(&cli, &timing);

    if cli.timings {
        timing.print();
    }

    print_allocator_metrics();
    report_error(result)
}

impl Cli {
    /// The transformations that prepare the LPS: the `usual` ones, or without the ones that
    /// `--no-preprocess` skips.
    fn transformations(&self, usual: &'static [LpsTransformation]) -> &'static [LpsTransformation] {
        if self.no_preprocess {
            &[LpsTransformation::InstantiateGlobalVariables]
        } else {
            usual
        }
    }

    /// The rewriter of `--rewriter` for the data expressions of `lps`.
    fn rewriter(&self, lps: &LinearProcessSpecification) -> Result<InnerDataRewriter, MercError> {
        InnerDataRewriter::new(self.rewriter, &lps.data_specification)
    }
}

fn handle_command(cli: &Cli, timing: &Timing) -> Result<(), MercError> {
    if let Some(command) = &cli.commands {
        match command {
            Commands::ExploreSymbolic(args) => handle_explore_symbolic(cli, args, timing)?,
            Commands::Explore(args) => handle_explore_explicit(cli, args, timing)?,
            Commands::Print(args) => print!("{}", load_lps(Path::new(&args.filename), cli.rewriter)?),
            Commands::Linearise(args) => handle_linearise(cli, args, timing)?,
            Commands::Transform(args) => handle_transform(cli, args, timing)?,
        }
    }

    Ok(())
}

/// Linearises an mCRL2 process specification, and writes the LPS.
fn handle_linearise(cli: &Cli, args: &LineariseArgs, timing: &Timing) -> Result<(), MercError> {
    let lps = timing.measure("linearise", || {
        linearise_mcrl2_file(&args.input, &args.options(), cli.rewriter)
    })?;
    info!(
        "The LPS has {} parameters and {} action summands",
        lps.process_parameters.len(),
        lps.action_summands.len()
    );
    timing.measure("write LPS", || {
        write_lps(&lps, BufWriter::new(File::create(&args.output)?))
    })
}

/// Applies the transformations of `args` to an LPS, and writes the result.
fn handle_transform(cli: &Cli, args: &TransformArgs, timing: &Timing) -> Result<(), MercError> {
    let lps = timing.measure("load LPS", || load_lps(&args.input, cli.rewriter))?;
    let rewriter = cli.rewriter(&lps)?;
    let transformed = timing.measure("transform", || TransformedLps::new(&lps, &rewriter, &args.apply))?;
    let result = transformed.to_lps();
    info!(
        "The transformed LPS has {} parameters and {} action summands",
        result.process_parameters.len(),
        result.action_summands.len()
    );
    timing.measure("write LPS", || {
        write_lps(&result, BufWriter::new(File::create(&args.output)?))
    })
}

/// Handles symbolic exploration of an LPS, with the decision diagram library of `--backend`.
fn handle_explore_symbolic(cli: &Cli, args: &ExploreSymbolicArgs, timing: &Timing) -> Result<(), MercError> {
    let lps = args.input.read(timing, cli.rewriter)?;
    let rewriter = cli.rewriter(&lps)?;

    let options = ReachabilityOptions {
        strategy: args.exploration.strategy,
        detect_deadlocks: args.deadlocks,
        cached: args.cached,
        saturation_rounds: args.exploration.saturation_rounds(),
    };

    let encoding = SymbolicLpsOptions {
        grouping: args.groups.clone(),
        order: args.reorder.variable_order()?,
    };

    let complete = cli.symbolic.with_backend(ExploreSymbolic {
        args,
        lps: &lps,
        rewriter: &rewriter,
        transformations: cli.transformations(SYMBOLIC_LPS_PREPROCESSING),
        encoding: &encoding,
        options: &options,
        timing,
    })?;

    args.max_iterations.warn_if_incomplete(complete);

    Ok(())
}

/// Explores an LPS symbolically with the decision diagram library of `--backend`, prints the number of states and
/// deadlocks, writes the symbolic LTS to `--output` when given, and returns whether the exploration was complete.
struct ExploreSymbolic<'a> {
    args: &'a ExploreSymbolicArgs,
    lps: &'a LinearProcessSpecification,
    rewriter: &'a InnerDataRewriter,
    transformations: &'a [LpsTransformation],
    encoding: &'a SymbolicLpsOptions,
    options: &'a ReachabilityOptions,
    timing: &'a Timing,
}

impl WithBackend for ExploreSymbolic<'_> {
    type Output = bool;

    fn run<L: LddBackend, B: BddBackend>(self, storage: &L, _new_bdd: &dyn Fn() -> B) -> Result<bool, MercError> {
        let ExploreSymbolic {
            args,
            lps,
            rewriter,
            transformations,
            encoding,
            options,
            timing,
        } = self;
        let on_iteration = args.max_iterations.on_iteration();
        let mut cache = L::LenCache::default();

        if let Some(output) = &args.output {
            let result = explore_lps_symbolic_to_sym(
                storage,
                lps,
                rewriter,
                transformations,
                encoding,
                options,
                timing,
                on_iteration,
            )?;
            println!(
                "Number of states: {}",
                storage.len_cached(result.lts.states(), &mut cache)
            );
            if let Some(deadlocks) = &result.deadlocks {
                println!("Number of deadlocks: {}", storage.len_cached(deadlocks, &mut cache));
            }

            let mut file = BufWriter::new(File::create(output)?);
            write_symbolic_lts(storage, &mut file, &result.lts)?;
            Ok(result.complete)
        } else {
            let result = explore_lps_symbolic(
                storage,
                lps,
                rewriter,
                transformations,
                encoding,
                options,
                timing,
                on_iteration,
            )?;
            println!("Number of states: {}", storage.len_cached(&result.states, &mut cache));
            if let Some(deadlocks) = &result.deadlocks {
                println!("Number of deadlocks: {}", storage.len_cached(deadlocks, &mut cache));
            }
            Ok(result.complete)
        }
    }
}

/// Handles the explicit exploration of an LPS.
fn handle_explore_explicit(cli: &Cli, args: &ExploreExplicitArgs, timing: &Timing) -> Result<(), MercError> {
    let lps = args.input.read(timing, cli.rewriter)?;
    let rewriter = cli.rewriter(&lps)?;
    let transformations = cli.transformations(EXPLICIT_LPS_PREPROCESSING);

    let output_format = guess_lts_output_format(args.output.as_deref(), args.out_format, LtsFormat::Aut);

    // The binary `.lts` format additionally carries a data specification, so it's handled
    // separately (see `handle_explore_explicit_lts`).
    if output_format == LtsFormat::Lts {
        return handle_explore_explicit_lts(args, &lps, &rewriter, transformations, timing);
    }

    let aut_format = match output_format {
        LtsFormat::Aut => AutFormat::Aut,
        LtsFormat::AutMcrl2 => AutFormat::AutMcrl2,
        LtsFormat::Bcg => {
            return Err(
                "BCG output is not supported by explore-explicit; write AUT or .lts and convert with merc-lts.".into(),
            );
        }
        LtsFormat::Lts => unreachable!("handled above"),
    };

    if args.threads > 1 {
        // Parallel exploration adds transitions concurrently.
        if let Some(output) = &args.output {
            let mut file = BufWriter::new(File::create(output)?);
            let mut builder = MutexLtsBuilder::new(AutStream::with_format(&mut file, aut_format)?);
            explore_lps_explicit_parallel(
                &mut builder,
                &lps,
                &rewriter,
                transformations,
                args.caching,
                args.threads,
                args.control_flow,
                args.pinned,
                timing,
            )?;
        } else {
            // No output requested, discard the explored transitions.
            explore_lps_explicit_parallel(
                &mut (),
                &lps,
                &rewriter,
                transformations,
                args.caching,
                args.threads,
                args.control_flow,
                args.pinned,
                timing,
            )?;
        }
    } else if let Some(output) = &args.output {
        let mut file = BufWriter::new(File::create(output)?);
        let mut builder: AutStream<_, LpsMultiActionLabel> = AutStream::with_format(&mut file, aut_format)?;
        explore_lps_explicit(
            &mut builder,
            &lps,
            &rewriter,
            transformations,
            args.caching,
            args.strategy,
            args.control_flow,
            timing,
        )?;
    } else {
        // No output requested, discard the explored transitions.
        let mut builder: () = ();
        explore_lps_explicit(
            &mut builder,
            &lps,
            &rewriter,
            transformations,
            args.caching,
            args.strategy,
            args.control_flow,
            timing,
        )?;
    }

    Ok(())
}

/// Explores `lps` explicitly and streams the result straight to disk in the binary mCRL2 `.lts`
/// format via [`LtsStream`].
fn handle_explore_explicit_lts(
    args: &ExploreExplicitArgs,
    lps: &LinearProcessSpecification,
    rewriter: &InnerDataRewriter,
    transformations: &[LpsTransformation],
    timing: &Timing,
) -> Result<(), MercError> {
    let Some(output) = &args.output else {
        // No output requested: still explore (for the stats and timing), but discard the
        // transitions rather than converting and writing them for nothing.
        if args.threads > 1 {
            explore_lps_explicit_parallel(
                &mut (),
                lps,
                rewriter,
                transformations,
                args.caching,
                args.threads,
                args.control_flow,
                args.pinned,
                timing,
            )?;
        } else {
            explore_lps_explicit(
                &mut (),
                lps,
                rewriter,
                transformations,
                args.caching,
                args.strategy,
                args.control_flow,
                timing,
            )?;
        }
        return Ok(());
    };

    // `LtsStream::new` writes the data specification immediately, as the format's header.
    let stream = LtsStream::new(File::create(output)?, &lps.data_specification)?;

    if args.threads > 1 {
        let mut builder = MutexLtsBuilder::new(stream);
        explore_lps_explicit_parallel(
            &mut builder,
            lps,
            rewriter,
            transformations,
            args.caching,
            args.threads,
            args.control_flow,
            args.pinned,
            timing,
        )?;
    } else {
        let mut builder = stream;
        explore_lps_explicit(
            &mut builder,
            lps,
            rewriter,
            transformations,
            args.caching,
            args.strategy,
            args.control_flow,
            timing,
        )?;
    }

    Ok(())
}
