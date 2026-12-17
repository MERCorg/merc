use std::ffi::c_void;
use std::path::Path;
use std::path::PathBuf;

use libloading::Library;
use libloading::Symbol;
use log::info;
use tempfile::TempDir;
use tempfile::tempdir;
use toml::Table;

use merc_data::DataExpression;
use merc_sabre::InnerRewriter;
use merc_sabre::RewriteSpecification;
use merc_sabre_ffi::DataExpressionFFI;
use merc_sabre_ffi::DataExpressionRefFFI;
use merc_sabre_ffi::SabreRewriteVTable;
use merc_sabre_ffi::data_expression_ref_from_term;
use merc_sabre_ffi::into_data_expression;
use merc_sabre_ffi::rewrite_vtable;
use merc_utilities::MercError;

use crate::generate;
use crate::library::RuntimeLibrary;

pub struct SabreCompilingRewriter {
    /// Cached `rewrite` entry point of `library`. Resolved once in `new`; valid
    /// for as long as `library` stays loaded.
    rewrite_fn: extern "C-unwind" fn(&DataExpressionRefFFI<'_>) -> DataExpressionFFI,
    /// Keeps every term whose raw address is baked into the generated
    /// library protected.
    _spec: RewriteSpecification,
    /// The loaded library, keeps rewrite_fn alive.
    _library: Library,
    /// Keep the temporary directory alive so it is not removed while the
    /// library is still mapped. `None` when a caller-managed local directory is
    /// used instead.
    _temp_dir: Option<TempDir>,
}

impl InnerRewriter for SabreCompilingRewriter {
    type Context = ();

    fn create_context(&self) {}

    fn rewrite(&self, _context: &mut (), term: &DataExpression) -> DataExpression {
        let result = (self.rewrite_fn)(&data_expression_ref_from_term(term));

        // SAFETY: `result` is an owned handle produced by the generated
        // `rewrite` entry point (always via the host `create`/`protect`), so it
        // wraps a live `Box<DataExpression>`.
        unsafe { into_data_expression(result) }
    }
}

impl SabreCompilingRewriter {
    /// Compiles a rewriter for `spec` into a fresh dynamic library and loads
    /// it into the current process.
    ///
    /// `use_local_workspace` links the generated crate against this
    /// repository's `sabre_ffi` by path instead of a pinned git revision, for
    /// local development. `use_local_tmp` builds under `./tmp` instead of a
    /// fresh system temporary directory, so the generated source survives for
    /// inspection.
    ///
    /// # Errors
    ///
    /// Returns an error if the generated crate fails to compile, or if the
    /// resulting library is missing the `initialise`/`rewrite` symbols
    /// emitted by the code generator.
    pub fn new(
        spec: &RewriteSpecification,
        use_local_workspace: bool,
        use_local_tmp: bool,
    ) -> Result<SabreCompilingRewriter, MercError> {
        // Only allocate a system temporary directory when one is needed; the
        // local-tmp path uses a fixed `./tmp` directory instead.
        let system_tmp_dir = if use_local_tmp { None } else { Some(tempdir()?) };
        let temp_dir = match &system_tmp_dir {
            Some(dir) => dir.path(),
            None => Path::new("./tmp"),
        };

        let compilation_toml = include_str!(concat!(env!("OUT_DIR"), "/Compilation.toml")).parse::<Table>()?;
        let sabrec = compilation_toml.get("sabrec").ok_or("Missing [sabrec] section")?;

        let mut dependencies = vec![];

        if use_local_workspace {
            let path = sabrec
                .get("path")
                .ok_or("Missing path entry")?
                .as_str()
                .ok_or("Not a string")?;

            info!("Using local dependency {path}");
            dependencies.push(format!(
                "merc_sabre-ffi = {{ path = '{}' }}",
                PathBuf::from(path).join("./sabre_ffi").to_string_lossy()
            ));
        } else {
            // Pin to the host's git commit so the loaded library's `#[repr(C)]`
            // vtable layout matches the host exactly.
            let repository = "https://github.com/MERCorg/merc.git";
            let commit = sabrec.get("commit").and_then(|c| c.as_str()).unwrap_or_default();

            if commit.is_empty() {
                info!("Using git dependency {repository} (unpinned; no commit recorded at build time)");
                dependencies.push(format!("merc_sabre-ffi = {{ git = '{repository}' }}"));
            } else {
                info!("Using git dependency {repository} pinned to {commit}");
                dependencies.push(format!("merc_sabre-ffi = {{ git = '{repository}', rev = '{commit}' }}"));
            }
        }

        let mut compilation_crate = RuntimeLibrary::new(temp_dir, dependencies)?;

        // Write the output source file(s).
        generate(spec, compilation_crate.source_dir())?;

        let library = compilation_crate.compile()?;

        // Install the host vtable into the loaded library exactly once and cache
        // the `rewrite` entry point. All term-pool access in the library is
        // routed back through the vtable, so the library never touches its own
        // (duplicated) term pool.
        //
        // SAFETY: `initialise` and `rewrite` have the signatures emitted by the
        // code generator. The vtable's function pointers live in the host binary
        // for the whole process, satisfying the contract of `set_rewrite_vtable`.
        let rewrite_fn = unsafe {
            let initialise: Symbol<extern "C-unwind" fn(*mut c_void)> = library.get(b"initialise")?;
            let vtable: SabreRewriteVTable = rewrite_vtable();
            initialise(std::ptr::addr_of!(vtable) as *mut c_void);

            let rewrite: Symbol<extern "C-unwind" fn(&DataExpressionRefFFI<'_>) -> DataExpressionFFI> =
                library.get(b"rewrite")?;
            *rewrite
        };

        Ok(SabreCompilingRewriter {
            rewrite_fn,
            _spec: spec.clone(),
            _library: library,
            _temp_dir: system_tmp_dir,
        })
    }
}

#[cfg(test)]
mod tests {
    use ahash::AHashSet;
    use merc_data::DataExpression;
    use merc_data::to_untyped_data_expression;
    use merc_rec_tests::load_rec_from_strings;
    use merc_sabre::InnerRewriter;
    use merc_sabre::InnermostRewriter;
    use merc_sabre::RewriteSpecification;
    use merc_sabre::Rule;
    use merc_sabre::test_utility::assert_contexts_are_independent;
    use test_log::test;

    use super::SabreCompilingRewriter;

    /// The compiled rewriter computes the same normal form as the interpreted innermost rewriter.
    #[test]
    #[cfg_attr(miri, ignore)] // Miri does not support FFI.
    fn test_sabre_compiling_factorial() {
        let (spec, terms) = load_rec_from_strings(&[
            include_str!("../../../../examples/REC/rec/factorial5.rec"),
            include_str!("../../../../examples/REC/rec/factorial.rec"),
        ])
        .unwrap();

        let spec = spec.to_rewrite_spec();
        let rewriter = SabreCompilingRewriter::new(&spec, true, true).unwrap();
        let oracle = InnermostRewriter::new(&spec);
        let mut oracle_context = oracle.create_context();

        for t in terms {
            let data_term = to_untyped_data_expression(t, None);
            let rewritten_term = rewriter.rewrite(&mut rewriter.create_context(), &data_term);

            assert_eq!(rewritten_term, oracle.rewrite(&mut oracle_context, &data_term));
            assert_eq!(
                rewritten_term.to_string().chars().filter(|c| *c == 's').count(),
                120, // 5! = 120.
                "The rewritten result does not match the expected result"
            );
        }
    }

    /// On closed terms with symbols that occur in no rule, at positions that only some rules inspect,
    /// the compiled rewriter computes the normal forms written out here, which are also those of the
    /// interpreted innermost rewriter.
    #[test]
    #[cfg_attr(miri, ignore)] // Miri does not support FFI.
    fn test_sabre_compiling_symbols_without_rules() {
        let spec = fallback_spec();
        // Compile into a fresh temporary directory, so that it does not share `./tmp` with another
        // test running at the same time.
        let rewriter = SabreCompilingRewriter::new(&spec, true, false).unwrap();
        let oracle = InnermostRewriter::new(&spec);
        let mut oracle_context = oracle.create_context();

        let cases = [
            // Both rules match `f(a, b)` and the rewriters need not pick the same one, so the inputs
            // avoid it. `k` and `g` occur in no rule, only `f(x, b)` matches.
            ("f(k, b)", "c2"),
            ("f(g(k), b)", "c2"),
            ("f(g(p(a)), p(a))", "f(g(pb), pb)"),
            ("f(k, a)", "f(k, a)"),
            // `f` with another number of arguments occurs in no rule.
            ("f(p(a))", "f(pb)"),
            ("f(k, b, b)", "f(k, b, b)"),
            // Below symbols without rules.
            ("g(p(a))", "g(pb)"),
            ("g(k, g(p(a)))", "g(k, g(pb))"),
            // The occurrences of `x` only agree after rewriting `c`.
            ("q(c, h(a))", "r"),
            ("q(a, h(c))", "r"),
            ("q(k, h(a))", "q(k, h(a))"),
        ];

        let mut mismatches = Vec::new();
        for (input, expected) in cases {
            let input = term(input, &[]);
            let expected = term(expected, &[]);
            assert_eq!(
                oracle.rewrite(&mut oracle_context, &input),
                expected,
                "innermost on {input}"
            );

            let result = rewriter.rewrite(&mut rewriter.create_context(), &input);
            if result != expected {
                mismatches.push(format!("{input} gives {result}, expected {expected}"));
            }
        }
        assert_eq!(mismatches, Vec::<String>::new());
    }

    /// A variable in the input matches only rules that do not inspect its position, and is otherwise
    /// left alone.
    #[test]
    #[cfg_attr(miri, ignore)] // Miri does not support FFI.
    fn test_sabre_compiling_variables_in_input() {
        let spec = fallback_spec();
        // Compile into a fresh temporary directory, so that it does not share `./tmp` with another
        // test running at the same time.
        let rewriter = SabreCompilingRewriter::new(&spec, true, false).unwrap();
        let oracle = InnermostRewriter::new(&spec);
        let mut oracle_context = oracle.create_context();

        let cases = [
            ("f(y, b)", "c2"),
            ("f(b, y)", "f(b, y)"),
            ("g(y, p(a))", "g(y, pb)"),
            ("q(y, h(y))", "r"),
            ("y", "y"),
        ];

        let mut mismatches = Vec::new();
        for (input, expected) in cases {
            let input = term(input, &["y"]);
            let expected = term(expected, &["y"]);
            assert_eq!(
                oracle.rewrite(&mut oracle_context, &input),
                expected,
                "innermost on {input}"
            );

            let result = rewriter.rewrite(&mut rewriter.create_context(), &input);
            if result != expected {
                mismatches.push(format!("{input} gives {result}, expected {expected}"));
            }
        }
        assert_eq!(mismatches, Vec::<String>::new());
    }

    /// Threads can share the compiled library.
    #[test]
    #[cfg_attr(miri, ignore)] // Miri does not support FFI.
    fn test_sabre_compiling_is_shared_between_threads() {
        let rewriter = SabreCompilingRewriter::new(&fallback_spec(), true, false).unwrap();
        // Every thread rewrites each of the terms many times.
        let inputs = ["f(g(p(a)), p(a))", "q(c, h(a))", "g(k, g(p(a)))", "f(g(k), b)"].repeat(50);
        let terms: Vec<DataExpression> = inputs.into_iter().map(|input| term(input, &[])).collect();
        assert_contexts_are_independent(&rewriter, &terms, 4);
    }

    fn term(input: &str, variables: &[&str]) -> DataExpression {
        let variables = AHashSet::from_iter(variables.iter().map(|v| v.to_string()));
        DataExpression::from_string_untyped(input, &variables).unwrap()
    }

    /// `f(x, b)` does not inspect its first argument, `p(a)` only occurs below symbols without rules
    /// in the inputs, and `q(x, h(x))` is non-linear.
    fn fallback_spec() -> RewriteSpecification {
        RewriteSpecification::new(vec![
            Rule::new(term("f(a, b)", &[]), term("c1", &[])),
            Rule::new(term("f(x, b)", &["x"]), term("c2", &[])),
            Rule::new(term("p(a)", &[]), term("pb", &[])),
            Rule::new(term("q(x, h(x))", &["x"]), term("r", &[])),
            Rule::new(term("c", &[]), term("a", &[])),
        ])
    }
}
