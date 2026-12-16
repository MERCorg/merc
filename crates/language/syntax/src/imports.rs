//! `%import "relative/path.mcrl2"` — splicing one data specification's declarations into
//! another before type checking, using mCRL2's own comment character so a file that uses it
//! stays valid, ordinary mCRL2.

use std::collections::HashMap;
use std::path::Path;
use std::path::PathBuf;

use merc_pest_consume::Error as PestError;
use merc_utilities::MercError;
use merc_utilities::SourceId;
use merc_utilities::SourceMap;
use merc_utilities::Span;
use merc_utilities::Spanned;

use crate::OffsetSpans;
use crate::Rule;
use crate::UntypedDataSpecification;
use crate::UntypedProcessSpecification;
use crate::UntypedStateFrmSpec;

/// One `%import "relative/path"` directive, as found by [scan_imports]: the raw path text
/// between the quotes, not yet resolved against the importing file's directory.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImportDirective {
    pub path: String,
    /// Span of just the quoted path text (excluding the quotes themselves).
    pub path_span: Span,
}

/// A parse failure's location and message, extracted from the parser's own error at the point
/// [ImportError::Parse] is built — see [ImportError::syntax_error].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SyntaxError {
    /// Where the failure was reported, at the same shared, global ([SourceMap]-wide) offset as
    /// every other span produced while resolving this import tree.
    pub span: Span,
    /// The parser's own rendered message, avoids depending on `pest`.
    pub message: String,
}

/// The `%import` graph resolved alongside one `parse_with_imports` call: which file every
/// directive, transitively, ends up resolving to.
#[derive(Clone, Debug, Default)]
pub struct ImportGraph {
    /// The [SourceId] of the file `parse_with_imports` was called on.
    pub root: SourceId,
    /// One entry per `%import` directive actually resolved, in load order: the importing file,
    /// the directive's own span (at the importer's shared, global offset), and the file it
    /// resolved to.
    pub edges: Vec<(SourceId, Span, SourceId)>,
}

impl From<&PestError<Rule>> for SyntaxError {
    fn from(error: &PestError<Rule>) -> Self {
        let (start, end) = match error.location {
            pest::error::InputLocation::Pos(pos) => (pos, pos),
            pest::error::InputLocation::Span((start, end)) => (start, end),
        };
        SyntaxError {
            span: Span::new(start, end),
            message: error.variant.message().into_owned(),
        }
    }
}

/// A failure resolving the import graph rooted at one `parse_with_imports` call: an `%import`
/// directive whose target couldn't be resolved, an import cycle, or a file (reached directly or
/// transitively) that failed to parse.
///
/// Every variant keeps the failure's own underlying error structured — as the original
/// [MercError] rather than a message rendered into a `String` — so a caller with access to the
/// [SourceMap] (an LSP) can recover it via [MercError::downcast_ref] and build a precise
/// diagnostic, instead of re-parsing formatted text. [ImportError::syntax_error] does exactly
/// that for a parse failure, however deeply nested behind [ImportError::Unresolved] layers it is.
#[derive(Debug, thiserror::Error)]
pub enum ImportError {
    /// A `%import` directive's target couldn't be loaded: the file is missing or unreadable,
    /// fails to parse ([ImportError::Parse]), or has an unresolved import of its own (another
    /// [ImportError], one level further down).
    #[error("cannot resolve %import \"{path}\": {cause}")]
    Unresolved {
        /// The relative path exactly as written in the directive (`directive.node.path`), not
        /// the path it was resolved against the importing file's directory to.
        path: String,
        /// Span of the failing directive's own quoted path, at the importing file's global
        /// (shared [SourceMap]) offset.
        span: Span,
        /// The underlying failure, kept as the original [MercError].
        cause: MercError,
    },

    /// A cycle of `%import` directives, each importing the next, with no acyclic root.
    #[error("import cycle detected:\n  {}", cycle.join("\n  imports "))]
    Cycle {
        /// The cyclic chain of canonicalized paths, outermost first, already rendered for
        /// display (a caller wanting the raw paths back would need to re-canonicalize).
        cycle: Vec<String>,
    },

    /// A file reached via `%import` (or the root file of the resolution itself) failed to parse.
    #[error("in {}:\n{cause}", path.display())]
    Parse {
        path: PathBuf,
        /// Structured location/message for the failure, already shifted into the shared, global
        /// offset space — see [ImportError::syntax_error].
        syntax_error: SyntaxError,
        /// The parser's own [MercError], kept for its `Display` (which additionally renders the
        /// offending source line) and for a caller that specifically wants the raw pest error.
        cause: MercError,
    },
}

impl ImportError {
    /// The span of the failing `%import` directive itself. `None` for [ImportError::Cycle] and
    /// [ImportError::Parse], neither of which is anchored to one particular directive.
    pub fn span(&self) -> Option<&Span> {
        match self {
            ImportError::Unresolved { span, .. } => Some(span),
            ImportError::Cycle { .. } | ImportError::Parse { .. } => None,
        }
    }

    /// If this failure was ultimately a parse failure — reached directly or through any number
    /// of nested [ImportError::Unresolved] layers — its location and message, already shifted
    /// into the shared, global offset space. `None` for a missing file, an I/O error, or an
    /// import cycle.
    pub fn syntax_error(&self) -> Option<&SyntaxError> {
        match self {
            ImportError::Parse { syntax_error, .. } => Some(syntax_error),
            ImportError::Unresolved { cause, .. } => {
                cause.downcast_ref::<ImportError>().and_then(ImportError::syntax_error)
            }
            ImportError::Cycle { .. } => None,
        }
    }
}

/// Wraps a parser failure at `path` (whose own text starts at `base` in the shared [SourceMap]
/// offset space) into an [ImportError::Parse], shifting the parser's [SyntaxError] out of
/// file-local coordinates the same way every other span produced while parsing that file is
/// shifted (see [crate::OffsetSpans]).
fn parse_error(path: &Path, base: usize, cause: MercError) -> MercError {
    let mut syntax_error = cause
        .downcast_ref::<PestError<Rule>>()
        .map(SyntaxError::from)
        .unwrap_or_else(|| SyntaxError {
            span: Span::default(),
            message: cause.to_string(),
        });
    syntax_error.span.shift(base);

    MercError::from(ImportError::Parse {
        path: path.to_path_buf(),
        syntax_error,
        cause,
    })
}

/// Scans `text` line by line for `%import "relative/path"` directives: a line,
/// once its leading and trailing whitespace is trimmed, of the exact shape
/// `%import "PATH"`.
///
/// Spans are local to `text`; a caller splicing multiple files together is
/// responsible for shifting them into the shared, [SourceMap]-wide offset
/// space, the same way every other span from that file's parse is.
pub fn scan_imports(text: &str) -> Vec<Spanned<ImportDirective>> {
    let mut directives = Vec::new();
    let mut offset = 0;

    for line in text.split_inclusive('\n') {
        let leading_whitespace = line.len() - line.trim_start().len();
        let trimmed = line.trim();
        if let Some(directive) = parse_import_line(trimmed, offset + leading_whitespace) {
            // The span covers the whole line, trailing newline excluded, so a rendered error
            // underlines the entire directive rather than just the path.
            let end = offset + line.trim_end_matches('\n').len();
            directives.push(Spanned::new(directive, Span::new(offset, end)));
        }
        offset += line.len();
    }

    directives
}

/// Recognizes one already-trimmed line as `%import "PATH"`, with no trailing content after the
/// closing quote. `base` is `trimmed`'s own offset within the file being scanned, used to give
/// [ImportDirective::path_span] an absolute (file-local) span rather than one relative to
/// `trimmed`.
fn parse_import_line(trimmed: &str, base: usize) -> Option<ImportDirective> {
    let rest = trimmed.strip_prefix("%import")?;
    // Require at least one whitespace character between the keyword and the opening quote, so
    // `%importance` is not misparsed as a directive.
    let rest = rest.strip_prefix(char::is_whitespace)?.trim_start();
    let path = rest.strip_prefix('"')?.strip_suffix('"')?;

    if path.is_empty() || path.contains('"') {
        return None;
    }

    // `rest` still ends exactly where `trimmed` does, so its start is the byte offset of the
    // opening quote within `trimmed`; the path text itself starts one byte past that.
    let quote_offset = trimmed.len() - rest.len();
    let path_start = base + quote_offset + 1;
    let path_end = path_start + path.len();

    Some(ImportDirective {
        path: path.to_string(),
        path_span: Span::new(path_start, path_end),
    })
}

/// Implemented by every untyped AST that `%import` can compose.
trait ImportMergeable: Sized + OffsetSpans {
    /// Parses one file's complete text, at its own zero-based offsets — [`OffsetSpans::offset_spans`]
    /// rebases the result into the shared space afterwards, so this never sees padded text.
    fn parse_own_text(text: &str) -> Result<Self, MercError>;

    /// Merges an *imported* file's declarations into `self`, ahead of anything `self` already
    /// holds. Used for every file reached via a `%import` directive, however deeply nested.
    fn merge_imported(&mut self, other: &Self);

    /// As [Self::merge_imported], but for the root file's own parse.
    ///
    /// Can be used to merge the root file's own declarations in the same way as
    /// imported files.
    fn merge_own(&mut self, other: &Self) {
        self.merge_imported(other);
    }
}

impl ImportMergeable for UntypedDataSpecification {
    fn parse_own_text(text: &str) -> Result<Self, MercError> {
        UntypedDataSpecification::parse(text)
    }

    fn merge_imported(&mut self, other: &Self) {
        self.merge(other);
    }
}

impl ImportMergeable for UntypedProcessSpecification {
    fn parse_own_text(text: &str) -> Result<Self, MercError> {
        UntypedProcessSpecification::parse(text)
    }

    fn merge_imported(&mut self, other: &Self) {
        self.merge(other);
    }

    fn merge_own(&mut self, other: &Self) {
        self.merge(other);
        self.init = other.init.clone();
    }
}

/// Depth-first import resolution state, threaded through one call to
/// [UntypedDataSpecification::parse_with_imports] (or another type's own `parse_with_imports`).
struct Resolver<'a, T> {
    sources: &'a mut SourceMap,
    /// Every file whose declarations have already been merged, by canonicalized path — so a
    /// diamond import (the same file reached from two different places in the tree) is merged
    /// once, not once per import site.
    merged: HashMap<PathBuf, SourceId>,
    /// The canonicalized paths currently being loaded, innermost last — a file reappearing in
    /// here (rather than just in `merged`) is a cycle, not a diamond.
    stack: Vec<PathBuf>,
    /// Every `%import` directive resolved so far, in load order — becomes [`ImportGraph::edges`].
    graph: Vec<(SourceId, Span, SourceId)>,
    _marker: std::marker::PhantomData<T>,
}

impl<'a, T: ImportMergeable> Resolver<'a, T> {
    /// Starts a fresh resolution against `sources`, with nothing loaded yet.
    fn new(sources: &'a mut SourceMap) -> Self {
        Resolver {
            sources,
            merged: HashMap::new(),
            stack: Vec::new(),
            graph: Vec::new(),
            _marker: std::marker::PhantomData,
        }
    }

    /// As [Self::load_with_text], with no explicit text override — `path` is read from disk.
    fn load(&mut self, path: &Path, output: &mut T) -> Result<SourceId, MercError> {
        self.load_with_text(path, None, output)
    }

    /// Loads `path`, merging its declarations into `output` ahead of anything
    /// `output` already holds, and returns the [SourceId] it was registered
    /// under. A file already merged earlier in this resolution is skipped
    /// rather than merged a second time.
    ///
    /// `text_override`, when given, is used as `path`'s own text instead of reading it from disk.
    fn load_with_text(
        &mut self,
        path: &Path,
        text_override: Option<&str>,
        output: &mut T,
    ) -> Result<SourceId, MercError> {
        let canonical = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());

        if let Some(&id) = self.merged.get(&canonical) {
            return Ok(id);
        }

        if let Some(position) = self.stack.iter().position(|p| p == &canonical) {
            let cycle = self.stack[position..]
                .iter()
                .chain(std::iter::once(&canonical))
                .map(|p| p.display().to_string())
                .collect::<Vec<_>>();
            return Err(MercError::from(ImportError::Cycle { cycle }));
        }

        // A file is the *root* of this resolution exactly when nothing is on the stack yet.
        let is_root = self.stack.is_empty();

        let source_id = match text_override {
            Some(text) => self.sources.add_text(path.display().to_string(), text.to_string()),
            None => self.sources.load_file(path)?,
        };
        // The file's text is registered — and so its base offset into the shared, global byte
        // space fixed — *before* it (or anything it imports) is parsed, which is what lets the
        // offset pass below rebase this file's own, zero-based spans into that space.
        let base = self.sources.base_offset(source_id);
        let text = self.sources.text(source_id).to_string();

        self.stack.push(canonical.clone());

        let directory = path.parent().unwrap_or_else(|| Path::new("."));
        for directive in scan_imports(&text) {
            let import_path = directory.join(&directive.node.path);
            let span = Span::new(base + directive.span.start, base + directive.span.end);
            let child_id = self.load(&import_path, output).map_err(|error| {
                MercError::from(ImportError::Unresolved {
                    path: directive.node.path.clone(),
                    span: span.clone(),
                    cause: error,
                })
            })?;
            self.graph.push((source_id, span, child_id));
        }

        let mut file_spec = T::parse_own_text(&text).map_err(|error| parse_error(path, base, error))?;
        file_spec.offset_spans(base);
        if is_root {
            output.merge_own(&file_spec);
        } else {
            output.merge_imported(&file_spec);
        }

        self.stack.pop();
        self.merged.insert(canonical, source_id);

        Ok(source_id)
    }
}

impl UntypedDataSpecification {
    /// Parses `root_path` and every data specification it (transitively)
    /// `%import`s, merging them all into one [UntypedDataSpecification].
    ///
    /// Every declaration keeps a [merc_utilities::Span] that renders correctly
    /// (see [merc_utilities::Span::render]) against the returned `sources`,
    /// whether it came from `root_path` or from something it imported.
    ///
    /// `sources` accumulates every file loaded this way; pass a fresh, empty
    /// [SourceMap] for a single call, or reuse one across several
    /// `parse_with_imports` calls so a file imported by more than one of them
    /// is still only loaded once.
    pub fn parse_with_imports(
        root_path: &Path,
        sources: &mut SourceMap,
    ) -> Result<(UntypedDataSpecification, ImportGraph), MercError> {
        let mut resolver: Resolver<UntypedDataSpecification> = Resolver::new(sources);
        let mut output = UntypedDataSpecification::default();
        let root = resolver.load(root_path, &mut output)?;
        Ok((
            output,
            ImportGraph {
                root,
                edges: resolver.graph,
            },
        ))
    }
}

impl UntypedProcessSpecification {
    /// As [UntypedDataSpecification::parse_with_imports], for a process specification: `root_path`
    /// and every process (or data) specification it (transitively) `%import`s are parsed and
    /// merged into one [UntypedProcessSpecification], with the same span/`sources`/cycle/diamond
    /// guarantees.
    ///
    /// `text` is `root_path`'s own text, used as-is rather than re-read from disk.
    pub fn parse_with_imports(
        root_path: &Path,
        text: &str,
        sources: &mut SourceMap,
    ) -> Result<(UntypedProcessSpecification, ImportGraph), MercError> {
        let mut resolver: Resolver<UntypedProcessSpecification> = Resolver::new(sources);
        let mut output = UntypedProcessSpecification::default();
        let root = resolver.load_with_text(root_path, Some(text), &mut output)?;
        Ok((
            output,
            ImportGraph {
                root,
                edges: resolver.graph,
            },
        ))
    }
}

impl UntypedStateFrmSpec {
    /// Parses `root_path` as a modal (mu-calculus) state-formula specification,
    /// resolving every `%import` directive found in its own text against
    /// process specifications rather than other formula files.
    ///
    /// `text` is `root_path`'s own text, used as-is rather than re-read from
    /// disk.
    pub fn parse_with_imports(
        root_path: &Path,
        text: &str,
        sources: &mut SourceMap,
    ) -> Result<(UntypedStateFrmSpec, ImportGraph), MercError> {
        let root_id = sources.add_text(root_path.display().to_string(), text.to_string());
        // Registered (and so base-offset-fixed) before anything it imports is parsed, same
        // offset-rebasing precondition `Resolver::load` relies on for every other file kind.
        let base = sources.base_offset(root_id);
        let text = sources.text(root_id).to_string();

        let directory = root_path.parent().unwrap_or_else(|| Path::new("."));
        let mut resolver: Resolver<UntypedProcessSpecification> = Resolver::new(sources);
        let mut imported = UntypedProcessSpecification::default();
        for directive in scan_imports(&text) {
            let import_path = directory.join(&directive.node.path);
            let span = Span::new(base + directive.span.start, base + directive.span.end);
            let child_id = resolver.load(&import_path, &mut imported).map_err(|error| {
                MercError::from(ImportError::Unresolved {
                    path: directive.node.path.clone(),
                    span: span.clone(),
                    cause: error,
                })
            })?;
            resolver.graph.push((root_id, span, child_id));
        }
        let edges = resolver.graph;

        let mut spec = UntypedStateFrmSpec::parse(&text).map_err(|error| parse_error(root_path, base, error))?;
        spec.offset_spans(base);

        // `imported` was built the same way `Resolver::load` builds up a file's own accumulator.
        imported.data_specification.merge(&spec.data_specification);
        imported
            .action_declarations
            .extend_from_slice(&spec.action_declarations);
        spec.data_specification = imported.data_specification;
        spec.action_declarations = imported.action_declarations;

        Ok((spec, ImportGraph { root: root_id, edges }))
    }
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::Path;

    use merc_utilities::MercError;
    use merc_utilities::SourceMap;
    use merc_utilities::Span;

    use super::ImportError;
    use super::scan_imports;
    use crate::UntypedDataSpecification;
    use crate::UntypedProcessSpecification;
    use crate::UntypedStateFrmSpec;

    #[test]
    fn test_scan_imports_finds_a_directive_line() {
        let text = "sort D;\n%import \"other.mcrl2\"\nmap f: D;\n";

        let directives = scan_imports(text);

        assert_eq!(directives.len(), 1);
        assert_eq!(directives[0].node.path, "other.mcrl2");
        assert_eq!(
            &text[directives[0].span.start..directives[0].span.end],
            "%import \"other.mcrl2\""
        );
    }

    #[test]
    fn test_scan_imports_ignores_ordinary_comments() {
        let text = "% just a comment\n%importance is not a directive\n%import\"a.mcrl2\"\nsort D;\n";
        assert!(scan_imports(text).is_empty());
    }

    #[test]
    fn test_scan_imports_ignores_a_directive_with_trailing_garbage() {
        assert!(scan_imports("%import \"a.mcrl2\" extra\n").is_empty());
    }

    #[test]
    fn test_scan_imports_allows_leading_whitespace() {
        let directives = scan_imports("   %import \"a.mcrl2\"\n");
        assert_eq!(directives.len(), 1);
        assert_eq!(directives[0].node.path, "a.mcrl2");
    }

    /// Writes `files` (relative path, contents) into a fresh temporary directory.
    fn temp_project(files: &[(&str, &str)]) -> tempfile::TempDir {
        let dir = tempfile::tempdir().expect("should create a temp directory");
        for (name, contents) in files {
            let path = dir.path().join(name);
            if let Some(parent) = path.parent() {
                fs::create_dir_all(parent).expect("should create parent directories");
            }
            fs::write(path, contents).expect("should write the fixture file");
        }
        dir
    }

    /// Downcasts `error` into the structured [ImportError].
    fn as_import_error(error: &MercError) -> &ImportError {
        error
            .downcast_ref::<ImportError>()
            .expect("expected a structured ImportError")
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Uses the filesystem.
    fn test_parse_with_imports_merges_the_imported_declarations() {
        let dir = temp_project(&[
            ("main.mcrl2", "%import \"common.mcrl2\"\nmap g: D;\n"),
            ("common.mcrl2", "sort D;\n"),
        ]);

        let mut sources = SourceMap::new();
        let (spec, _graph) = UntypedDataSpecification::parse_with_imports(&dir.path().join("main.mcrl2"), &mut sources)
            .expect("should resolve the import");

        assert_eq!(spec.to_string(), "sort\n   D;\n\nmap\n   g: D;\n\n");
        // Every declaration's span refers to the file it was declared in.
        assert_eq!(locate(&sources, &spec.sort_declarations[0].span), ("common.mcrl2", "D"));
        assert_eq!(
            locate(&sources, &spec.map_declarations[0].identifier.span),
            ("main.mcrl2", "g")
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Uses the filesystem.
    fn test_parse_with_imports_merges_a_diamond_import_once() {
        let dir = temp_project(&[
            ("main.mcrl2", "%import \"a.mcrl2\"\n%import \"b.mcrl2\"\n"),
            ("a.mcrl2", "%import \"common.mcrl2\"\n"),
            ("b.mcrl2", "%import \"common.mcrl2\"\n"),
            ("common.mcrl2", "sort D;\n"),
        ]);

        let mut sources = SourceMap::new();
        let (spec, graph) = UntypedDataSpecification::parse_with_imports(&dir.path().join("main.mcrl2"), &mut sources)
            .expect("should resolve the diamond import");

        assert_eq!(spec.sort_declarations.len(), 1);

        // One edge per `%import` directive, so `common.mcrl2` has an edge from both `a` and `b`. The
        // span of an edge refers to the directive in the importing file.
        assert!(sources.path(graph.root).ends_with("main.mcrl2"));
        let mut edges: Vec<(String, String)> = graph
            .edges
            .iter()
            .map(|(importer, span, imported)| {
                let name = |id| {
                    Path::new(sources.path(id))
                        .file_name()
                        .and_then(|name| name.to_str())
                        .expect("the source has a file name")
                        .to_string()
                };
                let (file, directive) = locate(&sources, span);
                assert_eq!(file, name(*importer));
                assert_eq!(directive, format!("%import \"{}\"", name(*imported)));
                (name(*importer), name(*imported))
            })
            .collect();
        edges.sort();
        assert_eq!(
            edges,
            [
                ("a.mcrl2".to_string(), "common.mcrl2".to_string()),
                ("b.mcrl2".to_string(), "common.mcrl2".to_string()),
                ("main.mcrl2".to_string(), "a.mcrl2".to_string()),
                ("main.mcrl2".to_string(), "b.mcrl2".to_string()),
            ]
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Uses the filesystem.
    fn test_parse_with_imports_rejects_a_cycle() {
        let dir = temp_project(&[
            ("a.mcrl2", "%import \"b.mcrl2\"\n"),
            ("b.mcrl2", "%import \"a.mcrl2\"\n"),
        ]);

        let error = UntypedDataSpecification::parse_with_imports(&dir.path().join("a.mcrl2"), &mut SourceMap::new())
            .expect_err("a cyclic import must be rejected");

        assert!(error.to_string().contains("import cycle detected"), "got: {error}");
    }

    /// The reported cycle does not contain the file that leads to it.
    #[test]
    #[cfg_attr(miri, ignore)] // Uses the filesystem.
    fn test_parse_with_imports_reports_only_the_files_on_the_cycle() {
        let dir = temp_project(&[
            ("main.mcrl2", "%import \"a.mcrl2\"\n"),
            ("a.mcrl2", "%import \"b.mcrl2\"\n"),
            ("b.mcrl2", "%import \"a.mcrl2\"\n"),
        ]);

        let error = UntypedDataSpecification::parse_with_imports(&dir.path().join("main.mcrl2"), &mut SourceMap::new())
            .expect_err("a cyclic import must be rejected");

        let mut import_error = as_import_error(&error);
        while let ImportError::Unresolved { cause, .. } = import_error {
            import_error = as_import_error(cause);
        }
        let ImportError::Cycle { cycle } = import_error else {
            panic!("expected ImportError::Cycle, got: {import_error:?}");
        };
        let files: Vec<_> = cycle.iter().map(|path| Path::new(path).file_name()).collect();
        assert_eq!(files, ["a.mcrl2", "b.mcrl2", "a.mcrl2"].map(|name| Some(name.as_ref())));
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Uses the filesystem.
    fn test_parse_with_imports_rejects_a_self_import() {
        let dir = temp_project(&[("a.mcrl2", "%import \"a.mcrl2\"\n")]);

        let error = UntypedDataSpecification::parse_with_imports(&dir.path().join("a.mcrl2"), &mut SourceMap::new())
            .expect_err("a file importing itself must be rejected");

        assert!(error.to_string().contains("import cycle detected"), "got: {error}");
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Uses the filesystem.
    fn test_parse_with_imports_reports_a_missing_import_as_a_structured_error() {
        let text = "%import \"missing.mcrl2\"\ninit delta;\n";
        let dir = temp_project(&[("main.mcrl2", text)]);

        let error = UntypedDataSpecification::parse_with_imports(&dir.path().join("main.mcrl2"), &mut SourceMap::new())
            .expect_err("importing a nonexistent file must fail");

        let import_error = as_import_error(&error);
        let ImportError::Unresolved { path, .. } = import_error else {
            panic!("expected ImportError::Unresolved, got: {import_error:?}");
        };
        assert_eq!(path, "missing.mcrl2");
        assert_eq!(import_error.span(), Some(&Span::new(0, text.find('\n').unwrap())));
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Uses the filesystem.
    fn test_parse_with_imports_reports_a_transitively_missing_import_against_the_root_files_own_directive() {
        // `main.mcrl2` imports `common.mcrl2`, which itself imports something missing.
        let main_text = "%import \"common.mcrl2\"\ninit delta;\n";
        let dir = temp_project(&[
            ("main.mcrl2", main_text),
            ("common.mcrl2", "%import \"missing.mcrl2\"\n"),
        ]);

        let mut sources = SourceMap::new();
        let error = UntypedDataSpecification::parse_with_imports(&dir.path().join("main.mcrl2"), &mut sources)
            .expect_err("a transitively missing import must fail");

        let import_error = as_import_error(&error);
        let ImportError::Unresolved { path, cause, .. } = import_error else {
            panic!("expected ImportError::Unresolved, got: {import_error:?}");
        };
        assert_eq!(path, "common.mcrl2");
        assert_eq!(import_error.span(), Some(&Span::new(0, main_text.find('\n').unwrap())));
        assert!(
            import_error.to_string().contains("missing.mcrl2"),
            "expected the nested failure to be mentioned in the message, got: {import_error}"
        );

        // The nested failure is preserved as an `ImportError` in the `cause`.
        let nested = as_import_error(cause);
        let ImportError::Unresolved { path, span, .. } = nested else {
            panic!("expected ImportError::Unresolved, got: {nested:?}");
        };
        assert_eq!(path, "missing.mcrl2");
        assert_eq!(locate(&sources, span), ("common.mcrl2", "%import \"missing.mcrl2\""));
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Uses the filesystem.
    fn test_parse_with_imports_reports_a_syntax_error_as_a_structured_syntax_error() {
        let dir = temp_project(&[("main.mcrl2", "sort D\n")]); // Missing the trailing `;`.

        let error = UntypedDataSpecification::parse_with_imports(&dir.path().join("main.mcrl2"), &mut SourceMap::new())
            .expect_err("a syntax error must fail parsing");

        let import_error = as_import_error(&error);
        assert!(
            matches!(import_error, ImportError::Parse { .. }),
            "expected ImportError::Parse, got: {import_error:?}"
        );
        assert!(
            import_error.syntax_error().is_some(),
            "expected the underlying syntax error to be recoverable, got: {import_error:?}"
        );
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Uses the filesystem.
    fn test_parse_with_imports_recovers_a_transitively_imported_files_syntax_error() {
        let dir = temp_project(&[
            ("main.mcrl2", "%import \"common.mcrl2\"\nmap g: D;\n"),
            ("common.mcrl2", "sort D\n"), // Missing the trailing `;`.
        ]);

        let mut sources = SourceMap::new();
        let error = UntypedDataSpecification::parse_with_imports(&dir.path().join("main.mcrl2"), &mut sources)
            .expect_err("a transitively broken import must fail");

        let import_error = as_import_error(&error);
        assert!(
            matches!(import_error, ImportError::Unresolved { .. }),
            "expected ImportError::Unresolved, got: {import_error:?}"
        );
        let syntax_error = import_error
            .syntax_error()
            .expect("the syntax error of the imported file should be recoverable");
        assert_eq!(locate(&sources, &syntax_error.span).0, "common.mcrl2");
    }

    #[test]
    fn test_scan_imports_path_span_covers_just_the_quoted_path() {
        let text = "sort D;\n  %import \"a.mcrl2\"\n";
        let directives = scan_imports(text);

        assert_eq!(directives.len(), 1);
        let path_span = &directives[0].node.path_span;
        assert_eq!(&text[path_span.start..path_span.end], "a.mcrl2");
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Uses the filesystem.
    fn test_process_spec_parse_with_imports_merges_the_imported_declarations() {
        let main_text = "%import \"common.mcrl2\"\nact b: D;\ninit a(c) . b(c);\n";
        let dir = temp_project(&[
            ("main.mcrl2", main_text),
            ("common.mcrl2", "sort D;\ncons c: D;\nact a: D;\n"),
        ]);

        let mut sources = SourceMap::new();
        let (spec, _graph) =
            UntypedProcessSpecification::parse_with_imports(&dir.path().join("main.mcrl2"), main_text, &mut sources)
                .expect("should resolve the import");

        assert_eq!(spec.data_specification.sort_declarations.len(), 1);
        assert_eq!(spec.data_specification.constructor_declarations.len(), 1);
        let actions: Vec<(&str, &str)> = spec
            .action_declarations
            .iter()
            .map(|decl| locate(&sources, &decl.identifier.span))
            .collect();
        assert_eq!(actions, [("common.mcrl2", "a"), ("main.mcrl2", "b")]);
        assert_eq!(spec.init.expect("main.mcrl2 has an init").to_string(), "(a(c) . b(c))");
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Uses the filesystem.
    fn test_process_spec_parse_with_imports_keeps_the_importing_files_own_init() {
        // An imported file may have an `init` of its own, which must not override the importing one.
        let main_text = "%import \"common.mcrl2\"\nact b;\ninit b;\n";
        // The given text is used for the root file, not the text on disk.
        let dir = temp_project(&[("main.mcrl2", "not read"), ("common.mcrl2", "act a;\ninit a;\n")]);

        let (spec, _graph) = UntypedProcessSpecification::parse_with_imports(
            &dir.path().join("main.mcrl2"),
            main_text,
            &mut SourceMap::new(),
        )
        .expect("should resolve the import");

        assert_eq!(spec.action_declarations.len(), 2);
        assert_eq!(spec.init.expect("main.mcrl2's own init must survive").to_string(), "b");
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Uses the filesystem.
    fn test_modal_spec_parse_with_imports_merges_the_imported_declarations() {
        let formula_text = "%import \"common.mcrl2\"\nsort E;\nact b;\nform nu X . [a]X;\n";
        // The given text is used for the formula, not the text on disk.
        let dir = temp_project(&[("formula.mcf", "not read"), ("common.mcrl2", "sort D;\nact a;\n")]);

        // An earlier source, so that the spans of the formula are not local to its own text.
        let mut sources = SourceMap::new();
        sources.add_text("earlier.mcrl2".to_string(), "sort Earlier;".to_string());
        let (spec, graph) =
            UntypedStateFrmSpec::parse_with_imports(&dir.path().join("formula.mcf"), formula_text, &mut sources)
                .expect("should resolve the import");

        let actions: Vec<(&str, &str)> = spec
            .action_declarations
            .iter()
            .map(|decl| locate(&sources, &decl.identifier.span))
            .collect();
        assert_eq!(actions, [("common.mcrl2", "a"), ("formula.mcf", "b")]);
        let sorts: Vec<(&str, &str)> = spec
            .data_specification
            .sort_declarations
            .iter()
            .map(|decl| locate(&sources, &decl.span))
            .collect();
        assert_eq!(sorts, [("common.mcrl2", "D"), ("formula.mcf", "E")]);
        assert_eq!(graph.edges.len(), 1);
        let (importer, span, imported) = &graph.edges[0];
        assert_eq!(*importer, graph.root);
        assert_eq!(locate(&sources, span), ("formula.mcf", "%import \"common.mcrl2\""));
        assert!(sources.path(*imported).ends_with("common.mcrl2"));
        assert_eq!(spec.formula.to_string(), "(nu X . [a]X)");
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Uses the filesystem.
    fn test_modal_spec_parse_with_imports_locates_its_errors() {
        let dir = temp_project(&[]);
        let parse = |text: &str, sources: &mut SourceMap| {
            // An earlier source, so that the spans of the formula are not local to its own text.
            sources.add_text("earlier.mcrl2".to_string(), "sort Earlier;".to_string());
            UntypedStateFrmSpec::parse_with_imports(&dir.path().join("formula.mcf"), text, sources)
                .expect_err("the formula is invalid")
        };

        let mut sources = SourceMap::new();
        let error = parse("%import \"missing.mcrl2\"\nform true;\n", &mut sources);
        let import_error = as_import_error(&error);
        let ImportError::Unresolved { path, span, .. } = import_error else {
            panic!("expected ImportError::Unresolved, got: {import_error:?}");
        };
        assert_eq!(path, "missing.mcrl2");
        assert_eq!(locate(&sources, span), ("formula.mcf", "%import \"missing.mcrl2\""));

        let mut sources = SourceMap::new();
        let text = "form true &&;\n";
        let error = parse(text, &mut sources);
        let syntax_error = as_import_error(&error).syntax_error().expect("expected a syntax error");
        let id = sources.lookup(syntax_error.span.start);
        assert!(sources.path(id).ends_with("formula.mcf"));
        assert_eq!(
            syntax_error.span.start - sources.base_offset(id),
            text.find(';').unwrap()
        );
    }

    #[test]
    fn test_scan_imports_finds_every_directive_in_order() {
        let directives = scan_imports("%import \"a.mcrl2\"\nsort D;\n%import \"b.mcrl2\"\n");

        let paths: Vec<&str> = directives
            .iter()
            .map(|directive| directive.node.path.as_str())
            .collect();
        assert_eq!(paths, ["a.mcrl2", "b.mcrl2"]);
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Uses the filesystem.
    fn test_parse_with_imports_resolves_paths_relative_to_the_importing_file() {
        let dir = temp_project(&[
            ("main.mcrl2", "%import \"lib/a.mcrl2\"\n"),
            ("lib/a.mcrl2", "%import \"b.mcrl2\"\nsort A;\n"),
            ("lib/b.mcrl2", "sort B;\n"),
        ]);

        let mut sources = SourceMap::new();
        let (spec, graph) = UntypedDataSpecification::parse_with_imports(&dir.path().join("main.mcrl2"), &mut sources)
            .expect("should resolve the nested import");

        let mut sorts: Vec<String> = spec.sort_declarations.iter().map(|decl| decl.to_string()).collect();
        sorts.sort();
        assert_eq!(sorts, ["A", "B"]);
        assert_eq!(graph.edges.len(), 2);
    }

    /// The file name and the text that `span` refers to in `sources`.
    fn locate<'a>(sources: &'a SourceMap, span: &Span) -> (&'a str, &'a str) {
        let id = sources.lookup(span.start);
        let base = sources.base_offset(id);
        let name = Path::new(sources.path(id))
            .file_name()
            .and_then(|name| name.to_str())
            .expect("the source has a file name");
        (name, &sources.text(id)[span.start - base..span.end - base])
    }
}
