use std::path::Path;

use crate::tagged_index::TagIndex;

/// Tag for [`SourceId`], see [`crate::TagIndex`].
#[derive(Debug)]
pub struct SourceTag;

/// Identifies one file loaded into a [`SourceMap`]. Cheap to copy, only meaningful relative to
/// the `SourceMap` that produced it.
pub type SourceId = TagIndex<usize, SourceTag>;

/// Owns every file loaded into one compilation and assigns each a disjoint slice of one shared,
/// global byte-offset space.
#[derive(Default)]
pub struct SourceMap {
    /// Sorted by `base`, ascending, each separated from the next by a one-byte gap (see
    /// [SourceMap::add]) that belongs to neither file.
    files: Vec<SourceFile>,
}

impl SourceMap {
    /// Creates an empty source map.
    pub fn new() -> Self {
        Self::default()
    }

    /// Loads `path` from disk and registers its contents as a new file.
    pub fn load_file(&mut self, path: &Path) -> std::io::Result<SourceId> {
        let text = std::fs::read_to_string(path)?;
        Ok(self.add(path.display().to_string(), text, false))
    }

    /// Registers `text` directly, under `name`, as ordinary (non-virtual) source — for text with
    /// no on-disk file behind it, such as a single in-memory buffer (LSP editing, an ad hoc
    /// expression string) that still deserves file-accurate rendering.
    pub fn add_text<N: Into<String>, T: Into<String>>(&mut self, name: N, text: T) -> SourceId {
        self.add(name.into(), text.into(), false)
    }

    /// Registers `text` as *virtual*: generated content with no real file behind it at all, such
    /// as the system-defined ("Appendix B") built-in declarations. See [`SourceMap::is_virtual`].
    pub fn add_virtual<N: Into<String>, T: Into<String>>(&mut self, name: N, text: T) -> SourceId {
        self.add(name.into(), text.into(), true)
    }

    fn add(&mut self, name: String, text: String, is_virtual: bool) -> SourceId {
        // A one-byte gap after the previous file means an offset one-past-its-end can never
        // collide with the next file's own base.
        let base = self.files.last().map_or(0, |file| file.base + file.text.len() + 1);
        let id = TagIndex::new(self.files.len());
        self.files.push(SourceFile {
            name,
            text,
            base,
            is_virtual,
        });
        id
    }

    /// The number of files currently loaded.
    pub fn file_count(&self) -> usize {
        self.files.len()
    }

    /// Finds which loaded file a global byte offset (as found in a [`crate::Span`]) falls into.
    /// Offsets past the end of every loaded file resolve to the last file, so an out-of-range or
    /// synthetic (e.g. [`crate::Span::default`]) span still renders against something rather than
    /// panicking. An offset landing exactly in the one-byte gap after a file (e.g. an
    /// end-exclusive span whose `end` is that file's length) resolves to that file rather than the
    /// one following it.
    ///
    /// Panics if no file has been loaded yet.
    pub fn lookup(&self, offset: usize) -> SourceId {
        assert!(!self.files.is_empty(), "SourceMap::lookup on an empty SourceMap");
        match self.files.binary_search_by(|file| file.base.cmp(&offset)) {
            Ok(index) => TagIndex::new(index),
            Err(0) => TagIndex::new(0),
            Err(index) => TagIndex::new((index - 1).min(self.files.len() - 1)),
        }
    }

    /// The full text of the file `id` refers to.
    pub fn text(&self, id: SourceId) -> &str {
        &self.files[id.value()].text
    }

    /// The display name of the file `id` refers to: a real path, or a synthetic name for text
    /// with no file behind it.
    pub fn path(&self, id: SourceId) -> &str {
        &self.files[id.value()].name
    }

    /// Whether `id` was registered via [`SourceMap::add_virtual`] — generated content (e.g. the
    /// system-defined specification) rather than text a user wrote or edited.
    pub fn is_virtual(&self, id: SourceId) -> bool {
        self.files[id.value()].is_virtual
    }

    /// The global offset at which the file `id` refers to starts. A
    /// [`crate::Span`] produced while parsing that file's text alone has
    /// `start`/`end` offset by this amount from what pest reported; subtracting
    /// it back off recovers a span local to that file's own text.
    pub fn base_offset(&self, id: SourceId) -> usize {
        self.files[id.value()].base
    }
}

/// One loaded file: its display name, its text, and the offset at which that text starts within
/// the [`SourceMap`]'s shared, global byte-offset space.
struct SourceFile {
    /// The name shown in rendered diagnostics: a real (relative or absolute) path, or a
    /// synthetic name for text with no file behind it (e.g. `"<builtin>/list.mcrl2"`).
    name: String,

    /// The file's full text.
    text: String,

    /// Offset of this file's text within the shared, global byte-offset space: a [`crate::Span`]
    /// produced while parsing this file's text has `start`/`end` values offset by `base` from
    /// what pest reported.
    base: usize,

    /// Whether this file was registered via [`SourceMap::add_virtual`] rather than loaded from
    /// (or standing in for) real, user-authored text.
    is_virtual: bool,
}

#[cfg(test)]
mod tests {
    use super::SourceMap;

    #[test]
    fn test_single_file_lookup_and_accessors() {
        let mut sources = SourceMap::new();
        let id = sources.add_text("spec.mcrl2", "sort D;");
        assert_eq!(sources.file_count(), 1);
        assert_eq!(sources.text(id), "sort D;");
        assert_eq!(sources.path(id), "spec.mcrl2");
        assert!(!sources.is_virtual(id));
        assert_eq!(sources.lookup(0), id);
        assert_eq!(sources.lookup(3), id);
        // Past the end of the only file still resolves to it.
        assert_eq!(sources.lookup(1000), id);
    }

    #[test]
    fn test_multiple_files_get_disjoint_offsets() {
        let mut sources = SourceMap::new();
        let first = sources.add_text("a.mcrl2", "sort D;");
        let second = sources.add_virtual("<builtin>/list.mcrl2", "sort List;");
        assert_eq!(sources.file_count(), 2);
        assert!(!sources.is_virtual(first));
        assert!(sources.is_virtual(second));
        assert_eq!(sources.text(second), "sort List;");
        assert_eq!(sources.path(second), "<builtin>/list.mcrl2");

        assert_eq!(sources.base_offset(first), 0);
        // One byte further than the naive "first.len()" — the gap between files.
        assert_eq!(sources.base_offset(second), "sort D;".len() + 1);

        assert_eq!(sources.lookup(0), first);
        assert_eq!(sources.lookup("sort D;".len() - 1), first);
        assert_eq!(sources.lookup(sources.base_offset(second)), second);
        assert_eq!(sources.lookup(sources.base_offset(second) + 3), second);
        assert_eq!(sources.lookup(1000), second);
    }

    #[test]
    fn test_offset_one_past_a_file_end_resolves_to_that_file_not_the_next() {
        let mut sources = SourceMap::new();
        let first = sources.add_text("a.mcrl2", "sort D;");
        let second = sources.add_text("b.mcrl2", "sort E;");

        // The end of an end-exclusive span over the whole first file.
        assert_eq!(sources.lookup("sort D;".len()), first);
        assert_eq!(sources.lookup(sources.base_offset(second)), second);
    }

    #[test]
    fn test_empty_file_gets_its_own_unambiguous_offset() {
        let mut sources = SourceMap::new();
        let first = sources.add_text("a.mcrl2", "sort D;");
        let empty = sources.add_text("empty.mcrl2", "");
        let third = sources.add_text("c.mcrl2", "sort F;");

        assert_ne!(sources.base_offset(empty), sources.base_offset(first));
        assert_ne!(sources.base_offset(empty), sources.base_offset(third));
        assert_eq!(sources.lookup(sources.base_offset(empty)), empty);
        // Every offset into the following file must resolve to it, not to the empty file.
        assert_eq!(sources.lookup(sources.base_offset(third)), third);
        assert_eq!(sources.lookup(sources.base_offset(third) + 3), third);
    }

    #[test]
    #[cfg_attr(miri, ignore)] // Miri isolates the file system.
    fn test_load_file_reads_contents_and_path() {
        let path = std::env::temp_dir().join(format!("merc_source_map_test_{}.mcrl2", std::process::id()));
        std::fs::write(&path, "sort D;\n").unwrap();

        let mut sources = SourceMap::new();
        let result = sources.load_file(&path);
        std::fs::remove_file(&path).unwrap();

        let id = result.unwrap();
        assert_eq!(sources.text(id), "sort D;\n");
        assert_eq!(sources.path(id), path.display().to_string());
        assert!(!sources.is_virtual(id));

        assert!(sources.load_file(&path).is_err());
        assert_eq!(sources.file_count(), 1);
    }

    #[test]
    #[should_panic(expected = "empty SourceMap")]
    fn test_lookup_on_empty_source_map_panics() {
        SourceMap::new().lookup(0);
    }
}
