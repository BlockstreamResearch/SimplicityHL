#![allow(rustdoc::private_intra_doc_links)]
//! The `driver` module is responsible for loading a program from its root file.
//!
//! Our compiler operates in a strict pipeline: `Lexer -> Parser -> Driver -> AST`.
//! The driver parses the root file and every module file it declares. Semantic analysis checks the entry point.
//!
//! # Architecture
//!
//! ## Project Structure & Entry Point
//!
//! SimplicityHL programs begin execution at a single entry point file,
//! which the driver registers internally as the root [`MAIN_MODULE`].
//! This is typically the file passed as the root to the [`CrateLoader::build_program`] function.
//!
//! ## The Crate
//!
//! The entry file is the root of a module tree.
//! A `mod x;` declaration loads the file for module `x`.
//! A `use` only names what the tree holds and never loads a file.

mod module_files;

#[cfg(test)]
mod version_tests;

use std::collections::{HashMap, HashSet};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::error::{Diagnostic, DiagnosticManager, Error};
use crate::parse::{self, ParseFromStrWithErrors};
use crate::source::{CanonPath, CanonSourceFile};
use crate::unstable::UnstableFeatures;

/// The reserved identifier for the program's entry point.
pub(crate) const MAIN_STR: &str = "main";

/// The reserved identifier for the local workspace root.
pub(crate) const CRATE_STR: &str = "crate";

/// The keyword `self`.
pub(crate) const SELF_STR: &str = "self";

/// The keyword `super`.
pub(crate) const SUPER_STR: &str = "super";

/// The file ID of the crate root in the [`SourceMap`].
pub(crate) const MAIN_MODULE: usize = 0;

/// Source files indexed by canonical path and file ID.
#[derive(Debug, Clone)]
pub struct SourceMap {
    /// Each canonical path has one file ID.
    ids: HashMap<CanonPath, usize>,
    /// A span's file ID is an index into this list.
    entries: Vec<CanonSourceFile>,
}

impl SourceMap {
    pub(crate) fn with_source(source: CanonSourceFile) -> Self {
        let mut ids = HashMap::new();

        ids.insert(source.name().clone(), MAIN_MODULE);

        Self {
            ids,
            entries: vec![source],
        }
    }

    /// Register a source file and return its new or existing file ID.
    pub fn insert(&mut self, entry: CanonSourceFile) -> usize {
        if let Some(&id) = self.ids.get(entry.name()) {
            return id;
        }
        let id = self.entries.len();
        self.ids.insert(entry.name().clone(), id);
        self.entries.push(entry);
        debug_assert_eq!(self.ids.len(), self.entries.len());
        id
    }

    /// Number of source files registered in this map.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether no source files are registered in this map.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn id(&self, path: &CanonPath) -> Option<usize> {
        self.ids.get(path).copied()
    }

    pub fn entry(&self, id: usize) -> Option<&CanonSourceFile> {
        self.entries.get(id)
    }

    pub fn content(&self, id: usize) -> Option<Arc<str>> {
        self.entry(id).map(CanonSourceFile::content)
    }

    pub fn path(&self, id: usize) -> Option<&CanonPath> {
        self.entry(id).map(CanonSourceFile::name)
    }

    pub fn iter(&self) -> impl Iterator<Item = (&CanonPath, &usize)> {
        self.ids.iter()
    }
}

/// The result of loading the entry file and its declared modules.
pub(crate) struct LoadedCrate {
    /// A failed module file leaves a partial program that analysis can still check.
    /// Only a failure to parse the entry file leaves no program.
    pub program: Option<parse::Program>,
    pub diagnostics: DiagnosticManager,
    /// Analysis reports duplicate names itself. Flattening needs these errors instead.
    pub skipped_duplicates: Vec<Diagnostic>,
}

pub(crate) struct CrateLoader<'a> {
    sources: SourceMap,
    // The identity of each loaded file, from `file_identity`.
    loaded_files: HashSet<(u64, u64)>,
    // The caller supplies the entry text, so inline modules need no directory.
    // Report a directory error only when a `mod x;` needs to load a file.
    crate_dir: Result<CanonPath, Error>,
    unstable_features: &'a UnstableFeatures,
    diagnostics: DiagnosticManager,
    skipped_duplicates: Vec<Diagnostic>,
    /// Exact directory entries by path relative to the crate directory.
    listings: HashMap<PathBuf, HashSet<OsString>>,
}

impl<'a> CrateLoader<'a> {
    pub fn build_program(
        root_source: CanonSourceFile,
        unstable_features: &'a UnstableFeatures,
    ) -> LoadedCrate {
        let root_path = root_source.name().as_path();
        let crate_dir = match root_path.parent() {
            Some(dir) => CanonPath::canonicalize_io(dir)
                .map_err(|error| module_files::read_failed(dir.to_path_buf(), error)),
            None => Err(Error::ModuleFileReadFailed {
                path: root_path.to_path_buf(),
                reason: "crate root file has no parent directory".into(),
            }),
        };
        let root_identity = module_files::file_identity(root_path).ok().flatten();
        let root_content = root_source.content();
        let mut loader = Self {
            sources: SourceMap::with_source(root_source),
            loaded_files: root_identity.into_iter().collect(),
            crate_dir,
            unstable_features,
            diagnostics: DiagnosticManager::default(),
            skipped_duplicates: Vec::new(),
            listings: HashMap::new(),
        };
        let program = parse::Program::parse_from_str_with_errors(
            MAIN_MODULE,
            &root_content,
            unstable_features,
            &mut loader.diagnostics,
        )
        .map(|program| {
            let items = loader.load_module_files(program.items(), Path::new(""));
            parse::Program::new(items, *program.as_ref())
        });
        loader.diagnostics.with_sources(loader.sources);
        LoadedCrate {
            program,
            diagnostics: loader.diagnostics,
            skipped_duplicates: loader.skipped_duplicates,
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::test_utils::{canon, TempWorkspace};

    /// Write `files` below a temporary directory and build the crate whose root is its `main.simf`,
    /// with every unstable feature enabled.
    ///
    /// The list must include `"main.simf"`.
    pub(crate) fn build_crate(
        files: &[(&str, &str)],
    ) -> (Option<parse::Program>, DiagnosticManager) {
        let ws = TempWorkspace::new("crate");

        let mut root_source = None;
        for (path, content) in files {
            let created = canon(&ws.create_file(&format!("workspace/{path}"), content));
            if *path == "main.simf" {
                root_source = Some(CanonSourceFile::new(created, Arc::from(*content)));
            }
        }
        let root_source = root_source.expect("main.simf must be defined in file list");

        let loaded = CrateLoader::build_program(root_source, &UnstableFeatures::all());
        (loaded.program, loaded.diagnostics)
    }
}
