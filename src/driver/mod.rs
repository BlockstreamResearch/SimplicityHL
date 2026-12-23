#![allow(rustdoc::private_intra_doc_links)]
//! The `driver` module is responsible for loading a program from its root file.
//!
//! Our compiler operates in a strict pipeline: `Lexer -> Parser -> Driver -> AST`.
//! The driver parses the root file. Semantic analysis checks the entry point.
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
//! A `use` only names what the tree holds and never loads a file.

#[cfg(test)]
mod version_tests;

use std::collections::HashMap;
use std::sync::Arc;

use crate::error::DiagnosticManager;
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

/// Loads the root file of a crate and builds one `Program` that the semantic analyzer can process.
pub(crate) struct CrateLoader;

impl CrateLoader {
    /// Compile a crate into a single `parse::Program`.
    ///
    /// The returned [`DiagnosticManager`] has its [`SourceMap`] attached and is ready to render.
    ///
    /// # Arguments
    ///
    /// * `root_source` - The root file of the crate.
    /// * `unstable_features` - Feature gates active for this compilation
    ///
    /// # Returns
    ///
    /// * `(Some(program), diagnostics)` if the program can be analyzed.
    ///   `diagnostics` may hold warnings.
    /// * `(None, diagnostics)` if an error was reported.
    pub fn build_program(
        root_source: CanonSourceFile,
        unstable_features: &UnstableFeatures,
    ) -> (Option<parse::Program>, DiagnosticManager) {
        let mut diagnostics = DiagnosticManager::default();
        let program = parse::Program::parse_from_str_with_errors(
            MAIN_MODULE,
            &root_source.content(),
            unstable_features,
            &mut diagnostics,
        );
        diagnostics.with_sources(SourceMap::with_source(root_source));
        (program, diagnostics)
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

        CrateLoader::build_program(root_source, &UnstableFeatures::all())
    }
}
