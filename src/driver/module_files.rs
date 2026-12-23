//! A `mod x;` declaration loads either `x.simf` or `x/mod.simf`.
//! Each path component must match the spelling on disk.
//! Each file must stay inside the crate directory and can be loaded only once.

use std::collections::HashSet;
use std::ffi::OsString;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use super::CrateLoader;
use crate::error::{DiagnosticManager, Error};
use crate::parse::{self, ModuleBody, ParseFromStrWithErrors};
use crate::source::{CanonPath, CanonSourceFile};
use crate::str::ModuleName;

impl CrateLoader<'_> {
    /// Replace each file declaration with its body in declaration order.
    pub(super) fn load_module_files(
        &mut self,
        items: &[parse::Item],
        relative_dir: &Path,
    ) -> Vec<parse::Item> {
        let mut declared = HashSet::new();
        items
            .iter()
            .map(|item| {
                let parse::Item::Module(module) = item else {
                    return item.clone();
                };
                let first = declared.insert(module.name());
                let child_dir = relative_dir.join(module.name().as_str());
                let body = match module.body() {
                    ModuleBody::Inline(items) => {
                        ModuleBody::Inline(self.load_module_files(items, &child_dir).into())
                    }
                    ModuleBody::File if first => {
                        self.load_module_file(module, relative_dir, &child_dir)
                    }
                    ModuleBody::File => {
                        let error = Error::ModuleRedefined {
                            name: module.name().shallow_clone(),
                        };
                        self.skipped_duplicates
                            .push(error.with_span(*module.span()));
                        ModuleBody::Failed
                    }
                    ModuleBody::Failed => ModuleBody::Failed,
                };
                parse::Item::Module(module.with_body(body))
            })
            .collect()
    }

    fn load_module_file(
        &mut self,
        module: &parse::Module,
        relative_dir: &Path,
        child_dir: &Path,
    ) -> ModuleBody {
        let (file_id, content) = match self.read_module(module.name(), relative_dir) {
            Ok(file) => file,
            Err(error) => {
                self.diagnostics.push(error.with_span(*module.span()));
                return ModuleBody::Failed;
            }
        };
        let Some(program) = parse::Program::parse_from_str_with_errors(
            file_id,
            &content,
            self.unstable_features,
            &mut self.diagnostics,
        ) else {
            return ModuleBody::Failed;
        };
        forbid_enum_declarations(&program, &mut self.diagnostics);
        ModuleBody::Inline(self.load_module_files(program.items(), child_dir).into())
    }

    /// Find the one file that matches the declaration and the exact case on disk.
    fn locate_module(
        &mut self,
        root: &Path,
        name: &ModuleName,
        relative_dir: &Path,
    ) -> Result<PathBuf, Error> {
        let (file, mod_file) = module_paths(relative_dir, name);
        match (
            self.exact_file(root, &file)?,
            self.exact_file(root, &mod_file)?,
        ) {
            (Some(path), None) | (None, Some(path)) => Ok(path),
            (Some(file), Some(mod_file)) => Err(Error::ModuleFileAmbiguous {
                name: name.shallow_clone(),
                file,
                mod_file,
            }),
            (None, None) => Err(not_found(root, relative_dir, name)),
        }
    }

    /// Check containment and file identity before reading and registering the file.
    fn read_module(
        &mut self,
        name: &ModuleName,
        relative_dir: &Path,
    ) -> Result<(usize, Arc<str>), Error> {
        let crate_dir = self.crate_dir.clone()?;
        let root = crate_dir.as_path();
        let path = self.locate_module(root, name, relative_dir)?;
        let read_error = |error: io::Error| match error.kind() {
            io::ErrorKind::NotFound => not_found(root, relative_dir, name),
            _ => read_failed(path.clone(), error),
        };

        let canonical = CanonPath::canonicalize_io(&path).map_err(&read_error)?;
        if !canonical.starts_with(&crate_dir) {
            return Err(Error::ModuleFileOutsideCrate {
                path,
                crate_dir: root.to_path_buf(),
            });
        }
        if self.sources.id(&canonical).is_some() {
            return Err(Error::ModuleFileLoadedTwice { path });
        }
        let identity = file_identity(canonical.as_path()).map_err(&read_error)?;
        if identity.is_some_and(|key| self.loaded_files.contains(&key)) {
            return Err(Error::ModuleFileLoadedTwice { path });
        }
        let content: Arc<str> = std::fs::read_to_string(canonical.as_path())
            .map_err(read_error)?
            .into();
        self.loaded_files.extend(identity);
        let source = CanonSourceFile::new(canonical, Arc::clone(&content));
        Ok((self.sources.insert(source), content))
    }

    fn exact_file(&mut self, root: &Path, relative_path: &Path) -> Result<Option<PathBuf>, Error> {
        if !self.has_entry(root, relative_path)? {
            return Ok(None);
        }
        let path = root.join(relative_path);
        match std::fs::metadata(&path) {
            Ok(meta) => Ok(meta.is_file().then_some(path)),
            Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(err) => Err(read_failed(path, err)),
        }
    }

    /// A cached listing also proves that its directory and all ancestors matched exactly.
    /// Walk back only to the nearest cached parent, and only when loading a file.
    fn has_entry(&mut self, root: &Path, relative_path: &Path) -> Result<bool, Error> {
        let Some((parent, name)) = relative_path.parent().zip(relative_path.file_name()) else {
            return Ok(true); // The empty relative path is the crate directory.
        };
        if let Some(entries) = self.listings.get(parent) {
            return Ok(entries.contains(name));
        }
        if !self.has_entry(root, parent)? {
            return Ok(false);
        }
        let dir = root.join(parent);
        match std::fs::metadata(&dir) {
            Ok(meta) if !meta.is_dir() => return Ok(false),
            Ok(_) => {}
            Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(false),
            Err(err) => return Err(read_failed(dir, err)),
        }
        let entries: HashSet<OsString> = std::fs::read_dir(&dir)
            .and_then(|entries| entries.map(|entry| Ok(entry?.file_name())).collect())
            .map_err(|err| read_failed(dir, err))?;
        let found = entries.contains(name);
        self.listings.insert(parent.to_path_buf(), entries);
        Ok(found)
    }
}

fn module_paths(dir: &Path, name: &ModuleName) -> (PathBuf, PathBuf) {
    (
        dir.join(format!("{name}.simf")),
        dir.join(name.as_str()).join("mod.simf"),
    )
}

fn not_found(root: &Path, relative_dir: &Path, name: &ModuleName) -> Error {
    let (file, mod_file) = module_paths(&root.join(relative_dir), name);
    Error::ModuleFileNotFound {
        name: name.shallow_clone(),
        file,
        mod_file,
    }
}

pub(super) fn read_failed(path: PathBuf, error: io::Error) -> Error {
    Error::ModuleFileReadFailed {
        path,
        reason: error.to_string(),
    }
}

/// Unix device and inode numbers identify hard links to the same file.
#[cfg(unix)]
pub(super) fn file_identity(path: &Path) -> io::Result<Option<(u64, u64)>> {
    use std::os::unix::fs::MetadataExt;
    let metadata = std::fs::metadata(path)?;
    Ok(Some((metadata.dev(), metadata.ino())))
}

// Rust 1.79 has no stable Windows file identity API, so non-Unix targets rely on canonical paths.
#[cfg(not(unix))]
#[allow(clippy::unnecessary_wraps)]
pub(super) fn file_identity(_path: &Path) -> io::Result<Option<(u64, u64)>> {
    Ok(None)
}

fn forbid_enum_declarations(program: &parse::Program, diagnostics: &mut DiagnosticManager) {
    for item in program.items() {
        if let parse::Item::EnumDeclaration(decl) = item {
            let msg = format!(
                "enum `{}` is declared in a module file; enums may only be \
                 declared at the top level of the crate root file",
                decl.name()
            );
            diagnostics.push(Error::Grammar { msg }.with_span(*decl.as_ref()));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{ElementsJetHinter, Program};
    use crate::error::Location;
    use crate::parse::ParseFromStr;
    use crate::test_utils::{canon, TempWorkspace};
    use crate::unstable::UnstableFeatures;

    const PUBLIC_FUNCTION: &str = "pub fn f() {}";

    fn workspace(main: &str, files: &[(&str, &str)]) -> TempWorkspace {
        let workspace = TempWorkspace::new("module_files");
        workspace.create_file("workspace/main.simf", main);
        for (path, content) in files {
            workspace.create_file(&format!("workspace/{path}"), content);
        }
        workspace
    }

    fn analyze(workspace: &TempWorkspace) -> (Option<String>, DiagnosticManager) {
        let main = workspace.create_dir("workspace").join("main.simf");
        let content = std::fs::read_to_string(&main).unwrap();
        let source = CanonSourceFile::new(canon(&main), content.into());
        let loaded = CrateLoader::build_program(source, &UnstableFeatures::all());
        let mut diagnostics = loaded.diagnostics;
        let text = loaded.program.map(|program| {
            let _ = Program::analyze(&program, Box::new(ElementsJetHinter), &mut diagnostics);
            program.to_string()
        });
        (text, diagnostics)
    }

    #[track_caller]
    fn check_errors(diagnostics: &DiagnosticManager, expected: &[&str]) {
        let messages: Vec<_> = diagnostics
            .presentation_order()
            .into_iter()
            .map(|diagnostic| diagnostic.to_string().replace('\\', "/"))
            .collect();
        assert_eq!(messages.len(), expected.len(), "got {messages:?}");
        for (message, part) in messages.iter().zip(expected) {
            assert!(message.contains(part), "expected `{part}` in `{message}`");
        }
    }

    #[track_caller]
    fn check_only(diagnostics: &DiagnosticManager, span_text: &str, parts: &[&str]) {
        let [diagnostic] = diagnostics.diagnostics() else {
            panic!("expected 1 error:\n{diagnostics}")
        };
        let Location::Code(span) = diagnostic.location() else {
            panic!("expected code span")
        };
        let source = diagnostics
            .sources()
            .unwrap()
            .content(span.file_id)
            .unwrap();
        assert_eq!(span.to_slice(&source).unwrap(), span_text);
        let message = diagnostic.to_string().replace('\\', "/");
        assert!(
            parts.iter().all(|part| message.contains(part)),
            "got `{message}`"
        );
    }

    #[test]
    fn layout_and_exact_case_matching() {
        let expected = parse::Program::parse_from_str(
            "mod x { pub mod y { pub fn fy() {} } pub fn fx() {} } \
             pub mod n { mod z { fn fz() {} } } mod leaf { pub fn ok() {} } fn main() {}",
        )
        .unwrap()
        .to_string();
        let main = "mod x; pub mod n { mod z; } mod leaf { pub fn ok() {} } fn main() {}";
        for (parent_path, child_path) in [
            ("x.simf", "x/y.simf"),
            ("x.simf", "x/y/mod.simf"),
            ("x/mod.simf", "x/y.simf"),
            ("x/mod.simf", "x/y/mod.simf"),
        ] {
            let files = [
                (parent_path, "pub mod y; pub fn fx() {}"),
                (child_path, "pub fn fy() {}"),
                ("n/z.simf", "fn fz() {}"),
            ];
            let (program, diagnostics) = analyze(&workspace(main, &files));
            assert!(!diagnostics.has_errors(), "{diagnostics}");
            assert_eq!(program.unwrap(), expected);
            assert_eq!(diagnostics.sources().unwrap().len(), 4);
        }

        for (declaration, file) in [
            ("mod Utils;", "utils.simf"),
            ("mod utils;", "Utils.simf"),
            ("mod Utils;", "utils/mod.simf"),
            ("mod utils;", "utils/Mod.simf"),
        ] {
            let main = format!("{declaration} fn main() {{}}");
            let (_, diagnostics) = analyze(&workspace(&main, &[(file, PUBLIC_FUNCTION)]));
            check_only(&diagnostics, declaration, &["not found"]);
            assert_eq!(diagnostics.sources().unwrap().len(), 1);
        }

        for (declaration, main, path) in [
            ("pub mod x;", "mod a; fn main() {}", "A/x.simf"),
            (
                "mod inner;",
                "mod Outer { mod inner; } fn main() {}",
                "outer/inner.simf",
            ),
            (
                "mod c;",
                "mod a { mod b { mod c; } } fn main() {}",
                "a/B/c/mod.simf",
            ),
        ] {
            let files = [("a.simf", "pub mod x;"), (path, PUBLIC_FUNCTION)];
            let (_, diagnostics) = analyze(&workspace(main, &files));
            check_only(&diagnostics, declaration, &["not found"]);
        }

        let main = "mod utils; use crate::utils::right; fn main() { right() }";
        let files = [
            ("Utils.simf", PUBLIC_FUNCTION),
            ("utils/mod.simf", "pub fn right() {}"),
        ];
        let (_, diagnostics) = analyze(&workspace(main, &files));
        assert!(!diagnostics.has_errors(), "{diagnostics}");
        assert_eq!(diagnostics.sources().unwrap().len(), 2);
    }

    #[test]
    fn forbidden_enum_does_not_hide_other_module_errors() {
        let child = "enum E { A, B } mod missing; fn broken() { undefined(); }";
        let (_, diagnostics) = analyze(&workspace(
            "mod child; fn main() {}",
            &[("child.simf", child)],
        ));
        check_errors(
            &diagnostics,
            &[
                "enum `E` is declared in a module file",
                "File for module `missing` not found",
                "Function `undefined` was called but not defined",
            ],
        );
    }

    #[test]
    fn missing_ambiguous_and_read_errors() {
        let file = "workspace/math.simf";
        let mod_file = "workspace/math/mod.simf";
        let (_, diagnostics) = analyze(&workspace("mod math;\nfn main() {}", &[]));
        check_only(
            &diagnostics,
            "mod math;",
            &["`math` not found", file, mod_file],
        );

        let both = [
            ("math.simf", PUBLIC_FUNCTION),
            ("math/mod.simf", PUBLIC_FUNCTION),
        ];
        let (_, diagnostics) = analyze(&workspace("mod math;\nfn main() {}", &both));
        check_only(
            &diagnostics,
            "mod math;",
            &["`math` has two files", file, mod_file],
        );

        let main = "mod x; use crate::x::f; use crate::x::inner::{g, T}; \
                    fn main() { f(); g(); let _: T = 1; let _: bool = 2; }";
        let (_, diagnostics) = analyze(&workspace(main, &[]));
        check_errors(&diagnostics, &["`x` not found", "type `bool`"]);

        let main = "mod a; use crate::a::f; fn main() { f(); let _: bool = 2; }";
        let invalid_utf8 = workspace(main, &[]);
        std::fs::write(
            invalid_utf8.create_dir("workspace").join("a.simf"),
            [0xff, 0xfe],
        )
        .unwrap();
        let (_, diagnostics) = analyze(&invalid_utf8);
        check_errors(&diagnostics, &["workspace/a.simf", "type `bool`"]);

        let files = [("a.simf", "pub fn f() {}\nenum Side { Left, Right, }")];
        let (_, diagnostics) =
            analyze(&workspace("enum Root { A, }\nmod a;\nfn main() {}", &files));
        check_only(
            &diagnostics,
            "enum Side { Left, Right, }",
            &["crate root file"],
        );

        let (_, diagnostics) = analyze(&workspace("fn main() {}", &[("ignored.simf", "bad {{{")]));
        assert!(!diagnostics.has_errors(), "{diagnostics}");
        assert_eq!(diagnostics.sources().unwrap().len(), 1);

        let files = [("a.simf", "pub fn f( {}"), ("c.simf", "mod d;")];
        let (_, diagnostics) = analyze(&workspace("mod a; mod b; mod c; fn main() {}", &files));
        let output = diagnostics.render_to_string();
        assert!(
            output.contains("a.simf")
                && output.contains("`b` not found")
                && output.contains("`d` not found")
        );
    }

    #[test]
    fn flatten_rejects_missing_crate_directory() {
        let project = workspace("mod a; fn main() {}", &[]);
        let main = project.create_dir("workspace").join("main.simf");
        let path = canon(&main);
        std::fs::remove_dir_all(main.parent().unwrap()).unwrap();
        let source = CanonSourceFile::new(path, "mod a; fn main() {}".into());
        let errors = crate::TemplateAst::flatten(source, &UnstableFeatures::all()).unwrap_err();
        check_errors(&errors, &["Failed to read"]);
    }

    #[test]
    fn duplicate_files_and_module_declarations() {
        let main = "mod main; use crate::main::f; fn main() { f(); let _: bool = 2; }";
        let (_, diagnostics) = analyze(&workspace(main, &[]));
        check_errors(&diagnostics, &["loaded only once", "type `bool`"]);

        for main in [
            "mod a; mod a; fn main() {}",
            "mod a {} mod a; fn main() {}",
            "mod a; mod a {} fn main() {}",
            "mod m { mod a; mod a; } fn main() {}",
        ] {
            let files = [("a.simf", PUBLIC_FUNCTION), ("m/a.simf", PUBLIC_FUNCTION)];
            let (_, diagnostics) = analyze(&workspace(main, &files));
            check_errors(&diagnostics, &["Module `a` was defined multiple times"]);
        }
        let (_, diagnostics) = analyze(&workspace(
            "type a = u8; mod a {} mod a; fn main() {}",
            &[("a.simf", PUBLIC_FUNCTION)],
        ));
        check_errors(
            &diagnostics,
            &[
                "Item `a` was defined multiple times",
                "Item `a` was defined multiple times",
            ],
        );
    }

    #[test]
    #[cfg(unix)]
    fn links_and_directory_permissions() {
        use std::os::unix::fs::{symlink, PermissionsExt};

        // An inline module needs its directory only when it declares a file.
        let inline = workspace("mod a { mod b {} } fn main() {}", &[]);
        symlink("a", inline.create_dir("workspace").join("a")).unwrap();
        assert!(!analyze(&inline).1.has_errors());
        inline.create_file("workspace/main.simf", "mod a { mod b; } fn main() {}");
        check_only(
            &analyze(&inline).1,
            "mod b;",
            &["Failed to read", "workspace/a"],
        );

        let project = workspace("mod a;\nfn main() {}", &[]);
        let outside = project.create_dir("outside").join("a.simf");
        std::fs::write(&outside, [0xff, 0xfe]).unwrap();
        symlink(&outside, project.create_dir("workspace").join("a.simf")).unwrap();
        let (_, diagnostics) = analyze(&project);
        check_only(
            &diagnostics,
            "mod a;",
            &["outside the crate", "workspace/a.simf"],
        );

        for (hard_link, main, target, link) in [
            (false, "mod a;\nmod b;\nfn main() {}", "a.simf", "b.simf"),
            (true, "mod a; mod b; fn main() {}", "a.simf", "b.simf"),
            (true, "mod alias; fn main() {}", "main.simf", "alias.simf"),
        ] {
            let project = workspace(main, &[("a.simf", PUBLIC_FUNCTION)]);
            let directory = project.create_dir("workspace");
            let target_path = directory.join(target);
            let link_path = directory.join(link);
            if hard_link {
                std::fs::hard_link(target_path, link_path).unwrap();
            } else {
                symlink(target_path, link_path).unwrap();
            }
            let declaration = format!("mod {};", link.strip_suffix(".simf").unwrap());
            let (_, diagnostics) = analyze(&project);
            let path = format!("workspace/{link}");
            check_only(&diagnostics, &declaration, &["loaded only once", &path]);
        }

        let files = [("a.simf", PUBLIC_FUNCTION), ("a/mod.simf", PUBLIC_FUNCTION)];
        let project = workspace("mod a; fn main() {}", &files);
        let blocked = project.create_dir("workspace/a");
        let mode = std::fs::Permissions::from_mode;
        std::fs::set_permissions(&blocked, mode(0o000)).unwrap();
        let (_, diagnostics) = analyze(&project);
        let unreadable = std::fs::read_dir(&blocked).is_err();
        std::fs::set_permissions(&blocked, mode(0o755)).unwrap();
        if unreadable {
            check_only(&diagnostics, "mod a;", &["Failed to read", "workspace/a"]);
        }
    }

    #[test]
    #[cfg(unix)]
    fn failed_reads_do_not_reserve_file_identity() {
        let project = workspace("mod a; mod b; fn main() {}", &[]);
        let directory = project.create_dir("workspace");
        let path = directory.join("a.simf");
        std::fs::write(&path, [0xff, 0xfe]).unwrap();
        std::fs::hard_link(&path, directory.join("b.simf")).unwrap();

        let (_, diagnostics) = analyze(&project);
        check_errors(&diagnostics, &["workspace/a.simf", "workspace/b.simf"]);
        for diagnostic in diagnostics.diagnostics() {
            assert!(matches!(
                diagnostic.error(),
                Error::ModuleFileReadFailed { .. }
            ));
        }
        assert_eq!(diagnostics.sources().unwrap().len(), 1);
    }
}
