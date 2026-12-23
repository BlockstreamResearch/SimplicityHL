//! Binds the names that `use` declarations import.
//!
//! An import waits for the name it needs, and binding that name wakes it up.
//! A name is bound at most once, so this takes time linear in the path segments and imported items.

use std::collections::{HashMap, VecDeque};

use crate::driver::MAIN_STR;
use crate::error::{Diagnostic, Error};
use crate::parse::{self, PathRoot, UseItems, Visibility};
use crate::str::{ModuleName, SymbolName};

use super::modules::{Binding, BindingOrigin, Def, ModuleId, ModuleTree, Namespace, Slot};
use super::unresolved;

/// The progress of one `use` declaration.
pub(super) struct UseEntry<'a> {
    pub(super) importer: ModuleId,
    pub(super) decl: &'a parse::UseDecl,
    pub(super) path: PathState,
    pub(super) items: Vec<ImportItem<'a>>,
}

pub(super) enum PathState {
    /// The path needs the name of `segment` to be bound in `current`.
    Walking {
        current: ModuleId,
        segment: usize,
    },
    Resolved(ModuleId),
    /// The path crosses a private module of this name.
    Private(ModuleName),
    Invalid(Error),
}

/// One imported name, `source` or `source as local`.
pub(super) struct ImportItem<'a> {
    pub(super) source: &'a SymbolName,
    pub(super) local: &'a SymbolName,
    pub(super) status: ItemStatus,
}

/// The progress of an imported name in both namespaces together.
pub(super) enum ItemStatus {
    /// The target does not bind the name yet.
    Pending,
    /// Every binding found so far is denied by privacy.
    Denied(Error),
    /// At least one namespace was importable, even if the local name was already taken.
    Bound,
    /// `use f as main` never binds a name.
    AliasesMain,
}

/// The position of an imported name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct ImportId {
    pub(super) use_index: usize,
    pub(super) item_index: usize,
}

pub(super) fn resolve_root(
    tree: &ModuleTree,
    importer: ModuleId,
    root: &PathRoot,
) -> Result<ModuleId, Error> {
    match root {
        PathRoot::Crate => Ok(ModuleId::ROOT),
        PathRoot::Current => Ok(importer),
        PathRoot::Super(levels) => (0..levels.get())
            .try_fold(importer, |module, _| tree.parent(module))
            .ok_or(Error::SuperAboveCrateRoot),
        PathRoot::Other(_) => Err(Error::MissingCrateKeyword),
    }
}

impl<'a> UseEntry<'a> {
    fn new(tree: &ModuleTree, importer: ModuleId, decl: &'a parse::UseDecl) -> Self {
        let path = match resolve_root(tree, importer, decl.path().root()) {
            Ok(current) => PathState::Walking {
                current,
                segment: 0,
            },
            Err(error) => PathState::Invalid(error),
        };
        let items = match decl.items() {
            UseItems::Single(item) => std::slice::from_ref(item),
            UseItems::List(items) => items,
        };
        let items = items
            .iter()
            .map(|(source, alias)| ImportItem {
                source,
                local: alias.as_ref().unwrap_or(source),
                status: match alias {
                    Some(alias) if alias.as_str() == MAIN_STR => ItemStatus::AliasesMain,
                    _ => ItemStatus::Pending,
                },
            })
            .collect();

        Self {
            importer,
            decl,
            path,
            items,
        }
    }

    pub(super) fn is_bound(&self) -> bool {
        let mut items = self.items.iter();
        matches!(self.path, PathState::Resolved(_))
            && items.all(|item| matches!(item.status, ItemStatus::Bound))
    }

    /// The items that bind a name if they resolve, with their index in the `use` list.
    pub(super) fn named_items(&self) -> impl Iterator<Item = (usize, &ImportItem<'a>)> {
        let items = self.items.iter().enumerate();
        items.filter(|(_, item)| !matches!(item.status, ItemStatus::AliasesMain))
    }

    /// The name that path segment `segment` looks up in `module`.
    pub(super) fn segment_slot(&self, module: ModuleId, segment: usize) -> Slot<'a> {
        Slot {
            module,
            namespace: Namespace::Type,
            name: self.decl.path().segments()[segment].as_inner(),
        }
    }

    /// The name that `item` binds in the importing module.
    pub(super) fn local_slot(&self, item: &ImportItem<'a>, namespace: Namespace) -> Slot<'a> {
        Slot {
            module: self.importer,
            namespace,
            name: item.local.as_inner(),
        }
    }
}

impl<'a> ImportItem<'a> {
    /// The name that this item looks up in the module that the path leads to.
    pub(super) fn source_slot(&self, target: ModuleId, namespace: Namespace) -> Slot<'a> {
        Slot {
            module: target,
            namespace,
            name: self.source.as_inner(),
        }
    }
}

/// Resolve every `use`, and report the ones that cannot be resolved.
pub(super) fn resolve(
    tree: ModuleTree,
    uses: Vec<(ModuleId, &parse::UseDecl)>,
) -> (ModuleTree, Vec<Diagnostic>) {
    let mut resolver = ImportResolver::new(tree, uses);
    resolver.run();
    let ImportResolver { mut tree, uses, .. } = resolver;

    let report = unresolved::explain(&tree, &uses);
    let mut errors = tree.duplicate_errors();
    for (decl, error) in report.errors {
        errors.push(error.with_span(*decl.span()));
    }
    for slot in report.failed {
        tree.mark_failed(slot);
    }
    for (slot, def) in report.denied {
        tree.bind_recovered(slot, def);
    }
    (tree, errors)
}

/// A step that waits for a name to be bound.
#[derive(Clone, Copy)]
enum Waiter {
    Path { use_index: usize },
    Item(ImportId, Namespace),
}

struct ImportResolver<'a> {
    tree: ModuleTree,
    uses: Vec<UseEntry<'a>>,
    waiters: HashMap<Slot<'a>, Vec<Waiter>>,
    ready: VecDeque<Waiter>,
}

impl<'a> ImportResolver<'a> {
    fn new(tree: ModuleTree, uses: Vec<(ModuleId, &'a parse::UseDecl)>) -> Self {
        let uses = uses
            .into_iter()
            .map(|(importer, decl)| UseEntry::new(&tree, importer, decl))
            .collect();
        Self {
            tree,
            uses,
            waiters: HashMap::new(),
            ready: VecDeque::new(),
        }
    }

    fn run(&mut self) {
        for use_index in 0..self.uses.len() {
            self.walk_path(use_index);
        }
        while let Some(waiter) = self.ready.pop_front() {
            match waiter {
                Waiter::Path { use_index } => self.walk_path(use_index),
                Waiter::Item(id, namespace) => self.import_item(id, namespace),
            }
        }
    }

    fn wait(&mut self, slot: Slot<'a>, waiter: Waiter) {
        self.waiters.entry(slot).or_default().push(waiter);
    }

    /// Follow the path until it ends, fails, or needs a name that is not bound yet.
    fn walk_path(&mut self, use_index: usize) {
        while let PathState::Walking { current, segment } = self.uses[use_index].path {
            let entry = &self.uses[use_index];
            let Some(ident) = entry.decl.path().segments().get(segment) else {
                self.uses[use_index].path = PathState::Resolved(current);
                return self.import_items(use_index);
            };

            let slot = entry.segment_slot(current, segment);
            let Some(binding) = self.tree.binding(slot) else {
                return self.wait(slot, Waiter::Path { use_index });
            };

            let name = ModuleName::from_ident(ident);
            self.uses[use_index].path = match binding.def {
                Def::Module(next) if self.tree.can_access(entry.importer, current, binding) => {
                    PathState::Walking {
                        current: next,
                        segment: segment + 1,
                    }
                }
                Def::Module(_) => PathState::Private(name),
                // The first binding of a name stays, so a type never turns into a module.
                Def::Type(_) | Def::Function(_) => PathState::Invalid(Error::NotAModule { name }),
            };
        }
    }

    fn import_items(&mut self, use_index: usize) {
        for item_index in 0..self.uses[use_index].items.len() {
            let id = ImportId {
                use_index,
                item_index,
            };
            for namespace in Namespace::ALL {
                self.import_item(id, namespace);
            }
        }
    }

    /// Import one name in one namespace, or wait until the target binds it.
    fn import_item(&mut self, id: ImportId, namespace: Namespace) {
        let entry = &self.uses[id.use_index];
        let item = &entry.items[id.item_index];
        let PathState::Resolved(target) = entry.path else {
            return;
        };
        if matches!(item.status, ItemStatus::AliasesMain) {
            return;
        }

        let source = item.source_slot(target, namespace);
        let Some(binding) = self.tree.binding(source) else {
            return self.wait(source, Waiter::Item(id, namespace));
        };
        let visibility = *entry.decl.visibility();
        if !self.tree.can_access(entry.importer, target, binding) {
            let name = item.source.to_string();
            return self.deny(id, Error::PrivateItem { name });
        }
        if (binding.visibility, visibility) == (Visibility::Private, Visibility::Public) {
            let name = item.source.to_string();
            return self.deny(id, Error::PrivateItemReexported { name });
        }

        let local = entry.local_slot(item, namespace);
        let imported = Binding {
            def: binding.def,
            visibility,
            origin: BindingOrigin::Import {
                span: *entry.decl.span(),
                index: id.item_index,
            },
        };
        self.uses[id.use_index].items[id.item_index].status = ItemStatus::Bound;
        if self.tree.bind(local.module, local.name, imported) {
            let waiters = self.waiters.remove(&local).unwrap_or_default();
            self.ready.extend(waiters);
        }
    }

    /// Keep the first error, unless the other namespace was importable.
    fn deny(&mut self, id: ImportId, error: Error) {
        let status = &mut self.uses[id.use_index].items[id.item_index].status;
        if matches!(status, ItemStatus::Pending) {
            *status = ItemStatus::Denied(error);
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::ast::ElementsJetHinter;
    use crate::parse::ParseFromStr;
    use crate::{TemplateAst, UnstableFeatures};

    use super::super::modules::Collected;
    use super::*;

    fn resolve_source(src: &str) -> (ModuleTree, Vec<Diagnostic>) {
        let program = parse::Program::parse_from_str(src).expect("source should parse");
        let collected = Collected::new(&program);
        resolve(collected.tree, collected.uses)
    }

    fn def(tree: &ModuleTree, module: ModuleId, namespace: Namespace, name: &str) -> Option<Def> {
        let slot = Slot {
            module,
            namespace,
            name: &name.into(),
        };
        tree.binding(slot).map(|binding| binding.def)
    }

    fn child_module(tree: &ModuleTree, parent: ModuleId, name: &str) -> ModuleId {
        match def(tree, parent, Namespace::Type, name) {
            Some(Def::Module(id)) => id,
            other => panic!("expected module `{name}`, found {other:?}"),
        }
    }

    #[test]
    fn e2e_resolves_forward_reexports_and_module_alias() {
        let source = "
            use crate::api::Word;
            use crate::api::helper;

            mod api {
                pub use crate::internal::Word;
                pub use crate::util::helper;
            }

            pub use crate::internal as util;

            pub mod internal {
                pub type Word = u32;
                pub fn helper(x: Word) -> Word { x }
            }

            fn main() {
                let x: Word = helper(1);
            }
        ";

        TemplateAst::new_with_unstable(
            source,
            &UnstableFeatures::all(),
            Box::new(ElementsJetHinter::new()),
        )
        .expect("forward re-exports and module alias should resolve and analyze");
    }

    #[test]
    fn resolves_private_ancestor_path_and_mixed_namespaces() {
        let (tree, errors) = resolve_source(
            "
            mod outer {
                mod secret {
                    type x = u32;
                    pub fn x() {}
                    pub type y = u8;
                    fn y() {}
                    pub fn z() {}
                }
                mod child {
                    use crate::outer::secret::{x, y, z as w};
                    use crate::a::both;
                }
            }
            mod a {
                pub type both = u32;
                pub use crate::b::both;
            }
            mod b {
                pub fn both() {}
            }
            ",
        );

        assert!(errors.is_empty(), "unexpected errors: {errors:?}");
        let outer = child_module(&tree, ModuleId::ROOT, "outer");
        let child = child_module(&tree, outer, "child");

        assert!(def(&tree, child, Namespace::Type, "x").is_none());
        assert!(def(&tree, child, Namespace::Function, "x").is_some());
        assert!(def(&tree, child, Namespace::Type, "y").is_some());
        assert!(def(&tree, child, Namespace::Function, "y").is_none());
        assert!(def(&tree, child, Namespace::Function, "w").is_some());
        assert!(def(&tree, child, Namespace::Type, "both").is_some());
        assert!(def(&tree, child, Namespace::Function, "both").is_some());
    }

    #[test]
    fn reports_all_path_failures() {
        let (_, errors) = resolve_source(
            "
            type NotMod = u32;
            mod outer { mod hidden { pub fn f() {} } }

            use no_crate::x;
            use crate::missing_mod::x;
            use crate::NotMod::x;
            use crate::outer::hidden::f;
            ",
        );

        let variants: Vec<_> = errors.iter().map(Diagnostic::error).collect();
        assert_eq!(variants.len(), 4, "unexpected errors: {errors:?}");
        assert!(matches!(variants[0], Error::MissingCrateKeyword));
        assert!(
            matches!(variants[1], Error::ModuleNotFound { name } if name.as_str() == "missing_mod")
        );
        assert!(matches!(variants[2], Error::NotAModule { name } if name.as_str() == "NotMod"));
        assert!(
            matches!(variants[3], Error::ModuleIsPrivate { name } if name.as_str() == "hidden")
        );
    }

    #[test]
    fn reports_all_item_failures_and_terminates_on_cycles() {
        let (_, errors) = resolve_source(
            "
            mod m {
                pub fn ok() {}
                type hidden = u32;
                fn hidden() {}
            }
            mod a { pub use crate::b::cyc; }
            mod b { pub use crate::a::cyc; }

            use crate::m::ok as main;
            use crate::m::hidden;
            use crate::m::missing;
            use crate::no_such_mod::ok as main;
            ",
        );

        let variants: Vec<_> = errors.iter().map(Diagnostic::error).collect();
        assert_eq!(variants.len(), 5, "unexpected errors: {errors:?}");
        assert!(matches!(
            variants[0],
            Error::ImportCycle { names }
                if names == &["crate::b::cyc", "crate::a::cyc", "crate::b::cyc"]
        ));
        assert!(matches!(variants[1], Error::MainCannotBeAlias));
        assert!(matches!(variants[2], Error::PrivateItem { name } if name == "hidden"));
        assert!(matches!(variants[3], Error::UnresolvedItem { name } if name == "missing"));
        assert!(
            matches!(variants[4], Error::ModuleNotFound { name } if name.as_str() == "no_such_mod")
        );
    }

    #[test]
    fn duplicate_import_reports_collision_without_unresolved_error() {
        let (tree, errors) = resolve_source(
            "
            mod a { pub fn f() {} }
            mod b { pub fn f() {} }
            use crate::a::f;
            use crate::b::f;
            ",
        );

        assert_eq!(errors.len(), 1, "unexpected errors: {errors:?}");
        assert!(matches!(errors[0].error(), Error::RedefinedItem { name } if name == "f"));

        let a = child_module(&tree, ModuleId::ROOT, "a");
        let first = def(&tree, a, Namespace::Function, "f");
        assert!(first.is_some());
        assert_eq!(def(&tree, ModuleId::ROOT, Namespace::Function, "f"), first);
    }
}
