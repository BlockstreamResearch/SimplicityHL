//! Slot-driven fixed-point resolution of `use` declarations.
//!
//! Every binding slot `(module, namespace, name)` transitions from unbound to bound at most once
//! (first binding wins, collisions are recorded as duplicates).
//!
//! Resolution runs in linear time (`O(path_segments + imported_items)`).

use std::collections::{HashMap, VecDeque};
use std::sync::Arc;

use crate::driver::MAIN_STR;
use crate::error::{Diagnostic, Error};
use crate::parse::{self, PathRoot, UseItems, Visibility};
use crate::str::{ModuleName, SymbolName};

use super::modules::{
    Binding, BindingOrigin, Def, Duplicates, ModuleId, ModuleTree, Namespace, SlotKey,
};

/// Resolution state of one `use` declaration.
struct UseEntry<'a> {
    importer: ModuleId,
    decl: &'a parse::UseDecl,
    path: PathState,
    items: Vec<ImportItem<'a>>,
}

impl<'a> UseEntry<'a> {
    fn new(importer: ModuleId, decl: &'a parse::UseDecl) -> Self {
        let path = match decl.path().root() {
            PathRoot::Crate => PathState::Pending {
                current: ModuleId::ROOT,
                segment: 0,
            },
            PathRoot::Other(_) => PathState::Failed(Error::MissingCrateKeyword),
        };

        let raw_items = match decl.items() {
            UseItems::Single(item) => std::slice::from_ref(item),
            UseItems::List(items) => items,
        };
        let items = raw_items
            .iter()
            .map(|(source, alias)| ImportItem::new(source, alias.as_ref()))
            .collect();

        Self {
            importer,
            decl,
            path,
            items,
        }
    }
}

/// Progress of walking a `use` declaration's module path prefix.
enum PathState {
    /// Next path segment `segment` should be looked up inside `current`.
    Pending {
        current: ModuleId,
        segment: usize,
    },
    Resolved,
    Failed(Error),
}

/// Resolution state of one imported name (`foo` or `foo as bar`) within a `use`.
struct ImportItem<'a> {
    source: &'a SymbolName,
    local: &'a SymbolName,
    status: ItemStatus,
}

impl<'a> ImportItem<'a> {
    fn new(source: &'a SymbolName, alias: Option<&'a SymbolName>) -> Self {
        let local = alias.unwrap_or(source);
        let status = if alias.is_some() && local.as_str() == MAIN_STR {
            ItemStatus::Failed(Error::MainCannotBeAlias)
        } else {
            ItemStatus::Pending
        };

        Self {
            source,
            local,
            status,
        }
    }
}

/// Monotonic status across both namespaces: `Pending` -> `Failed` -> `Bound`.
enum ItemStatus {
    Pending,
    /// First namespace failure (or `MainCannotBeAlias`).
    /// Overridden if the other namespace binds.
    Failed(Error),
    /// At least one namespace was importable (even if binding it conflicted locally).
    Bound,
}

impl ItemStatus {
    fn record_error(&mut self, error: Error) {
        if matches!(self, Self::Pending) {
            *self = Self::Failed(error);
        }
    }

    fn mark_bound(&mut self) {
        *self = Self::Bound;
    }
}

/// One suspended resolution step waiting on a single unbound [`SlotKey`].
#[derive(Clone, Copy)]
enum Waiter {
    Path {
        use_index: usize,
    },
    Item {
        use_index: usize,
        item_index: usize,
        target: ModuleId,
        namespace: Namespace,
    },
}

/// Resolves all `use` declarations against collected modules.
pub(super) fn resolve(
    tree: ModuleTree,
    uses: Vec<(ModuleId, &parse::UseDecl)>,
    duplicates: Duplicates,
) -> (ModuleTree, Vec<Diagnostic>) {
    let mut resolver = ImportResolver::new(tree, uses, duplicates);
    resolver.run();
    resolver.finish()
}

struct ImportResolver<'a> {
    tree: ModuleTree,
    duplicates: Duplicates,
    uses: Vec<UseEntry<'a>>,
    waiters: HashMap<SlotKey, Vec<Waiter>>,
    ready: VecDeque<Waiter>,
}

impl<'a> ImportResolver<'a> {
    fn new(
        tree: ModuleTree,
        uses: Vec<(ModuleId, &'a parse::UseDecl)>,
        duplicates: Duplicates,
    ) -> Self {
        let uses = uses
            .into_iter()
            .map(|(importer, decl)| UseEntry::new(importer, decl))
            .collect();

        Self {
            tree,
            duplicates,
            uses,
            waiters: HashMap::new(),
            ready: VecDeque::new(),
        }
    }

    // --- Scheduler ---

    /// Resolve all imports to their least fixed point.
    /// Each binding slot fires at most once, so each waiter enters `ready` at most once.
    fn run(&mut self) {
        for use_index in 0..self.uses.len() {
            self.advance_path(use_index);
        }

        while let Some(waiter) = self.ready.pop_front() {
            match waiter {
                Waiter::Path { use_index } => self.advance_path(use_index),
                Waiter::Item {
                    use_index,
                    item_index,
                    target,
                    namespace,
                } => self.deliver_item(use_index, item_index, target, namespace),
            }
        }
    }

    fn park(&mut self, key: SlotKey, waiter: Waiter) {
        self.waiters.entry(key).or_default().push(waiter);
    }

    fn bind(&mut self, module: ModuleId, name: &Arc<str>, binding: Binding) {
        let binder = binding.binder();
        let key = SlotKey::new(module, binder.def.namespace(), name);

        if let Err(first) = self.tree.bind(module, name, binding) {
            self.duplicates.record(key, first, binder);
            return;
        }

        if let Some(waiters) = self.waiters.remove(&key) {
            self.ready.extend(waiters);
        }
    }

    // --- Path resolution ---

    /// A private module or alias on a path is visible in its module and in every module below it.
    fn is_path_segment_visible(
        &self,
        visibility: &Visibility,
        holder: ModuleId,
        importer: ModuleId,
    ) -> bool {
        matches!(visibility, Visibility::Public) || self.tree.is_descendant(importer, holder)
    }

    /// Walk the path segments of `use_index` until it resolves, fails, or blocks on an unbound slot.
    fn advance_path(&mut self, use_index: usize) {
        let PathState::Pending {
            mut current,
            mut segment,
        } = self.uses[use_index].path
        else {
            return;
        };

        let importer = self.uses[use_index].importer;
        let segments = self.uses[use_index].decl.path().segments();

        while let Some(ident) = segments.get(segment) {
            let Some(binding) = self.tree.binding(current, Namespace::Type, ident.as_str()) else {
                self.uses[use_index].path = PathState::Pending { current, segment };
                let key = SlotKey::new(current, Namespace::Type, ident.as_inner());
                self.park(key, Waiter::Path { use_index });
                return;
            };

            let name = ModuleName::from_ident(ident);
            // The first binding of a slot stays, so a type never turns into a module.
            let Def::Module(next) = binding.def else {
                self.uses[use_index].path = PathState::Failed(Error::NotAModule { name });
                return;
            };
            if !self.is_path_segment_visible(&binding.visibility, current, importer) {
                self.uses[use_index].path = PathState::Failed(Error::ModuleIsPrivate { name });
                return;
            }

            current = next;
            segment += 1;
        }

        self.uses[use_index].path = PathState::Resolved;
        self.deliver_all_items(use_index, current);
    }

    // --- Item delivery ---

    /// Attempt to deliver every pending item of `use_index` across both namespaces.
    fn deliver_all_items(&mut self, use_index: usize, target: ModuleId) {
        let item_count = self.uses[use_index].items.len();
        for item_index in 0..item_count {
            if !matches!(
                self.uses[use_index].items[item_index].status,
                ItemStatus::Pending
            ) {
                continue;
            }

            for namespace in Namespace::ALL {
                self.deliver_item(use_index, item_index, target, namespace);
            }
        }
    }

    /// Try to import one item in one namespace; park on the target slot if it is still unbound.
    fn deliver_item(
        &mut self,
        use_index: usize,
        item_index: usize,
        target: ModuleId,
        namespace: Namespace,
    ) {
        let source = self.uses[use_index].items[item_index].source;
        let Some((def, is_private)) = self
            .tree
            .binding(target, namespace, source.as_str())
            .map(|b| (b.def, matches!(b.visibility, Visibility::Private)))
        else {
            let key = SlotKey::new(target, namespace, source.as_inner());
            self.park(
                key,
                Waiter::Item {
                    use_index,
                    item_index,
                    target,
                    namespace,
                },
            );
            return;
        };

        let use_entry = &mut self.uses[use_index];
        let item = &mut use_entry.items[item_index];

        if is_private {
            item.status.record_error(Error::PrivateItem {
                name: item.source.to_string(),
            });
            return;
        }

        item.status.mark_bound();
        let importer = use_entry.importer;
        let local = item.local;
        let imported = Binding {
            def,
            visibility: use_entry.decl.visibility().clone(),
            origin: BindingOrigin::Import {
                span: *use_entry.decl.span(),
                index: item_index,
            },
        };
        self.bind(importer, local.as_inner(), imported);
    }

    // --- Finalization ---

    fn finish(self) -> (ModuleTree, Vec<Diagnostic>) {
        let mut errors = self.duplicates.into_diagnostics();

        for use_entry in &self.uses {
            let span = *use_entry.decl.span();
            match &use_entry.path {
                PathState::Failed(error) => {
                    errors.push(error.clone().with_span(span));
                }
                PathState::Pending { segment, .. } => {
                    let ident = &use_entry.decl.path().segments()[*segment];
                    let name = ModuleName::from_ident(ident);
                    errors.push(Error::ModuleNotFound { name }.with_span(span));
                }
                PathState::Resolved => {
                    for item in &use_entry.items {
                        match &item.status {
                            ItemStatus::Bound => {}
                            ItemStatus::Failed(error) => {
                                errors.push(error.clone().with_span(span));
                            }
                            ItemStatus::Pending => {
                                let error = Error::UnresolvedItem {
                                    name: item.source.to_string(),
                                };
                                errors.push(error.with_span(span));
                            }
                        }
                    }
                }
            }
        }

        (self.tree, errors)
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
        resolve(collected.tree, collected.uses, collected.duplicates)
    }

    fn child_module(tree: &ModuleTree, parent: ModuleId, name: &str) -> ModuleId {
        match tree.binding(parent, Namespace::Type, name).map(|b| b.def) {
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

        assert!(tree.binding(child, Namespace::Type, "x").is_none());
        assert!(tree.binding(child, Namespace::Function, "x").is_some());
        assert!(tree.binding(child, Namespace::Type, "y").is_some());
        assert!(tree.binding(child, Namespace::Function, "y").is_none());
        assert!(tree.binding(child, Namespace::Function, "w").is_some());
        assert!(tree.binding(child, Namespace::Type, "both").is_some());
        assert!(tree.binding(child, Namespace::Function, "both").is_some());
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
        assert_eq!(variants.len(), 6, "unexpected errors: {errors:?}");
        assert!(matches!(variants[0], Error::UnresolvedItem { name } if name == "cyc"));
        assert!(matches!(variants[1], Error::UnresolvedItem { name } if name == "cyc"));
        assert!(matches!(variants[2], Error::MainCannotBeAlias));
        assert!(matches!(variants[3], Error::PrivateItem { name } if name == "hidden"));
        assert!(matches!(variants[4], Error::UnresolvedItem { name } if name == "missing"));
        assert!(
            matches!(variants[5], Error::ModuleNotFound { name } if name.as_str() == "no_such_mod")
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
        let expected = tree.binding(a, Namespace::Function, "f").unwrap().def;
        assert_eq!(
            tree.binding(ModuleId::ROOT, Namespace::Function, "f")
                .unwrap()
                .def,
            expected,
        );
    }
}
