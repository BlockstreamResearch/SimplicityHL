//! The modules of a program and the names that each of them binds.

use std::collections::hash_map::Entry;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::driver::{CRATE_STR, MAIN_STR};
use crate::error::{Diagnostic, Error, Span};
use crate::parse::{self, Visibility};
use crate::str::{AliasName, FunctionName, ModuleName};

use super::definitions::{Definitions, FunctionId, Pending, TypeId};

/// A module is identified by its ID, so an alias of a module refers to the same module.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ModuleId(usize);

impl ModuleId {
    pub const ROOT: Self = Self(0);
}

/// Types and modules share one namespace, as in Rust.
/// Functions live in the other namespace.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Namespace {
    Type,
    Function,
}

impl Namespace {
    pub(super) const ALL: [Self; 2] = [Self::Type, Self::Function];

    pub(super) fn other(self) -> Self {
        match self {
            Self::Type => Self::Function,
            Self::Function => Self::Type,
        }
    }
}

/// What a module-level name resolves to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Def {
    Module(ModuleId),
    Type(TypeId),
    Function(FunctionId),
}

impl Def {
    pub(super) fn namespace(self) -> Namespace {
        match self {
            Self::Module(_) | Self::Type(_) => Namespace::Type,
            Self::Function(_) => Namespace::Function,
        }
    }

    fn same_kind(self, other: Self) -> bool {
        std::mem::discriminant(&self) == std::mem::discriminant(&other)
    }
}

/// Where a binding originated, used to report duplicate names in source order.
#[derive(Clone, Copy, Debug)]
pub(super) enum BindingOrigin {
    Item(Span),
    /// `index` orders items inside the same `use` list.
    Import {
        span: Span,
        index: usize,
    },
}

impl BindingOrigin {
    fn span(self) -> Span {
        match self {
            Self::Item(span) | Self::Import { span, .. } => span,
        }
    }

    /// Names of one `use` share a span, so `index + 1` orders them and `0` is left for an item.
    fn sort_key(self) -> (usize, usize, usize) {
        match self {
            Self::Item(span) => (span.file_id, span.start, 0),
            Self::Import { span, index } => (span.file_id, span.start, index + 1),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Binding {
    pub(super) def: Def,
    pub(super) visibility: Visibility,
    pub(super) origin: BindingOrigin,
}

/// A name in one namespace of a module.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct Slot<'a> {
    pub(super) module: ModuleId,
    pub(super) namespace: Namespace,
    pub(super) name: &'a Arc<str>,
}

/// An item of the same kind as the first binding gets the error of its kind.
/// Any other binding is [`Error::RedefinedItem`].
fn duplicate_error(name: &str, origin: BindingOrigin, first: Def, second: Def) -> Error {
    if matches!(origin, BindingOrigin::Import { .. }) || !first.same_kind(second) {
        return Error::RedefinedItem {
            name: name.to_string(),
        };
    }
    // `origin` is `BindingOrigin::Item` and matches `second`'s kind, so the parser
    // already validated `name` for the corresponding typed wrapper.
    match second {
        Def::Function(_) => Error::FunctionRedefined {
            name: FunctionName::from_str_unchecked(name),
        },
        Def::Type(_) => Error::RedefinedAlias {
            name: AliasName::from_str_unchecked(name),
        },
        Def::Module(_) => Error::ModuleRedefined {
            name: ModuleName::from_str_unchecked(name),
        },
    }
}

/// A named definition carries its publication token. `main` has no binding.
pub enum ModuleItem<'a> {
    Function(Pending<FunctionId>, &'a parse::Function),
    /// The entry point, which is `main` in the crate root.
    Main(&'a parse::Function),
    /// `main` in any other module.
    MisplacedMain(&'a parse::Function),
    TypeAlias(Pending<TypeId>, &'a parse::TypeAlias),
    Enum(Pending<TypeId>, &'a parse::EnumDeclaration),
}

pub struct Declaration<'a> {
    pub module: ModuleId,
    pub item: ModuleItem<'a>,
}

/// Declarations in source order, descending into each module at its declaration.
#[derive(Default)]
pub struct ProgramItems<'a> {
    pub declarations: Vec<Declaration<'a>>,
}

/// The names in one namespace of a module.
#[derive(Default)]
struct Names {
    /// The first binding of each name stays.
    bound: HashMap<Arc<str>, Binding>,
    /// The bindings that lost to the one in `bound`.
    duplicates: HashMap<Arc<str>, Vec<Binding>>,
    /// The names that a reported error left without a definition.
    failed: HashSet<Arc<str>>,
}

/// Why a name has no definition of the wanted kind.
pub(super) enum Unbound {
    /// An error that explains it is already reported.
    Failed,
    Missing,
}

struct ModuleScope {
    parent: Option<(ModuleId, ModuleName)>,
    /// IDs follow DFS pre-order, so `id..subtree_end` is this module and every module inside it.
    subtree_end: usize,
    types: Names,
    functions: Names,
    /// The module was declared as a file but its contents are unavailable.
    unloaded: bool,
}

impl ModuleScope {
    fn new(id: ModuleId, parent: Option<(ModuleId, ModuleName)>) -> Self {
        Self {
            parent,
            subtree_end: id.0 + 1,
            types: Names::default(),
            functions: Names::default(),
            unloaded: false,
        }
    }

    fn names(&self, namespace: Namespace) -> &Names {
        match namespace {
            Namespace::Type => &self.types,
            Namespace::Function => &self.functions,
        }
    }

    fn names_mut(&mut self, namespace: Namespace) -> &mut Names {
        match namespace {
            Namespace::Type => &mut self.types,
            Namespace::Function => &mut self.functions,
        }
    }
}

/// The names bound by declarations and imports in each module.
pub(super) struct ModuleTree {
    modules: Vec<ModuleScope>,
}

impl Default for ModuleTree {
    fn default() -> Self {
        Self {
            modules: vec![ModuleScope::new(ModuleId::ROOT, None)],
        }
    }
}

impl ModuleTree {
    /// The enclosing module, or `None` at the crate root.
    pub(super) fn parent(&self, module: ModuleId) -> Option<ModuleId> {
        self.modules[module.0].parent.as_ref().map(|(id, _)| *id)
    }

    pub(super) fn is_unloaded(&self, module: ModuleId) -> bool {
        self.modules[module.0].unloaded
    }

    /// Format `name` in `module` as a crate-rooted path, such as `crate::a::f`.
    pub(super) fn qualified(&self, mut module: ModuleId, name: &str) -> String {
        let mut segments = vec![name];
        while let Some((parent, module_name)) = self.modules[module.0].parent.as_ref() {
            segments.push(module_name.as_str());
            module = *parent;
        }
        segments.push(CRATE_STR);
        segments.reverse();
        segments.join("::")
    }

    /// Whether `module` is `ancestor` itself or nested inside it.
    pub(super) fn is_descendant(&self, module: ModuleId, ancestor: ModuleId) -> bool {
        let end = self.modules[ancestor.0].subtree_end;
        (ancestor.0..end).contains(&module.0)
    }

    /// Whether `importer` can use `binding`, which belongs to the module `holder`.
    /// A private binding is visible in its module and in every module below it.
    pub(super) fn can_access(
        &self,
        importer: ModuleId,
        holder: ModuleId,
        binding: &Binding,
    ) -> bool {
        binding.visibility == Visibility::Public || self.is_descendant(importer, holder)
    }

    pub(super) fn binding(&self, slot: Slot<'_>) -> Option<&Binding> {
        let names = self.modules[slot.module.0].names(slot.namespace);
        names.bound.get(slot.name)
    }

    /// Bind `name` in `module`, and return whether this is its first binding.
    /// A later binding is only kept for [`Self::duplicate_errors`].
    pub(super) fn bind(&mut self, module: ModuleId, name: &Arc<str>, binding: Binding) -> bool {
        let names = self.modules[module.0].names_mut(binding.def.namespace());
        match names.bound.entry(Arc::clone(name)) {
            Entry::Vacant(entry) => {
                entry.insert(binding);
                true
            }
            Entry::Occupied(_) => {
                // A type can lose its name to a module, which is reported as a duplicate.
                if matches!(binding.def, Def::Type(_)) {
                    names.failed.insert(Arc::clone(name));
                }
                let duplicates = names.duplicates.entry(Arc::clone(name)).or_default();
                duplicates.push(binding);
                false
            }
        }
    }

    /// One error for each binding of a name after the first in source order.
    pub(super) fn duplicate_errors(&self) -> Vec<Diagnostic> {
        let mut groups = Vec::new();
        for (module, scope) in self.modules.iter().enumerate() {
            for namespace in Namespace::ALL {
                let names = scope.names(namespace);
                for (name, duplicates) in &names.duplicates {
                    let mut bindings = vec![names.bound[name]];
                    bindings.extend(duplicates);
                    bindings.sort_by_key(|binding| binding.origin.sort_key());
                    // A synthetic parse tree can repeat a span. The rest of the key then
                    // keeps the order independent of `HashMap` iteration.
                    let key = (bindings[1].origin.sort_key(), name, namespace, module);
                    groups.push((key, bindings));
                }
            }
        }
        groups.sort_by_key(|&(key, _)| key);

        let mut errors = Vec::new();
        for ((_, name, ..), bindings) in groups {
            for duplicate in &bindings[1..] {
                let error = duplicate_error(name, duplicate.origin, bindings[0].def, duplicate.def);
                errors.push(error.with_span(duplicate.origin.span()));
            }
        }
        errors
    }

    pub(super) fn mark_failed(&mut self, slot: Slot<'_>) {
        let names = self.modules[slot.module.0].names_mut(slot.namespace);
        names.failed.insert(Arc::clone(slot.name));
    }

    /// Bind a definition that privacy denied, so that its local uses are still checked.
    /// A name that is already bound stays as it is.
    pub(super) fn bind_recovered(&mut self, slot: Slot<'_>, def: Def) {
        let names = self.modules[slot.module.0].names_mut(slot.namespace);
        let binding = Binding {
            def,
            visibility: Visibility::Private,
            origin: BindingOrigin::Item(Span::DUMMY),
        };
        names.bound.entry(Arc::clone(slot.name)).or_insert(binding);
    }

    pub(super) fn function_id(&self, module: ModuleId, name: &str) -> Result<FunctionId, Unbound> {
        let names = &self.modules[module.0].functions;
        match names.bound.get(name).map(|binding| binding.def) {
            Some(Def::Function(id)) => Ok(id),
            _ if names.failed.contains(name) => Err(Unbound::Failed),
            _ => Err(Unbound::Missing),
        }
    }

    pub(super) fn type_id(&self, module: ModuleId, name: &str) -> Result<TypeId, Unbound> {
        let names = &self.modules[module.0].types;
        match names.bound.get(name).map(|binding| binding.def) {
            Some(Def::Type(id)) => Ok(id),
            _ if names.failed.contains(name) => Err(Unbound::Failed),
            _ => Err(Unbound::Missing),
        }
    }
}

/// The modules and local declarations of a program before imports are resolved.
pub(super) struct Collected<'a> {
    pub(super) tree: ModuleTree,
    pub(super) definitions: Definitions,
    pub(super) items: ProgramItems<'a>,
    pub(super) uses: Vec<(ModuleId, &'a parse::UseDecl)>,
    pub(super) errors: Vec<Diagnostic>,
}

impl<'a> Collected<'a> {
    /// Assigns every module, function, and type an identity and binds the names that local items declare.
    pub(super) fn new(program: &'a parse::Program) -> Self {
        let mut collected = Self {
            tree: ModuleTree::default(),
            definitions: Definitions::default(),
            items: ProgramItems::default(),
            uses: Vec::new(),
            errors: Vec::new(),
        };
        collected.collect(ModuleId::ROOT, program.items());
        collected
    }

    fn collect(&mut self, module: ModuleId, items: &'a [parse::Item]) {
        for item in items {
            let item = match item {
                parse::Item::TypeAlias(alias) => {
                    let pending = self.definitions.reserve_type();
                    self.declare(
                        module,
                        alias.name().as_inner(),
                        Def::Type(pending.id()),
                        *alias.visibility(),
                        *alias.as_ref(),
                    );
                    ModuleItem::TypeAlias(pending, alias)
                }
                parse::Item::EnumDeclaration(decl) => {
                    let pending = self.definitions.reserve_type();
                    self.declare(
                        module,
                        decl.name().as_inner(),
                        Def::Type(pending.id()),
                        *decl.visibility(),
                        *decl.as_ref(),
                    );
                    ModuleItem::Enum(pending, decl)
                }
                parse::Item::Function(function) if function.name() == MAIN_STR => {
                    // `main` is not bound as a name that items can import or call.
                    match module {
                        ModuleId::ROOT => ModuleItem::Main(function),
                        _ => ModuleItem::MisplacedMain(function),
                    }
                }
                parse::Item::Function(function) => {
                    let pending = self.definitions.reserve_function();
                    self.declare(
                        module,
                        function.name().as_inner(),
                        Def::Function(pending.id()),
                        *function.visibility(),
                        *function.as_ref(),
                    );
                    ModuleItem::Function(pending, function)
                }
                parse::Item::Module(child) => {
                    let id = self.alloc_module(module, child.name().shallow_clone());
                    self.declare(
                        module,
                        child.name().as_inner(),
                        Def::Module(id),
                        *child.visibility(),
                        *child.as_ref(),
                    );
                    match child.body() {
                        parse::ModuleBody::Inline(items) => self.collect(id, items),
                        parse::ModuleBody::File => {
                            self.tree.modules[id.0].unloaded = true;
                            let error = Error::ModuleFileNotLoaded {
                                name: child.name().shallow_clone(),
                            };
                            self.errors.push(error.with_span(*child.span()));
                        }
                        parse::ModuleBody::Failed => self.tree.modules[id.0].unloaded = true,
                    }
                    continue;
                }
                parse::Item::Use(use_decl) => {
                    self.uses.push((module, use_decl));
                    continue;
                }
                parse::Item::Ignored => continue,
            };
            self.items.declarations.push(Declaration { module, item });
        }
        self.tree.modules[module.0].subtree_end = self.tree.modules.len();
    }

    fn alloc_module(&mut self, parent: ModuleId, name: ModuleName) -> ModuleId {
        let id = ModuleId(self.tree.modules.len());
        self.tree
            .modules
            .push(ModuleScope::new(id, Some((parent, name))));
        id
    }

    fn declare(
        &mut self,
        module: ModuleId,
        name: &Arc<str>,
        def: Def,
        visibility: Visibility,
        span: Span,
    ) {
        let binding = Binding {
            def,
            visibility,
            origin: BindingOrigin::Item(span),
        };
        self.tree.bind(module, name, binding);
    }
}
