//! The modules of a program and the names that each of them binds.

use std::collections::hash_map::Entry;
use std::collections::HashMap;
use std::sync::Arc;

use crate::ast::CustomFunction;
use crate::driver::MAIN_STR;
use crate::error::{Diagnostic, Error, Span};
use crate::parse::{self, Visibility};
use crate::str::{AliasName, FunctionName, ModuleName};
use crate::types::ResolvedType;

/// A module is identified by its ID, so an alias of a module refers to the same module.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ModuleId(usize);

impl ModuleId {
    pub const ROOT: Self = Self(0);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FunctionId(usize);

/// Identifies a type alias or an enum declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TypeId(usize);

/// Types and modules share one namespace, as in Rust.
/// Functions live in the other namespace.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Namespace {
    Type,
    Function,
}

impl Namespace {
    pub(super) const ALL: [Self; 2] = [Self::Type, Self::Function];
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

    fn sort_key(self) -> (usize, usize, usize) {
        match self {
            Self::Item(span) => (span.file_id, span.start, 0),
            Self::Import { span, index } => (span.file_id, span.start, index + 1),
        }
    }
}

/// One competing declaration or import recorded for a binding slot.
#[derive(Clone, Copy, Debug)]
pub(super) struct Binder {
    pub(super) origin: BindingOrigin,
    pub(super) def: Def,
}

#[derive(Clone, Debug)]
pub(super) struct Binding {
    pub(super) def: Def,
    pub(super) visibility: Visibility,
    pub(super) origin: BindingOrigin,
}

impl Binding {
    pub(super) fn binder(&self) -> Binder {
        Binder {
            origin: self.origin,
            def: self.def,
        }
    }
}

/// A single binding slot in the module tree.
/// Each slot transitions from unbound to bound at most once.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct SlotKey {
    pub(super) module: ModuleId,
    pub(super) namespace: Namespace,
    pub(super) name: Arc<str>,
}

impl SlotKey {
    pub(super) fn new(module: ModuleId, namespace: Namespace, name: &Arc<str>) -> Self {
        Self {
            module,
            namespace,
            name: Arc::clone(name),
        }
    }
}

/// Competing bindings for the same `(module, namespace, name)` slot.
#[derive(Default)]
pub(super) struct Duplicates {
    groups: HashMap<SlotKey, Vec<Binder>>,
}

impl Duplicates {
    pub(super) fn record(&mut self, key: SlotKey, first: Binder, duplicate: Binder) {
        self.groups
            .entry(key)
            .or_insert_with(|| vec![first])
            .push(duplicate);
    }

    /// One error for each binding of a name after the first in source order.
    ///
    /// An item of the same kind as the first gets the error of its kind.
    /// Any other binding is [`Error::RedefinedItem`].
    pub(super) fn into_diagnostics(self) -> Vec<Diagnostic> {
        let mut groups: Vec<_> = self
            .groups
            .into_iter()
            .filter_map(|(key, mut binders)| {
                binders.sort_by_key(|binder| binder.origin.sort_key());
                let first_duplicate_key = binders.get(1)?.origin.sort_key();
                Some((first_duplicate_key, key, binders))
            })
            .collect();

        groups.sort_by(|(a_pos, a_key, _), (b_pos, b_key, _)| {
            a_pos
                .cmp(b_pos)
                .then_with(|| a_key.name.cmp(&b_key.name))
                .then_with(|| a_key.namespace.cmp(&b_key.namespace))
                .then_with(|| a_key.module.cmp(&b_key.module))
        });

        let mut diagnostics = Vec::new();
        for (_, key, binders) in groups {
            let Some((first, duplicates)) = binders.split_first() else {
                continue;
            };
            for &duplicate in duplicates {
                let error = duplicate_error(&key.name, duplicate.origin, first.def, duplicate.def);
                diagnostics.push(error.with_span(duplicate.origin.span()));
            }
        }
        diagnostics
    }
}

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

/// One item in a module, in source order, ready for analysis.
#[derive(Clone, Copy)]
pub enum ModuleItem<'a> {
    Function(FunctionId, &'a parse::Function),
    Main(&'a parse::Function),
    TypeAlias(TypeId, &'a parse::TypeAlias),
    Enum(TypeId, &'a parse::EnumDeclaration),
    Module(ModuleId),
}

/// Source-order item layout of every module in a program.
pub struct ProgramItems<'a> {
    modules: Vec<Vec<ModuleItem<'a>>>,
}

impl<'a> ProgramItems<'a> {
    fn new() -> Self {
        Self {
            modules: vec![Vec::new()],
        }
    }

    /// The items of `module`, in source order.
    pub fn of(&self, module: ModuleId) -> &[ModuleItem<'a>] {
        &self.modules[module.0]
    }
}

struct ModuleScope {
    /// Exclusive upper bound of the DFS pre-order [`ModuleId`] range for this module's subtree.
    subtree_end: usize,
    types: HashMap<Arc<str>, Binding>,
    functions: HashMap<Arc<str>, Binding>,
}

impl ModuleScope {
    fn new(id: ModuleId) -> Self {
        Self {
            subtree_end: id.0 + 1,
            types: HashMap::new(),
            functions: HashMap::new(),
        }
    }

    fn bindings(&self, namespace: Namespace) -> &HashMap<Arc<str>, Binding> {
        match namespace {
            Namespace::Type => &self.types,
            Namespace::Function => &self.functions,
        }
    }

    fn bindings_mut(&mut self, namespace: Namespace) -> &mut HashMap<Arc<str>, Binding> {
        match namespace {
            Namespace::Type => &mut self.types,
            Namespace::Function => &mut self.functions,
        }
    }
}

/// The modules of a program and their analyzed definitions.
pub(super) struct ModuleTree {
    modules: Vec<ModuleScope>,
    functions: Vec<Option<CustomFunction>>,
    types: Vec<Option<ResolvedType>>,
}

impl Default for ModuleTree {
    fn default() -> Self {
        Self {
            modules: vec![ModuleScope::new(ModuleId::ROOT)],
            functions: Vec::new(),
            types: Vec::new(),
        }
    }
}

impl ModuleTree {
    /// Whether `module` is `ancestor` itself or nested inside it.
    pub(super) fn is_descendant(&self, module: ModuleId, ancestor: ModuleId) -> bool {
        let end = self.modules[ancestor.0].subtree_end;
        (ancestor.0..end).contains(&module.0)
    }

    pub(super) fn binding(
        &self,
        module: ModuleId,
        namespace: Namespace,
        name: &str,
    ) -> Option<&Binding> {
        self.modules[module.0].bindings(namespace).get(name)
    }

    /// Bind `name` in `module` under the namespace of `binding.def`.
    ///
    /// The first binding stays, and a second binding returns the existing binder.
    pub(super) fn bind(
        &mut self,
        module: ModuleId,
        name: &Arc<str>,
        binding: Binding,
    ) -> Result<(), Binder> {
        let map = self.modules[module.0].bindings_mut(binding.def.namespace());
        match map.entry(Arc::clone(name)) {
            Entry::Occupied(entry) => Err(entry.get().binder()),
            Entry::Vacant(entry) => {
                entry.insert(binding);
                Ok(())
            }
        }
    }

    pub(super) fn lookup_function(
        &self,
        module: ModuleId,
        name: &FunctionName,
    ) -> Option<&CustomFunction> {
        let binding = self.binding(module, Namespace::Function, name.as_str())?;
        match binding.def {
            Def::Function(id) => self.functions[id.0].as_ref(),
            Def::Module(_) | Def::Type(_) => None,
        }
    }

    pub(super) fn lookup_type(&self, module: ModuleId, name: &str) -> Option<&ResolvedType> {
        let binding = self.binding(module, Namespace::Type, name)?;
        match binding.def {
            Def::Type(id) => self.types[id.0].as_ref(),
            Def::Module(_) | Def::Function(_) => None,
        }
    }

    pub(super) fn define_function(&mut self, id: FunctionId, function: CustomFunction) {
        debug_assert!(self.functions[id.0].is_none(), "function defined twice");
        self.functions[id.0] = Some(function);
    }

    pub(super) fn define_type(&mut self, id: TypeId, ty: ResolvedType) {
        debug_assert!(self.types[id.0].is_none(), "type defined twice");
        self.types[id.0] = Some(ty);
    }
}

/// The modules and local declarations of a program before imports are resolved.
pub(super) struct Collected<'a> {
    pub(super) tree: ModuleTree,
    pub(super) items: ProgramItems<'a>,
    pub(super) uses: Vec<(ModuleId, &'a parse::UseDecl)>,
    pub(super) duplicates: Duplicates,
}

impl<'a> Collected<'a> {
    /// Assigns every module, function, and type an identity and binds the names that local items declare.
    pub(super) fn new(program: &'a parse::Program) -> Self {
        let mut collected = Self {
            tree: ModuleTree::default(),
            items: ProgramItems::new(),
            uses: Vec::new(),
            duplicates: Duplicates::default(),
        };
        collected.collect(ModuleId::ROOT, program.items());
        collected
    }

    fn collect(&mut self, module: ModuleId, items: &'a [parse::Item]) {
        for item in items {
            let entry = match item {
                parse::Item::TypeAlias(alias) => {
                    let id = self.alloc_type();
                    self.declare(
                        module,
                        alias.name().as_inner(),
                        Def::Type(id),
                        alias.visibility(),
                        *alias.as_ref(),
                    );
                    ModuleItem::TypeAlias(id, alias)
                }
                parse::Item::EnumDeclaration(decl) => {
                    let id = self.alloc_type();
                    self.declare(
                        module,
                        decl.name().as_inner(),
                        Def::Type(id),
                        decl.visibility(),
                        *decl.as_ref(),
                    );
                    ModuleItem::Enum(id, decl)
                }
                parse::Item::Function(function) if function.name() == MAIN_STR => {
                    // `main` is not bound as a name that items can import or call.
                    ModuleItem::Main(function)
                }
                parse::Item::Function(function) => {
                    let id = self.alloc_function();
                    self.declare(
                        module,
                        function.name().as_inner(),
                        Def::Function(id),
                        function.visibility(),
                        *function.as_ref(),
                    );
                    ModuleItem::Function(id, function)
                }
                parse::Item::Module(child) => {
                    let id = self.alloc_module();
                    self.declare(
                        module,
                        child.name().as_inner(),
                        Def::Module(id),
                        child.visibility(),
                        *child.as_ref(),
                    );
                    self.collect(id, child.items());
                    ModuleItem::Module(id)
                }
                parse::Item::Use(use_decl) => {
                    self.uses.push((module, use_decl));
                    continue;
                }
                parse::Item::Ignored => continue,
            };
            self.items.modules[module.0].push(entry);
        }
        self.tree.modules[module.0].subtree_end = self.tree.modules.len();
    }

    fn alloc_module(&mut self) -> ModuleId {
        let id = ModuleId(self.tree.modules.len());
        self.tree.modules.push(ModuleScope::new(id));
        self.items.modules.push(Vec::new());
        id
    }

    fn alloc_function(&mut self) -> FunctionId {
        let id = FunctionId(self.tree.functions.len());
        self.tree.functions.push(None);
        id
    }

    fn alloc_type(&mut self) -> TypeId {
        let id = TypeId(self.tree.types.len());
        self.tree.types.push(None);
        id
    }

    fn declare(
        &mut self,
        module: ModuleId,
        name: &Arc<str>,
        def: Def,
        visibility: &Visibility,
        span: Span,
    ) {
        let binding = Binding {
            def,
            visibility: visibility.clone(),
            origin: BindingOrigin::Item(span),
        };
        let binder = binding.binder();
        if let Err(first) = self.tree.bind(module, name, binding) {
            let key = SlotKey::new(module, def.namespace(), name);
            self.duplicates.record(key, first, binder);
        }
    }
}
