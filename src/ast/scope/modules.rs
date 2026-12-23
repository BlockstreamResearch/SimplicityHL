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

/// The names in one namespace of a module.
#[derive(Default)]
struct Names {
    /// The first binding of each name stays.
    bound: HashMap<Arc<str>, Binding>,
    /// The bindings that lost to the one in `bound`.
    duplicates: HashMap<Arc<str>, Vec<Binding>>,
}

struct ModuleScope {
    /// IDs follow DFS pre-order, so `id..subtree_end` is this module and every module inside it.
    subtree_end: usize,
    types: Names,
    functions: Names,
}

impl ModuleScope {
    fn new(id: ModuleId) -> Self {
        Self {
            subtree_end: id.0 + 1,
            types: Names::default(),
            functions: Names::default(),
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

    pub(super) fn lookup_function(&self, module: ModuleId, name: &str) -> Option<&CustomFunction> {
        match self.modules[module.0].functions.bound.get(name)?.def {
            Def::Function(id) => self.functions[id.0].as_ref(),
            Def::Module(_) | Def::Type(_) => None,
        }
    }

    pub(super) fn lookup_type(&self, module: ModuleId, name: &str) -> Option<&ResolvedType> {
        match self.modules[module.0].types.bound.get(name)?.def {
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
}

impl<'a> Collected<'a> {
    /// Assigns every module, function, and type an identity and binds the names that local items declare.
    pub(super) fn new(program: &'a parse::Program) -> Self {
        let mut collected = Self {
            tree: ModuleTree::default(),
            items: ProgramItems::new(),
            uses: Vec::new(),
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
                        *alias.visibility(),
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
                        *decl.visibility(),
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
                        *function.visibility(),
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
                        *child.visibility(),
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
