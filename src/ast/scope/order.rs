//! Analyze each declaration after the definitions it uses.

use std::collections::HashMap;

use miniscript::iter::TreeLike;

use crate::parse::{self, CallName, ExprTree};
use crate::str::Identifier;
use crate::types::AliasedType;

use super::components::Components;
use super::definitions::{FunctionId, TypeId};
use super::modules::{ModuleId, ModuleTree};
use super::{Declaration, ModuleItem, ProgramAnalysis, ProgramItems};

impl<'a> ProgramItems<'a> {
    /// Put each declaration after the definitions it uses.
    ///
    /// The source order stays if every definition already precedes its uses.
    /// Debug call IDs depend on that.
    pub fn in_dependency_order(self, program: &ProgramAnalysis) -> Vec<Declaration<'a>> {
        // Imports and re-exports share the ID of the original declaration.
        let mut functions = HashMap::new();
        let mut types = HashMap::new();
        for (node, decl) in self.declarations.iter().enumerate() {
            match &decl.item {
                ModuleItem::Function(pending, _) => {
                    functions.insert(pending.id(), node);
                }
                ModuleItem::TypeAlias(pending, _) | ModuleItem::Enum(pending, _) => {
                    types.insert(pending.id(), node);
                }
                ModuleItem::Main(_) | ModuleItem::MisplacedMain(_) => {}
            }
        }

        let mut edges = vec![Vec::new(); self.declarations.len()];
        for (decl, edges) in self.declarations.iter().zip(&mut edges) {
            Dependencies {
                modules: &program.modules,
                module: decl.module,
                functions: &functions,
                types: &types,
                edges,
            }
            .collect(&decl.item);
        }

        let mut declarations: Vec<_> = self.declarations.into_iter().map(Some).collect();
        let components = Components::from_roots(&edges, 0..edges.len());
        let order = components.groups().flatten();
        order
            .map(|&node| {
                declarations[node]
                    .take()
                    .expect("each declaration is visited once")
            })
            .collect()
    }
}

/// Collects the definitions that one declaration in `module` uses.
/// An unbound name adds no edge, because the analysis of its use handles it.
struct Dependencies<'a> {
    modules: &'a ModuleTree,
    module: ModuleId,
    functions: &'a HashMap<FunctionId, usize>,
    types: &'a HashMap<TypeId, usize>,
    edges: &'a mut Vec<usize>,
}

impl Dependencies<'_> {
    fn collect(&mut self, item: &ModuleItem<'_>) {
        match item {
            ModuleItem::TypeAlias(_, alias) => self.ty(alias.ty()),
            ModuleItem::Enum(_, decl) => {
                for ty in decl.variants().iter().flat_map(parse::EnumVariant::payload) {
                    self.ty(ty);
                }
            }
            ModuleItem::Function(_, f) | ModuleItem::Main(f) | ModuleItem::MisplacedMain(f) => {
                self.function(f)
            }
        }
    }

    fn type_name(&mut self, name: &str) {
        if let Ok(id) = self.modules.type_id(self.module, name) {
            self.edges.push(self.types[&id]);
        }
    }

    fn ty(&mut self, ty: &AliasedType) {
        for name in ty.pre_order_iter().filter_map(AliasedType::as_alias) {
            self.type_name(name.as_str());
        }
    }

    fn enum_path(&mut self, path: &[Identifier]) {
        if let [name] = path {
            self.type_name(name.as_str());
        }
    }

    fn function(&mut self, f: &parse::Function) {
        for ty in f.params().iter().map(|param| param.ty()).chain(f.ret()) {
            self.ty(ty);
        }
        for expr in ExprTree::Expression(f.body()).pre_order_iter() {
            match expr {
                ExprTree::Assignment(a) => self.ty(a.ty()),
                ExprTree::Call(call) => self.call(call.name()),
                ExprTree::Match(m) => self.ty(&m.scrutinee_type()),
                ExprTree::EnumMatch(m) => {
                    for arm in m.arms() {
                        self.enum_path(arm.enum_path());
                        for (_, ty) in arm.bindings() {
                            self.ty(ty);
                        }
                    }
                }
                ExprTree::EnumConstruction(value) => self.enum_path(value.enum_path()),
                ExprTree::Expression(_)
                | ExprTree::Block(..)
                | ExprTree::Statement(_)
                | ExprTree::Single(_) => {}
            }
        }
    }

    fn call(&mut self, name: &CallName) {
        use CallName::*;

        match name {
            Custom(name) | Fold(name, _) | ArrayFold(name, _) | ForWhile(name) => {
                if let Ok(id) = self.modules.function_id(self.module, name.as_str()) {
                    self.edges.push(self.functions[&id]);
                }
            }
            UnwrapLeft(ty) | UnwrapRight(ty) | IsNone(ty) | TypeCast(ty) | RawHash(ty) => {
                self.ty(ty)
            }
            Jet(_) | Unwrap | Assert | Panic | Debug => {}
        }
    }
}
