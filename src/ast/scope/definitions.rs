//! The analyzed functions and types of a program, stored by ID.

use crate::ast::CustomFunction;
use crate::types::ResolvedType;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FunctionId(usize);

/// Identifies a type alias or an enum declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TypeId(usize);

/// Only the declaration gets this token. Publishing its definition consumes it.
pub struct Pending<I>(I);

impl<I: Copy> Pending<I> {
    pub(super) fn id(&self) -> I {
        self.0
    }
}

#[derive(Default)]
pub(super) struct Definitions {
    functions: Vec<Option<CustomFunction>>,
    types: Vec<Option<ResolvedType>>,
}

impl Definitions {
    pub(super) fn reserve_function(&mut self) -> Pending<FunctionId> {
        let id = FunctionId(self.functions.len());
        self.functions.push(None);
        Pending(id)
    }

    pub(super) fn reserve_type(&mut self) -> Pending<TypeId> {
        let id = TypeId(self.types.len());
        self.types.push(None);
        Pending(id)
    }

    pub(super) fn define_function(
        &mut self,
        Pending(id): Pending<FunctionId>,
        function: CustomFunction,
    ) {
        self.functions[id.0] = Some(function);
    }

    pub(super) fn define_type(&mut self, Pending(id): Pending<TypeId>, ty: ResolvedType) {
        self.types[id.0] = Some(ty);
    }

    pub(super) fn function(&self, id: FunctionId) -> Option<&CustomFunction> {
        self.functions[id.0].as_ref()
    }

    pub(super) fn ty(&self, id: TypeId) -> Option<&ResolvedType> {
        self.types[id.0].as_ref()
    }
}
