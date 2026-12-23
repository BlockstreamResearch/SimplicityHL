//! Name resolution and scoping for the analysis of a program.
//!
//! `Collected` gives each module and definition an ID and binds the names that items declare.
//! `imports::resolve` then binds the names that `use` declarations import.
//! `unresolved::explain` reports the imports that stay unbound, and the cycles among them.
//! `order` puts each declaration after the definitions it uses.
//! `ProgramAnalysis` visits each declaration, and `Definitions` stores the results by ID.
//! `Scope` looks up the names that one declaration uses, and `Locals` holds its variables.

mod components;
mod definitions;
mod imports;
mod locals;
mod modules;
mod order;
mod program_inputs;
mod unresolved;
mod wait_graph;

use std::convert::Infallible;

use crate::debug::TrackedCallName;
use crate::error::{Diagnostic, DiagnosticManager, Error, Span};
use crate::parse;
use crate::str::{AliasName, FunctionName, Identifier};
use crate::types::{AliasedType, ResolvedType};
use crate::TemplateProgramWitness;

use self::definitions::{Definitions, FunctionId, Pending, TypeId};
use self::locals::Locals;
use self::modules::{Collected, Declaration, ModuleId, ModuleTree, Unbound};
pub(super) use self::modules::{ModuleItem, ProgramItems};
pub(super) use self::program_inputs::ProgramInputs;
use super::recovery::{mentions_never, Failure};
use super::{CustomFunction, ElementsJetHinter, Expression, JetHinter, Program};

/// State shared across declarations. Only the program pass can publish definitions.
pub(super) struct ProgramAnalysis {
    modules: ModuleTree,
    definitions: Definitions,
    inputs: ProgramInputs,
    diagnostics: Vec<Diagnostic>,
    jet_hinter: Box<dyn JetHinter>,
}

impl ProgramAnalysis {
    /// Collect the modules and definitions of `program` and resolve its imports.
    /// The errors of duplicate names and imports are kept, so that analysis continues.
    pub(super) fn for_program<'a>(
        program: &'a parse::Program,
        jet_hinter: Box<dyn JetHinter>,
    ) -> (Self, ProgramItems<'a>) {
        let collected = Collected::new(program);
        let (modules, errors) = imports::resolve(collected.tree, collected.uses);
        let mut diagnostics = collected.errors;
        diagnostics.extend(errors);

        let analysis = Self {
            modules,
            definitions: collected.definitions,
            inputs: ProgramInputs::default(),
            diagnostics,
            jet_hinter,
        };
        (analysis, collected.items)
    }

    /// Each declaration sees its dependencies and starts with fresh locals.
    pub(super) fn scope(&mut self, declaration: &Declaration) -> Scope<'_> {
        let view = ModuleView {
            module: declaration.module,
            modules: &self.modules,
            definitions: &self.definitions,
        };
        Scope {
            kind: match declaration.item {
                ModuleItem::Main(_) => BodyKind::Main(view),
                _ => BodyKind::Item(view),
            },
            locals: Locals::default(),
            inputs: &mut self.inputs,
            diagnostics: &mut self.diagnostics,
            jet_hinter: self.jet_hinter.as_ref(),
        }
    }

    pub(super) fn define_function(
        &mut self,
        pending: Pending<FunctionId>,
        function: CustomFunction,
    ) {
        self.definitions.define_function(pending, function);
    }

    pub(super) fn define_type(&mut self, pending: Pending<TypeId>, ty: ResolvedType) {
        self.definitions.define_type(pending, ty);
    }

    /// Build the program only if every declaration analyzed without errors.
    pub(super) fn try_into_program(
        mut self,
        main: Result<Expression, Failure>,
        diagnostics: &mut DiagnosticManager,
    ) -> Option<Program> {
        match main {
            Ok(main) if self.diagnostics.is_empty() => return Some(self.inputs.into_program(main)),
            Err(Failure::New(error)) => self.diagnostics.push(error),
            Ok(_) | Err(Failure::Reported) => {}
        }
        diagnostics.extend(self.diagnostics);
        None
    }
}

/// Read-only access to names in the module that contains a declaration.
#[derive(Clone, Copy)]
struct ModuleView<'a> {
    module: ModuleId,
    modules: &'a ModuleTree,
    definitions: &'a Definitions,
}

#[derive(Clone, Copy)]
enum BodyKind<'a> {
    /// The `main` function, which is the only body that can use witnesses.
    Main(ModuleView<'a>),
    /// Any other function, type alias, or enum.
    Item(ModuleView<'a>),
    /// A standalone value, which belongs to no module.
    Value,
}

impl<'a> BodyKind<'a> {
    /// The module whose names the body can use.
    fn module(self) -> Option<ModuleView<'a>> {
        match self {
            Self::Main(view) | Self::Item(view) => Some(view),
            Self::Value => None,
        }
    }
}

/// One lexical frame in a declaration or standalone value.
pub(super) struct Scope<'a> {
    kind: BodyKind<'a>,
    locals: Locals<'a>,
    inputs: &'a mut ProgramInputs,
    diagnostics: &'a mut Vec<Diagnostic>,
    jet_hinter: &'a dyn JetHinter,
}

impl<'a> Scope<'a> {
    /// Record an error without stopping analysis.
    ///
    /// A failure that was already reported is not recorded again.
    pub(super) fn report(&mut self, failure: impl Into<Failure>) {
        if let Failure::New(diagnostic) = failure.into() {
            // Like rustc, an error about a type with `!` is left until the error
            // that created `!` is fixed.
            if !mentions_never(diagnostic.error()) {
                self.diagnostics.push(diagnostic);
            }
        }
    }

    /// Report the error of a failed check that does not prevent building the node.
    pub(super) fn report_err(&mut self, result: Result<(), Diagnostic>) {
        if let Err(error) = result {
            self.report(error);
        }
    }

    /// Analyze every item, even if some of them fail.
    ///
    /// Every error is reported as soon as it is found. If any item fails,
    /// the caller receives [`Failure::Reported`] and stops as before.
    pub(super) fn analyze_all<A, T>(
        &mut self,
        items: impl IntoIterator<Item = A>,
        mut analyze: impl FnMut(A, &mut Self) -> Result<T, Failure>,
    ) -> Result<Vec<T>, Failure> {
        let mut results = Vec::new();
        let mut failed = false;

        for item in items {
            match analyze(item, self) {
                Ok(result) => results.push(result),
                Err(failure) => {
                    self.report(failure);
                    failed = true;
                }
            }
        }

        if failed {
            Err(Failure::Reported)
        } else {
            Ok(results)
        }
    }

    /// Scope for parsing values from witness and argument files: empty,
    /// except that enum constructions may name an enum by its declared name.
    pub(super) fn for_value_parsing(
        inputs: &'a mut ProgramInputs,
        diagnostics: &'a mut Vec<Diagnostic>,
    ) -> Self {
        Self {
            kind: BodyKind::Value,
            locals: Locals::default(),
            inputs,
            diagnostics,
            jet_hinter: &ElementsJetHinter,
        }
    }

    pub(super) fn unscoped_enum_names(&self) -> bool {
        matches!(self.kind, BodyKind::Value)
    }

    pub(super) fn jet_hinter(&self) -> &dyn JetHinter {
        self.jet_hinter
    }

    pub(super) fn in_block<T>(&mut self, analyze: impl FnOnce(&mut Scope<'_>) -> T) -> T {
        analyze(&mut Scope {
            kind: self.kind,
            locals: self.locals.child(),
            inputs: self.inputs,
            diagnostics: self.diagnostics,
            jet_hinter: self.jet_hinter,
        })
    }

    /// A match arm binds its variables in a block of its own.
    pub(super) fn in_match_arm<T>(&mut self, analyze: impl FnOnce(&mut Scope<'_>) -> T) -> T {
        self.in_block(analyze)
    }

    pub(super) fn get_alias(&self, name: &AliasName) -> Result<ResolvedType, Error> {
        let undefined = || Error::UndefinedAlias { name: name.clone() };
        let recursive = || Error::RecursiveAlias { name: name.clone() };
        let view = self.kind.module().ok_or_else(undefined)?;
        match view.modules.type_id(view.module, name.as_str()) {
            // Dependencies are analyzed first, so only a recursive type is not defined yet.
            Ok(id) => view.definitions.ty(id).cloned().ok_or_else(recursive),
            Err(Unbound::Failed) => Ok(ResolvedType::never()),
            Err(Unbound::Missing) => Err(undefined()),
        }
    }

    pub(super) fn resolve(&self, ty: &AliasedType) -> Result<ResolvedType, Error> {
        ty.resolve(|name| self.get_alias(name))
    }

    pub(super) fn get_function(
        &self,
        name: &FunctionName,
        span: impl Into<Span>,
    ) -> Result<CustomFunction, Failure> {
        let span = span.into();
        let failure = |error: Error| Failure::New(error.with_span(span));
        let undefined = || failure(Error::FunctionUndefined { name: name.clone() });
        let recursive = || failure(Error::RecursiveFunction { name: name.clone() });
        let view = self.kind.module().ok_or_else(undefined)?;
        match view.modules.function_id(view.module, name.as_str()) {
            // Dependencies are analyzed first, so only a recursive function is not defined yet.
            Ok(id) => view.definitions.function(id).cloned().ok_or_else(recursive),
            Err(Unbound::Failed) => Err(Failure::Reported),
            Err(Unbound::Missing) => Err(undefined()),
        }
    }

    /// Insert a variable into the current block.
    pub(super) fn insert_variable(&mut self, identifier: Identifier, ty: ResolvedType) {
        self.locals.insert(identifier, ty);
    }

    /// Get the type of the variable.
    pub(super) fn get_variable(&self, identifier: &Identifier) -> Option<&ResolvedType> {
        self.locals.get(identifier)
    }

    /// Resolve a type, reporting every undefined alias and replacing it with `!`.
    ///
    /// Analysis creates `!` only here, for a broken enum, and for a name that a failed import
    /// or a duplicate left unbound, so every `!` has a reported error.
    pub(super) fn resolve_or_never(
        &mut self,
        ty: &AliasedType,
        span: impl Into<Span>,
    ) -> ResolvedType {
        let mut errors = Vec::new();
        let resolved = ty
            .resolve(|name| {
                Ok::<_, Infallible>(self.get_alias(name).unwrap_or_else(|error| {
                    errors.push(error);
                    ResolvedType::never()
                }))
            })
            .unwrap_or_else(|never| match never {});

        let span = span.into();
        for error in errors {
            self.report(error.with_span(span));
        }

        resolved
    }

    pub(super) fn insert_parameter(
        &mut self,
        name: TemplateProgramWitness,
        ty: ResolvedType,
    ) -> Result<(), Error> {
        self.inputs.insert_parameter(name, ty)
    }

    /// Insert a witness into the global map.
    ///
    /// ## Errors
    ///
    /// * [`Error::WitnessOutsideMain`] The current scope is not inside the main function.
    /// * [`Error::WitnessReused`] A witness with the same name has already been defined.
    pub(super) fn insert_witness(
        &mut self,
        name: TemplateProgramWitness,
        ty: ResolvedType,
    ) -> Result<(), Error> {
        if !matches!(self.kind, BodyKind::Main(_)) {
            return Err(Error::WitnessOutsideMain);
        }

        self.inputs.insert_witness(name, ty)
    }

    pub(super) fn track_call<S: AsRef<Span>>(&mut self, span: &S, name: TrackedCallName) {
        self.inputs.track_call(span, name);
    }
}
