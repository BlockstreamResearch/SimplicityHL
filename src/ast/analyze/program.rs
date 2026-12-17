use std::collections::HashSet;
use std::sync::Arc;

use crate::driver::MAIN_STR;
use crate::error::{DiagnosticManager, Error, Span, WithSpan};
use crate::parse::{self, Visibility};
use crate::str::FunctionName;
use crate::types::{EnumInfo, EnumVariantInfo, ResolvedType, TypeConstructible};

use super::super::recovery::Failure;
use super::super::scope::{ModuleId, ModuleItem, ProgramItems, Scope};
use super::super::{CustomFunction, Expression, FunctionParam, JetHinter, Program};
use super::AbstractSyntaxTree;

/// Tracks `fn main` declarations found across modules during analysis.
enum MainState {
    /// No `fn main` declaration has been encountered yet.
    Missing,
    /// At least one `fn main` was declared, but none analyzed cleanly yet.
    Failed,
    /// Exactly one `fn main` analyzed cleanly.
    Found(Expression),
    /// More than one `fn main` analyzed cleanly.
    Duplicate,
}

impl MainState {
    fn record_ok(&mut self, body: Expression) {
        *self = match std::mem::replace(self, Self::Missing) {
            Self::Missing | Self::Failed => Self::Found(body),
            Self::Found(_) | Self::Duplicate => Self::Duplicate,
        };
    }

    fn record_failed(&mut self) {
        if matches!(self, Self::Missing) {
            *self = Self::Failed;
        }
    }
}

impl Program {
    /// Analyze the given parse tree.
    ///
    /// Errors are added to `diagnostics`. Returns `None` if any error was
    /// reported: a program with errors must never be compiled.
    pub fn analyze(
        from: &parse::Program,
        jet_hinter: Box<dyn JetHinter>,
        diagnostics: &mut DiagnosticManager,
    ) -> Option<Self> {
        let (mut scope, items) = match Scope::for_program(from, jet_hinter) {
            Ok(resolved) => resolved,
            Err(errors) => {
                diagnostics.extend(errors);
                return None;
            }
        };
        let main = Self::analyze_main(from, &items, &mut scope);
        scope.try_into_program(main, diagnostics)
    }

    /// Analyze every item and return the body of the single main function.
    fn analyze_main(
        from: &parse::Program,
        program: &ProgramItems<'_>,
        scope: &mut Scope,
    ) -> Result<Expression, Failure> {
        let mut main = MainState::Missing;
        analyze_module(ModuleId::ROOT, program, scope, &mut main);
        debug_assert!(scope.is_outside_function());

        match main {
            MainState::Found(body) => Ok(body),
            MainState::Duplicate => Err(Error::FunctionRedefined {
                name: FunctionName::main(),
            })
            .with_span(from)?,
            // `main` is defined, but its failure was already reported.
            MainState::Failed => Err(Failure::Reported),
            MainState::Missing => Err(Error::MainRequired).with_span(from)?,
        }
    }
}

/// Analyze the items of `module` in source order.
///
/// Records each successfully analyzed `main` body into `main`. A failing
/// `main` is reported to `scope` and marked as failed so analysis continues
/// for the remaining items without emitting a spurious `MainRequired` error.
fn analyze_module(
    module: ModuleId,
    program: &ProgramItems<'_>,
    scope: &mut Scope,
    main: &mut MainState,
) {
    scope.in_module(module, |scope| {
        for &entry in program.of(module) {
            match entry {
                ModuleItem::Function(id, decl) => {
                    let function = analyze_custom_function(decl, scope);
                    scope.define_function(id, function);
                }
                ModuleItem::TypeAlias(id, decl) => {
                    let resolved = scope.resolve_or_never(decl.ty(), decl);
                    scope.define_type(id, resolved);
                }
                ModuleItem::Enum(id, decl) => {
                    let resolved = analyze_enum(decl, scope);
                    scope.define_type(id, resolved);
                }
                ModuleItem::Main(decl) => match analyze_main_function(decl, scope) {
                    Ok(body) => main.record_ok(body),
                    Err(failure) => {
                        scope.report(failure);
                        main.record_failed();
                    }
                },
                ModuleItem::Module(child) => {
                    analyze_module(child, program, scope, main);
                }
            }
        }
    });
}

/// A broken enum becomes `!`, so its uses are not reported again.
fn analyze_enum(decl: &parse::EnumDeclaration, scope: &mut Scope) -> ResolvedType {
    if decl.variants().is_empty() {
        // A sum of zero types would be uninhabited, which Simplicity's type algebra cannot express.
        scope.report(
            Error::Grammar {
                msg: format!("enum '{}' must have at least one variant", decl.name()),
            }
            .with_span(*decl.span()),
        );
        return ResolvedType::never();
    }

    let mut seen_names = HashSet::new();
    let mut has_duplicate = false;
    for variant in decl.variants() {
        if !seen_names.insert(variant.name()) {
            scope.report(
                Error::Grammar {
                    msg: format!(
                        "enum '{}' has duplicate variant name '{}'",
                        decl.name(),
                        variant.name()
                    ),
                }
                .with_span(Span::from(variant)),
            );
            has_duplicate = true;
        }
    }
    if has_duplicate {
        return ResolvedType::never();
    }

    let variants = decl
        .variants()
        .iter()
        .map(|v| {
            let payload = v
                .payload()
                .iter()
                .map(|ty| scope.resolve_or_never(ty, v))
                .collect::<Arc<[_]>>();
            EnumVariantInfo::new(v.name().clone(), payload)
        })
        .collect::<Arc<[_]>>();
    let info = EnumInfo::new(Arc::clone(decl.name().as_inner()), variants);
    ResolvedType::enumeration(info)
}

/// Analyze a function other than `main`.
///
/// A broken signature or body still produces a [`CustomFunction`] so call sites
/// do not report spurious undefined-function errors.
pub(super) fn analyze_custom_function(from: &parse::Function, scope: &mut Scope) -> CustomFunction {
    debug_assert_ne!(from.name(), MAIN_STR);
    assert!(
        scope.is_outside_function(),
        "Variables live only inside the function"
    );
    let mut seen_params = HashSet::new();

    let params = from
        .params()
        .iter()
        .map(|param| {
            if !seen_params.insert(param.identifier()) {
                scope.report(
                    Error::ParameterRedefined {
                        identifier: param.identifier().clone(),
                    }
                    .with_span(*param.span()),
                );
            }

            FunctionParam {
                identifier: param.identifier().clone(),
                ty: scope.resolve_or_never(param.ty(), from),
                span: *param.span(),
            }
        })
        .collect::<Arc<[FunctionParam]>>();
    let ret = from
        .ret()
        .as_ref()
        .map_or_else(ResolvedType::unit, |aliased| {
            scope.resolve_or_never(aliased, from)
        });

    let body = scope.in_function(|scope| {
        for param in params.iter() {
            scope.insert_variable(param.identifier().clone(), param.ty().clone());
        }
        Expression::analyze(from.body(), &ret, scope).map(Arc::new)
    });

    let body = body.map_err(|failure| scope.report(failure)).ok();
    CustomFunction {
        params,
        ret,
        body,
        span: *from.span(),
    }
}

fn analyze_main_function(from: &parse::Function, scope: &mut Scope) -> Result<Expression, Failure> {
    assert!(
        scope.is_outside_function(),
        "Variables live only inside the function"
    );
    let unit = ResolvedType::unit();

    if matches!(from.visibility(), Visibility::Public) {
        scope.report(Error::MainCannotBePublic.with_span(*from.span()));
    }

    if !from.params().is_empty() {
        return Err(Error::MainNoInputs).with_span(from)?;
    }

    if let Some(aliased) = from.ret() {
        let resolved = scope.resolve_or_never(aliased, from);
        if !resolved.compatible(&unit) {
            return Err(Error::MainNoOutput).with_span(from)?;
        }
    }

    scope.in_main(|scope| Expression::analyze(from.body(), &unit, scope))
}
