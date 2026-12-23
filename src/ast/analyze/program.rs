use std::collections::HashSet;
use std::sync::Arc;

use crate::error::{DiagnosticManager, Error, Span, WithSpan};
use crate::parse::{self, Visibility};
use crate::str::FunctionName;
use crate::types::{EnumInfo, EnumVariantInfo, ResolvedType, TypeConstructible};

use super::super::recovery::Failure;
use super::super::scope::{ModuleItem, ProgramAnalysis, ProgramItems, Scope};
use super::super::{CustomFunction, Expression, FunctionParam, JetHinter, Program};
use super::AbstractSyntaxTree;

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
        let (mut analysis, items) = ProgramAnalysis::for_program(from, jet_hinter);
        let main = Self::analyze_declarations(from, items, &mut analysis);
        analysis.try_into_program(main, diagnostics)
    }

    /// Analyze every declaration and return the body of the single main function.
    fn analyze_declarations(
        from: &parse::Program,
        items: ProgramItems<'_>,
        analysis: &mut ProgramAnalysis,
    ) -> Result<Expression, Failure> {
        let mut main = None;
        for declaration in items.in_dependency_order(analysis) {
            let mut scope = analysis.scope(&declaration);
            match declaration.item {
                ModuleItem::Function(pending, decl) => {
                    let function = analyze_custom_function(decl, &mut scope);
                    analysis.define_function(pending, function);
                }
                ModuleItem::TypeAlias(pending, decl) => {
                    let resolved = scope.resolve_or_never(decl.ty(), decl);
                    analysis.define_type(pending, resolved);
                }
                ModuleItem::Enum(pending, decl) => {
                    let resolved = analyze_enum(decl, &mut scope);
                    analysis.define_type(pending, resolved);
                }
                ModuleItem::Main(decl) => {
                    // A duplicate is still analyzed, so that the errors in its body are reported.
                    if main.is_some() {
                        let name = FunctionName::main();
                        scope.report(Error::FunctionRedefined { name }.with_span(*decl.span()));
                    }
                    main = Some(analyze_main_function(decl, &mut scope).map_err(|failure| {
                        scope.report(failure);
                        Failure::Reported
                    }));
                }
                ModuleItem::MisplacedMain(decl) => {
                    scope.report(Error::MainOutOfEntryFile.with_span(*decl.span()));
                    analyze_custom_function(decl, &mut scope);
                }
            }
        }

        let Some(main) = main else {
            return Err(Error::MainRequired).with_span(from)?;
        };
        main
    }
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
fn analyze_custom_function(from: &parse::Function, scope: &mut Scope) -> CustomFunction {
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

    for param in params.iter() {
        scope.insert_variable(param.identifier().clone(), param.ty().clone());
    }
    let body = Expression::analyze(from.body(), &ret, scope).map(Arc::new);
    let body = body.map_err(|failure| scope.report(failure)).ok();
    CustomFunction {
        params,
        ret,
        body,
        span: *from.span(),
    }
}

fn analyze_main_function(from: &parse::Function, scope: &mut Scope) -> Result<Expression, Failure> {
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

    Expression::analyze(from.body(), &unit, scope)
}
