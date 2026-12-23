mod enums;
mod imports;
mod item_order;
#[cfg(feature = "fmt")]
mod literals;
mod modules;
mod multi_error;
mod scope_resolution;
mod values;

use crate::ast::{ElementsJetHinter, Program};
use crate::driver::tests::build_crate;
use crate::error::DiagnosticManager;
use crate::{TemplateAst, UnstableFeatures};

fn template(src: &str) -> Result<TemplateAst, DiagnosticManager> {
    TemplateAst::new_with_unstable(src, &UnstableFeatures::all(), Box::new(ElementsJetHinter))
}

pub(super) fn analyze(src: &str) -> Result<(), String> {
    template(src).map(|_| ()).map_err(|e| e.to_string())
}

pub(super) fn analyze_multifile(files: Vec<(&str, &str)>) -> Result<(), String> {
    let (driver_program, mut diagnostics) = build_crate(&files);

    let Some(driver_program) = driver_program else {
        return Err(diagnostics.render_to_string());
    };

    match Program::analyze(
        &driver_program,
        Box::new(ElementsJetHinter),
        &mut diagnostics,
    ) {
        Some(_) if !diagnostics.has_errors() => Ok(()),
        _ => Err(diagnostics
            .diagnostics()
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("\n")),
    }
}
