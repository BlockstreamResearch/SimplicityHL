use std::fmt::Display;
use std::path::Path;
use std::sync::Arc;

use base64::engine::general_purpose::STANDARD;
use base64::Engine;
use simplicityhl::source::{CanonPath, CanonSourceFile};
use simplicityhl::version::SimcDirective;
use simplicityhl::{Arguments, TemplateAst, UnstableFeatures};
#[cfg(feature = "serde")]
use simplicityhl::{CompiledProgram, UnresolvedValues, WitnessValues};

use super::error::CliError;
use super::output::Output;
use super::Cli;

impl Cli {
    pub fn compile(&self) -> Result<Output, CliError> {
        #[cfg(not(feature = "serde"))]
        if self.wit_file.is_some() || self.args_file.is_some() || self.json {
            let message = "--wit, --args and --json need the 'serde' feature";
            return Err(CliError::Message(message.to_string()));
        }

        let main_path = CanonPath::canonicalize(&self.prog_file).map_err(CliError::Message)?;
        let main_text = read_file(main_path.as_path())?;
        // Entry file only.
        // TODO: report this as a warning through `DiagnosticManager`, in a later DIAG PR.
        if let Some(warning) = SimcDirective::missing_warning(&main_text) {
            eprintln!("Warning: {warning}");
        }

        // Argument values are resolved against the program's parameter types,
        // so the file is parsed here and resolved once the template is built.
        #[cfg(feature = "serde")]
        let unresolved_args = match &self.args_file {
            Some(path) => Some((path, read_values(path)?)),
            None => None,
        };

        let template = TemplateAst::from_file(
            CanonSourceFile::new(main_path, Arc::from(main_text)),
            &UnstableFeatures::new(self.unstable_features.iter().copied()),
            self.target.jet_hinter(),
        )
        .map_err(CliError::Diagnostics)?;

        #[cfg(feature = "serde")]
        let arguments = match unresolved_args {
            Some((path, values)) => values
                .resolve(template.parameters())
                .map_err(|error| file_error("Invalid value in", path, error))?,
            None => Arguments::default(),
        };
        #[cfg(not(feature = "serde"))]
        let arguments = Arguments::default();

        let compiled = template
            .instantiate(arguments, self.debug)
            .map_err(CliError::Program)?;
        let commit = compiled.commit();

        #[cfg(feature = "serde")]
        let witness = self.witness(&compiled)?;
        #[cfg(not(feature = "serde"))]
        let witness = None;

        let (program, witness) = match witness {
            Some(values) => {
                let satisfied = compiled.satisfy(values).map_err(CliError::Program)?;
                let (program, witness) = satisfied.redeem().to_vec_with_witness();
                (program, Some(witness))
            }
            None => (commit.to_vec_without_witness(), None),
        };

        let abi_meta = if self.abi {
            let abi_meta = compiled.generate_abi_meta().map_err(CliError::Program)?;
            Some(abi_meta)
        } else {
            None
        };

        Ok(Output {
            program: STANDARD.encode(program),
            witness: witness.map(|bytes| STANDARD.encode(bytes)),
            abi_meta,
            cmr: commit.cmr().to_string(),
            compiler_version: compiled.compiler_version(),
            target: self.target,
        })
    }

    #[cfg(feature = "serde")]
    fn witness(&self, compiled: &CompiledProgram) -> Result<Option<WitnessValues>, CliError> {
        let Some(path) = &self.wit_file else {
            return Ok(None);
        };

        read_values(path)?
            .resolve(compiled.witness_types())
            .map(Some)
            .map_err(|error| file_error("Invalid value in", path, error))
    }
}

fn read_file(path: &Path) -> Result<String, CliError> {
    std::fs::read_to_string(path).map_err(|error| file_error("Failed to read", path, error))
}

#[cfg(feature = "serde")]
fn read_values(path: &Path) -> Result<UnresolvedValues, CliError> {
    serde_json::from_str(&read_file(path)?)
        .map_err(|error| file_error("Failed to parse", path, error))
}

fn file_error(problem: &str, path: &Path, reason: impl Display) -> CliError {
    CliError::Message(format!("{problem} '{}': {reason}", path.display()))
}
