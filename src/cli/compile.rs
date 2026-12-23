use std::io;

use base64::display::Base64Display;
use base64::engine::general_purpose::STANDARD;
use simplicityhl::error::should_color;
use simplicityhl::source::{CanonPath, CanonSourceFile};
use simplicityhl::version::SimcDirective;
use simplicityhl::{TemplateAst, UnstableFeatures};

use super::output::Output;
use super::Cli;

impl Cli {
    pub fn compile(&self) -> Result<Output, Box<dyn std::error::Error>> {
        #[cfg(not(feature = "serde"))]
        if self.wit_file.is_some() || self.args_file.is_some() || self.json {
            return Err("--wit, --args and --json need the 'serde' feature".into());
        }

        let main_path = CanonPath::canonicalize(&self.prog_file)?;
        let main_text = std::fs::read_to_string(main_path.as_path()).map_err(|e| e.to_string())?;
        // Entry file only.
        // TODO: report this as a warning through `DiagnosticManager`, in a later DIAG PR.
        if let Some(warning) = SimcDirective::missing_warning(&main_text) {
            eprintln!("Warning: {warning}");
        }
        let unstable_features = UnstableFeatures::new(self.unstable_features.iter().copied());

        // Argument values are resolved against the program's parameter types,
        // so the file is parsed here and resolved once the template is built.
        #[cfg(feature = "serde")]
        let unresolved_args: Option<simplicityhl::UnresolvedValues> = match &self.args_file {
            None => None,
            Some(args_file) => {
                let args_text = std::fs::read_to_string(args_file).map_err(|e| e.to_string())?;
                Some(serde_json::from_str(&args_text)?)
            }
        };

        let source = CanonSourceFile::new(main_path.clone(), std::sync::Arc::from(main_text));
        let template =
            match TemplateAst::from_file(source, &unstable_features, self.target.jet_hinter()) {
                Ok(program) => program,
                Err(diags) => {
                    let stderr = io::stderr();
                    let with_color = should_color(&stderr);
                    let mut lock = stderr.lock();

                    diags
                        .render(with_color, &mut lock)
                        .expect("writing to stderr");
                    std::process::exit(1);
                }
            };

        #[cfg(feature = "serde")]
        let args_opt: simplicityhl::Arguments = match unresolved_args {
            None => simplicityhl::Arguments::default(),
            Some(unresolved) => unresolved.resolve(template.parameters())?,
        };
        #[cfg(not(feature = "serde"))]
        let args_opt = simplicityhl::Arguments::default();

        let compiled = match template.instantiate(args_opt, self.debug) {
            Ok(program) => program,
            Err(e) => {
                eprintln!("{e}");
                std::process::exit(1);
            }
        };

        #[cfg(feature = "serde")]
        let witness_opt = self
            .wit_file
            .as_ref()
            .map(|wit_file| -> Result<simplicityhl::WitnessValues, String> {
                let wit_text = std::fs::read_to_string(wit_file).map_err(|e| e.to_string())?;
                let unresolved = serde_json::from_str::<simplicityhl::UnresolvedValues>(&wit_text)
                    .map_err(|e| e.to_string())?;
                unresolved.resolve(compiled.witness_types())
            })
            .transpose()?;
        #[cfg(not(feature = "serde"))]
        let witness_opt = None;

        let (program_bytes, witness_bytes) = match witness_opt {
            Some(witness) => {
                let satisfied = match compiled.satisfy(witness) {
                    Ok(s) => s,
                    Err(e) => {
                        eprintln!("{e}");
                        std::process::exit(1);
                    }
                };
                let (program_bytes, witness_bytes) = satisfied.redeem().to_vec_with_witness();
                (program_bytes, Some(witness_bytes))
            }
            None => {
                let program_bytes = compiled.commit().to_vec_without_witness();
                (program_bytes, None)
            }
        };

        let abi_opt = if self.abi {
            Some(compiled.generate_abi_meta()?)
        } else {
            None
        };

        let cmr_hex = compiled.commit().cmr().to_string();
        Ok(Output {
            program: Base64Display::new(&program_bytes, &STANDARD).to_string(),
            witness: witness_bytes.map(|bytes| Base64Display::new(&bytes, &STANDARD).to_string()),
            abi_meta: abi_opt,
            cmr: cmr_hex,
            compiler_version: compiled.compiler_version(),
            target: self.target,
        })
    }
}
