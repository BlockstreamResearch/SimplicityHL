mod cli;

use base64::display::Base64Display;
use base64::engine::general_purpose::STANDARD;
use clap::builder::{PossibleValuesParser, TypedValueParser};
use clap::Parser;

use simplicityhl::error::should_color;
use simplicityhl::version::SimcDirective;
use simplicityhl::{source::CanonPath, source::CanonSourceFile, Target, TemplateAst};
use simplicityhl::{UnstableFeature, UnstableFeatures};
use std::io;
use std::path::PathBuf;

use crate::cli::Output;

const TARGET_HELP: &str = "Target platform for compilation";
#[cfg(not(feature = "serde"))]
const SERDE_REQUIRED: &str = "--wit, --args and --json need the 'serde' feature";

/// Compile a SimplicityHL program and print the result in base64.
#[derive(Debug, Parser)]
#[command(name = env!("CARGO_BIN_NAME"))]
#[cfg_attr(not(feature = "serde"), command(after_help = SERDE_REQUIRED))]
struct Cli {
    /// SimplicityHL program file to build
    #[arg(value_name = "PROGRAM_FILE")]
    prog_file: PathBuf,

    /// Satisfy the program with witness data from this file
    #[arg(long = "wit", short = 'w', value_name = "WITNESS_FILE")]
    #[cfg_attr(not(feature = "serde"), arg(hide = true))]
    wit_file: Option<PathBuf>,

    /// File containing the arguments data
    #[arg(long = "args", short = 'a', value_name = "ARGUMENTS_FILE")]
    #[cfg_attr(not(feature = "serde"), arg(hide = true))]
    args_file: Option<PathBuf>,

    /// Include debug symbols in the output
    #[arg(long)]
    debug: bool,

    /// Output in JSON
    #[arg(long)]
    #[cfg_attr(not(feature = "serde"), arg(hide = true))]
    json: bool,

    /// Additional ABI .simf contract types
    #[arg(long)]
    abi: bool,

    #[arg(
        long = "unstable-feature",
        short = 'Z',
        value_name = "FEATURE",
        help = UnstableFeature::help_message()
    )]
    unstable_features: Vec<UnstableFeature>,

    #[arg(
        long,
        short = 't',
        value_parser = target_parser(),
        default_value_t = Target::default(),
        help = TARGET_HELP
    )]
    target: Target,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let cli = Cli::parse();

    #[cfg(not(feature = "serde"))]
    if cli.wit_file.is_some() || cli.args_file.is_some() || cli.json {
        return Err(SERDE_REQUIRED.into());
    }

    let main_path = CanonPath::canonicalize(&cli.prog_file)?;
    let main_text = std::fs::read_to_string(main_path.as_path()).map_err(|e| e.to_string())?;
    // Entry file only.
    if let Some(warning) = SimcDirective::missing_warning(&main_text) {
        eprintln!("Warning: {warning}");
    }
    let unstable_features = UnstableFeatures::new(cli.unstable_features.iter().copied());

    // Argument values are resolved against the program's parameter types,
    // so the file is parsed here and resolved once the template is built.
    #[cfg(feature = "serde")]
    let unresolved_args: Option<simplicityhl::UnresolvedValues> = match &cli.args_file {
        None => None,
        Some(args_file) => {
            let args_text = std::fs::read_to_string(args_file).map_err(|e| e.to_string())?;
            Some(serde_json::from_str(&args_text)?)
        }
    };

    let source = CanonSourceFile::new(main_path.clone(), std::sync::Arc::from(main_text));
    let template = match TemplateAst::from_file(source, &unstable_features, cli.target.jet_hinter())
    {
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

    let compiled = match template.instantiate(args_opt, cli.debug) {
        Ok(program) => program,
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(1);
        }
    };

    #[cfg(feature = "serde")]
    let witness_opt = cli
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

    let abi_opt = if cli.abi {
        Some(compiled.generate_abi_meta()?)
    } else {
        None
    };

    let cmr_hex = compiled.commit().cmr().to_string();
    let output = Output {
        program: Base64Display::new(&program_bytes, &STANDARD).to_string(),
        witness: witness_bytes.map(|bytes| Base64Display::new(&bytes, &STANDARD).to_string()),
        abi_meta: abi_opt,
        cmr: cmr_hex,
        compiler_version: compiled.compiler_version(),
        target: cli.target,
    };

    #[cfg(feature = "serde")]
    if cli.json {
        println!("{}", serde_json::to_string(&output)?);
        return Ok(());
    }

    println!("{}", output);

    Ok(())
}

fn target_parser() -> impl TypedValueParser<Value = Target> {
    PossibleValuesParser::new(Target::ALL.map(Target::name)).map(|name| {
        Target::ALL
            .into_iter()
            .find(|target| target.name() == name)
            .expect("clap accepts only these names")
    })
}
