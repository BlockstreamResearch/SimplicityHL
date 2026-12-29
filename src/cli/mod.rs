mod compile;
mod error;
mod output;

use std::path::PathBuf;

use clap::builder::{PossibleValuesParser, TypedValueParser};
use clap::Parser;
use simplicityhl::{Target, UnstableFeature};

#[cfg(not(feature = "serde"))]
const SERDE_REQUIRED: &str = "--wit, --args and --json need the 'serde' feature";

/// Compile a SimplicityHL program and print the result in base64.
#[derive(Debug, Parser)]
#[command(name = env!("CARGO_BIN_NAME"))]
#[cfg_attr(not(feature = "serde"), command(after_help = SERDE_REQUIRED))]
pub struct Cli {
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
    pub json: bool,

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
        help = "Target platform for compilation"
    )]
    target: Target,
}

fn target_parser() -> impl TypedValueParser<Value = Target> {
    PossibleValuesParser::new(Target::ALL.map(Target::name)).map(|name| {
        Target::ALL
            .into_iter()
            .find(|target| target.name() == name)
            .expect("clap accepts only these names")
    })
}
