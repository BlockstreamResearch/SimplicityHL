mod compile;
mod error;
mod output;

use std::path::PathBuf;

use clap::builder::{PossibleValuesParser, TypedValueParser};
use clap::Parser;
use simplicityhl::{Target, UnstableFeature};

#[derive(Debug, Parser)]
#[command(
    name = env!("CARGO_BIN_NAME"),
    about = "\
        Compile the given SimplicityHL program and print the resulting Simplicity base64 string.\n\
        If a SimplicityHL witness is provided, then use it to satisfy the program."
)]
pub struct Cli {
    /// SimplicityHL program file to build
    #[arg(value_name = "PROGRAM_FILE")]
    prog_file: PathBuf,

    /// File containing the witness data
    #[arg(long = "wit", short = 'w', value_name = "WITNESS_FILE")]
    wit_file: Option<PathBuf>,

    /// File containing the arguments data
    #[arg(long = "args", short = 'a', value_name = "ARGUMENTS_FILE")]
    args_file: Option<PathBuf>,

    /// Include debug symbols in the output
    #[arg(long)]
    debug: bool,

    /// Output in JSON
    #[arg(long)]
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
