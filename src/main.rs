mod cli;

use std::process::ExitCode;

use clap::Parser;

use crate::cli::Cli;

fn main() -> ExitCode {
    let cli = Cli::parse();
    let output = match cli.compile() {
        Ok(output) => output,
        Err(error) => {
            error.report();
            return ExitCode::FAILURE;
        }
    };

    #[cfg(feature = "serde")]
    if cli.json {
        let json = serde_json::to_string(&output).expect("all keys are strings");
        println!("{json}");
        return ExitCode::SUCCESS;
    }

    println!("{output}");

    ExitCode::SUCCESS
}
