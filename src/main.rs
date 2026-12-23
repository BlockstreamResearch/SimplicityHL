mod cli;

use clap::Parser;

use crate::cli::Cli;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let cli = Cli::parse();
    let output = cli.compile()?;

    #[cfg(feature = "serde")]
    if cli.json {
        println!("{}", serde_json::to_string(&output)?);
        return Ok(());
    }

    println!("{output}");

    Ok(())
}
