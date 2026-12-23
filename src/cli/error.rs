use std::io;

use simplicityhl::error::{should_color, DiagnosticManager};

#[derive(Debug)]
pub enum CliError {
    /// Printed after `Error: `.
    Message(String),
    /// Printed as is, because it can hold several errors.
    Program(String),
    Diagnostics(DiagnosticManager),
}

impl CliError {
    pub fn report(&self) {
        match self {
            Self::Message(message) => eprintln!("Error: {message}"),
            Self::Program(message) => eprintln!("{message}"),
            Self::Diagnostics(diagnostics) => {
                let stderr = io::stderr();
                let with_color = should_color(&stderr);

                diagnostics
                    .render(with_color, &mut stderr.lock())
                    .expect("writing to stderr");
            }
        }
    }
}
