use std::fmt;

use simplicityhl::{AbiMeta, Target};

/// The compilation output.
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct Output {
    /// Simplicity program result, base64 encoded.
    pub program: String,
    /// Simplicity witness result, base64 encoded, if the .wit file was provided.
    pub witness: Option<String>,
    /// Simplicity program ABI metadata to the program which the user provides.
    pub abi_meta: Option<AbiMeta>,
    /// Commitment Merkle Root (CMR) of the program, hex encoded.
    pub cmr: String,
    /// Version of the compiler that produced this output. Different compiler
    /// versions can produce different CMRs from the same source, so the version
    /// travels with the artifact as metadata (it is not part of the program).
    pub compiler_version: &'static str,
    /// Compilation target used to select the jet set. Different targets can
    /// produce different CMRs from the same source and compiler version.
    pub target: Target,
}

impl fmt::Display for Output {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "Program:\n{}", self.program)?;
        writeln!(f, "CMR:\n{}", self.cmr)?;
        writeln!(f, "Compiler version:\n{}", self.compiler_version)?;
        writeln!(f, "Target:\n{}", self.target)?;
        if let Some(witness) = &self.witness {
            writeln!(f, "Witness:\n{}", witness)?;
        }
        if let Some(abi_meta) = &self.abi_meta {
            writeln!(f, "ABI meta:\n{:?}", abi_meta)?;
        }
        Ok(())
    }
}
