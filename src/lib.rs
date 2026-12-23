//! Library for parsing and compiling SimplicityHL

pub mod array;
pub mod ast;
pub mod compile;
pub mod debug;
#[cfg(feature = "docs")]
pub mod docs;
pub mod driver;
pub mod dummy_env;
pub mod error;
pub mod jet;
pub mod lexer;
pub mod named;
pub mod num;
pub mod parse;
pub mod pattern;
pub mod source;
mod template_program;
pub mod unstable;

#[cfg(all(test, feature = "serde"))]
mod error_cases;
#[cfg(feature = "serde")]
mod serde;
pub mod str;
#[cfg(test)]
pub mod test_utils;
pub mod tracker;
pub mod types;
pub mod value;
pub mod version;
mod witness;

use std::sync::Arc;

use simplicity::jet::elements::ElementsEnv;
use simplicity::jet::JetEnvironment;
use simplicity::{CommitNode, RedeemNode};

pub extern crate either;
pub extern crate simplicity;
pub use simplicity::elements;

use crate::debug::DebugSymbols;
use crate::driver::{CrateLoader, SourceMap, MAIN_MODULE};
use crate::error::DiagnosticManager;
use crate::parse::ParseFromStrWithErrors;
use crate::source::CanonSourceFile;
pub use crate::template_program::{TemplateProgram, TemplateProgramWitness};
pub use crate::types::ResolvedType;
pub use crate::unstable::{UnstableFeature, UnstableFeatures};
pub use crate::value::Value;
#[cfg(feature = "serde")]
pub use crate::witness::UnresolvedValues;
pub use crate::witness::WitnessNameToValueMap;
pub use crate::witness::{Arguments, Parameters, WitnessTypes, WitnessValues};

/// The template of a SimplicityHL program.
///
/// A template has parameterized values that need to be supplied with arguments.
#[derive(Debug)]
pub struct TemplateAst {
    simfony: ast::Program,
    file: Arc<str>,
    jet_hinter: Box<dyn ast::JetHinter>,
    diagnostics: DiagnosticManager,
    resolved_program: parse::Program,
}

impl TemplateAst {
    /// Flatten a crate by replacing each `mod x;` with `mod x { ... }`.
    ///
    /// The compiler uses the entry text in `source` and reads module files
    /// relative to the entry file's directory.
    ///
    /// The program is not analyzed, so a program that would not compile can still be flattened.
    ///
    /// ## Errors
    ///
    /// - A file cannot be parsed, its version directive does not accept this
    ///   compiler, or it uses an unstable feature that is not enabled.
    /// - A module file cannot be loaded or its declaration was skipped as a duplicate.
    /// - The root file does not define `fn main` at its top level.
    pub fn flatten(
        source: CanonSourceFile,
        unstable_features: &UnstableFeatures,
    ) -> Result<String, DiagnosticManager> {
        let loaded = CrateLoader::build_program(source, unstable_features);
        let mut diagnostics = loaded.diagnostics;
        let (Some(resolved_program), false) = (loaded.program, diagnostics.has_errors()) else {
            return Err(diagnostics);
        };

        if !loaded.skipped_duplicates.is_empty() {
            diagnostics.extend(loaded.skipped_duplicates);
            return Err(diagnostics);
        }

        // Flattening skips semantic analysis, including its entry point check.
        if !resolved_program
            .items()
            .iter()
            .any(|item| matches!(item, parse::Item::Function(f) if f.name() == driver::MAIN_STR))
        {
            diagnostics.push(error::Diagnostic::global(error::Error::CannotParse {
                msg: error::Error::MainOutOfEntryFile.to_string(),
            }));
            return Err(diagnostics);
        }

        Ok(resolved_program.to_string())
    }

    /// Parse the template of a SimplicityHL program from the root file of its crate.
    ///
    /// The compiler uses the entry text in `source` and reads module files
    /// relative to the entry file's directory.
    ///
    /// ## Errors
    ///
    /// A module file cannot be loaded or the crate is not a valid SimplicityHL program.
    pub fn from_file(
        source: CanonSourceFile,
        unstable_features: &UnstableFeatures,
        jet_hinter: Box<dyn ast::JetHinter>,
    ) -> Result<Self, DiagnosticManager> {
        let file = source.content();
        let loaded = CrateLoader::build_program(source, unstable_features);
        Self::from_parsed(file, loaded.program, loaded.diagnostics, jet_hinter)
    }

    fn from_parsed(
        file: Arc<str>,
        program: Option<parse::Program>,
        mut diagnostics: DiagnosticManager,
        jet_hinter: Box<dyn ast::JetHinter>,
    ) -> Result<Self, DiagnosticManager> {
        let Some(resolved_program) = program else {
            return Err(diagnostics);
        };

        // Analyze independent items even if some module files failed to load.
        let Some(simfony) =
            ast::Program::analyze(&resolved_program, jet_hinter.clone_box(), &mut diagnostics)
        else {
            return Err(diagnostics);
        };
        if diagnostics.has_errors() {
            return Err(diagnostics);
        }

        Ok(Self {
            simfony,
            file,
            jet_hinter,
            diagnostics,
            resolved_program,
        })
    }

    /// Parse the template of a SimplicityHL program.
    ///
    /// ## Errors
    ///
    /// The string is not a valid SimplicityHL program.
    pub fn new<Str: Into<Arc<str>>>(
        s: Str,
        jet_hinter: Box<dyn ast::JetHinter>,
    ) -> Result<Self, DiagnosticManager> {
        Self::new_with_unstable(s, &UnstableFeatures::none(), jet_hinter)
    }

    /// Like [`new`](Self::new), but rejects any unstable feature used by the
    /// program that is not enabled in `unstable_features`.
    pub fn new_with_unstable<Str: Into<Arc<str>>>(
        s: Str,
        unstable_features: &UnstableFeatures,
        jet_hinter: Box<dyn ast::JetHinter>,
    ) -> Result<Self, DiagnosticManager> {
        let mut diagnostics = DiagnosticManager::default();
        let file = s.into();

        let program = parse::Program::parse_from_str_with_errors(
            MAIN_MODULE,
            &file,
            unstable_features,
            &mut diagnostics,
        );
        Self::from_parsed(file, program, diagnostics, jet_hinter)
    }

    /// Access the parameters of the program.
    pub fn parameters(&self) -> &Parameters {
        self.simfony.parameters()
    }

    /// The version of the compiler that produced this program — this crate's version.
    /// Meaningful for consumers that hold programs from multiple linked compiler
    /// versions (different compiler versions can produce different CMRs from the
    /// same source); the version itself is metadata and is not part of the program.
    pub fn compiler_version(&self) -> &'static str {
        version::SimcDirective::current_version()
    }

    /// Access the witness types of the program.
    pub fn witness_types(&self) -> &WitnessTypes {
        self.simfony.witness_types()
    }

    /// Instantiate the template program with the given `arguments`.
    ///
    /// ## Errors
    ///
    /// The arguments are not consistent with the parameters of the program.
    /// Use [`TemplateAst::parameters`] to see which parameters the program has.
    pub fn instantiate(
        &self,
        arguments: Arguments,
        include_debug_symbols: bool,
    ) -> Result<CompiledProgram, String> {
        // This function returns Result<_, String> and its neighbors do not carry a
        // DiagnosticManager, so we mint a local one to collect all witness mismatches,
        // then render it to a message on failure.
        let mut diagnostics = DiagnosticManager::new();
        arguments.is_consistent(self.simfony.parameters(), &mut diagnostics);
        if diagnostics.has_errors() {
            return Err(diagnostics.to_string());
        }

        let commit = self.simfony.compile(
            arguments.shallow_clone(),
            include_debug_symbols,
            self.jet_hinter.clone_box(),
        )?;

        let debug_symbols = match self.diagnostics.sources() {
            Some(sources) => self.simfony.debug_symbols_from_sources(sources),
            None => self.simfony.debug_symbols(self.file.as_ref()),
        };

        Ok(CompiledProgram {
            debug_symbols,
            simplicity: commit.instantiate(arguments),
            witness_types: self.simfony.witness_types().shallow_clone(),
            parameter_types: self.simfony.parameters().shallow_clone(),
        })
    }

    pub fn generate_abi_meta(&self) -> Result<AbiMeta, String> {
        Ok(AbiMeta {
            witness_types: self.simfony.witness_types().shallow_clone(),
            param_types: self.parameters().shallow_clone(),
        })
    }

    pub fn source_map(&self) -> Option<&SourceMap> {
        self.diagnostics.sources()
    }

    pub fn diagnostics(&self) -> &DiagnosticManager {
        &self.diagnostics
    }

    pub fn resolved_program(&self) -> &parse::Program {
        &self.resolved_program
    }
}

/// A SimplicityHL program, compiled to Simplicity.
#[derive(Clone, Debug)]
pub struct CompiledProgram {
    simplicity: Arc<named::CommitNode>,
    witness_types: WitnessTypes,
    debug_symbols: DebugSymbols,
    parameter_types: Parameters,
}

impl CompiledProgram {
    /// Parse and compile a SimplicityHL program from the root file of its crate.
    ///
    /// The compiler uses the entry text in `source` and reads module files
    /// relative to the entry file's directory.
    ///
    /// ## See
    ///
    /// - [`TemplateAst::from_file`]
    /// - [`TemplateAst::instantiate`]
    pub fn from_file(
        source: CanonSourceFile,
        unstable_features: &UnstableFeatures,
        arguments: Arguments,
        include_debug_symbols: bool,
        jet_hinter: Box<dyn ast::JetHinter>,
    ) -> Result<Self, String> {
        TemplateAst::from_file(source, unstable_features, jet_hinter.clone_box())
            .map_err(|diagnostics| diagnostics.render_to_string())
            .and_then(|template| template.instantiate(arguments, include_debug_symbols))
    }

    /// Parse and compile a SimplicityHL program from the given string.
    ///
    /// ## See
    ///
    /// - [`TemplateAst::new`]
    /// - [`TemplateAst::instantiate`]
    pub fn new<Str: Into<Arc<str>>>(
        s: Str,
        arguments: Arguments,
        include_debug_symbols: bool,
        jet_hinter: Box<dyn ast::JetHinter>,
    ) -> Result<Self, String> {
        Self::new_with_unstable(
            s,
            &UnstableFeatures::none(),
            arguments,
            include_debug_symbols,
            jet_hinter,
        )
    }

    /// Like [`new`](Self::new), but rejects any unstable feature used by the
    /// program that is not enabled in `unstable_features`.
    pub fn new_with_unstable<Str: Into<Arc<str>>>(
        s: Str,
        unstable_features: &UnstableFeatures,
        arguments: Arguments,
        include_debug_symbols: bool,
        jet_hinter: Box<dyn ast::JetHinter>,
    ) -> Result<Self, String> {
        TemplateAst::new_with_unstable(s, unstable_features, jet_hinter.clone_box())
            .map_err(|error| error.to_string())
            .and_then(|template| template.instantiate(arguments, include_debug_symbols))
    }

    /// Access the debug symbols for the Simplicity target code.
    pub fn debug_symbols(&self) -> &DebugSymbols {
        &self.debug_symbols
    }

    /// Access the Simplicity target code, without witness data.
    pub fn commit(&self) -> Arc<CommitNode> {
        named::forget_names(&self.simplicity)
    }

    /// The version of the compiler that produced this program — this crate's version.
    /// See [`TemplateAst::compiler_version`].
    pub fn compiler_version(&self) -> &'static str {
        version::SimcDirective::current_version()
    }

    /// Access the witness types declared by the program.
    pub fn witness_types(&self) -> &WitnessTypes {
        &self.witness_types
    }

    /// Satisfy the SimplicityHL program with the given `witness_values`.
    ///
    /// ## Errors
    ///
    /// - Witness values have a different type than declared in the SimplicityHL program.
    /// - There are missing witness values.
    pub fn satisfy(&self, witness_values: WitnessValues) -> Result<SatisfiedProgram, String> {
        let simplicity_redeem = self.populate_witnesses(witness_values)?;

        Ok(SatisfiedProgram {
            simplicity: simplicity_redeem,
            debug_symbols: self.debug_symbols.clone(),
        })
    }

    /// Satisfy the SimplicityHL program with the given `witness_values`.
    /// If `env` is `None`, the program is not pruned, otherwise it is pruned with the given environment.
    ///
    /// ## Errors
    ///
    /// - Witness values have a different type than declared in the SimplicityHL program.
    /// - There are missing witness values.
    /// - Pruning fails, see [`CompiledProgram::satisfy_and_prune`].
    pub fn satisfy_with_env(
        &self,
        witness_values: WitnessValues,
        env: Option<&ElementsEnv<Arc<elements::Transaction>>>,
    ) -> Result<SatisfiedProgram, String> {
        match env {
            Some(env) => self.satisfy_and_prune(witness_values, env),
            None => self.satisfy(witness_values),
        }
    }

    /// Satisfy the SimplicityHL program with the given `witness_values` and
    /// prune it in the transaction environment `env`, such as an `ElementsEnv` or a `BitcoinEnv`.
    ///
    /// ## Errors
    ///
    /// - Witness values have a different type than declared in the SimplicityHL program.
    /// - There are missing witness values.
    /// - The program fails in `env`.
    /// - `env` is for a different jet set than the one the program was compiled with.
    pub fn satisfy_and_prune<JE: JetEnvironment>(
        &self,
        witness_values: WitnessValues,
        env: &JE,
    ) -> Result<SatisfiedProgram, String> {
        let simplicity_redeem = self
            .populate_witnesses(witness_values)?
            .prune(env)
            .map_err(|e| e.to_string())?;

        Ok(SatisfiedProgram {
            simplicity: simplicity_redeem,
            debug_symbols: self.debug_symbols.clone(),
        })
    }

    fn populate_witnesses(&self, witness_values: WitnessValues) -> Result<Arc<RedeemNode>, String> {
        // This function returns Result<_, String> and its neighbors do not carry a
        // DiagnosticManager, so we mint a local one to collect all witness mismatches,
        // then render it to a message on failure.
        let mut diagnostics = DiagnosticManager::new();
        witness_values.is_consistent(&self.witness_types, &mut diagnostics);

        if diagnostics.has_errors() {
            return Err(diagnostics.to_string());
        }

        named::populate_witnesses(&self.simplicity, witness_values)
    }

    pub fn generate_abi_meta(&self) -> Result<AbiMeta, String> {
        Ok(AbiMeta {
            witness_types: self.witness_types.shallow_clone(),
            param_types: self.parameter_types.shallow_clone(),
        })
    }
}

/// ABI metadata of a program: the types of its witnesses and parameters.
///
/// The in-memory form is complete: enum-typed entries carry their full
/// [`types::EnumInfo`] definition, including variants, payload types, and
/// declaration order (which determines the wire encoding).
///
/// The serialized JSON form is **not self-contained for enums**: an enum
/// type serializes as its declared name only. A consumer holding just the
/// JSON ABI cannot enumerate an enum's variants, validate or encode enum
/// witness values, or detect a variant reordering (which changes the wire
/// encoding and the CMR while leaving the ABI text identical). Such
/// consumers need the program source or another artifact carrying the enum
/// schema.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AbiMeta {
    pub witness_types: WitnessTypes,
    pub param_types: Parameters,
}

/// A SimplicityHL program, compiled to Simplicity and satisfied with witness data.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SatisfiedProgram {
    simplicity: Arc<RedeemNode>,
    debug_symbols: DebugSymbols,
}

impl SatisfiedProgram {
    /// Parse, compile and satisfy a SimplicityHL program from the given string.
    ///
    /// ## See
    ///
    /// - [`TemplateAst::new`]
    /// - [`TemplateAst::instantiate`]
    /// - [`CompiledProgram::satisfy`]
    pub fn new<Str: Into<Arc<str>>>(
        s: Str,
        arguments: Arguments,
        witness_values: WitnessValues,
        include_debug_symbols: bool,
        jet_hinter: Box<dyn ast::JetHinter>,
    ) -> Result<Self, String> {
        Self::new_with_unstable(
            s,
            &UnstableFeatures::none(),
            arguments,
            witness_values,
            include_debug_symbols,
            jet_hinter,
        )
    }

    /// Like [`new`](Self::new), but rejects any unstable feature used by the
    /// program that is not enabled in `unstable_features`.
    pub fn new_with_unstable<Str: Into<Arc<str>>>(
        s: Str,
        unstable_features: &UnstableFeatures,
        arguments: Arguments,
        witness_values: WitnessValues,
        include_debug_symbols: bool,
        jet_hinter: Box<dyn ast::JetHinter>,
    ) -> Result<Self, String> {
        let compiled = CompiledProgram::new_with_unstable(
            s,
            unstable_features,
            arguments,
            include_debug_symbols,
            jet_hinter,
        )?;
        compiled.satisfy(witness_values)
    }

    /// Access the Simplicity target code, including witness data.
    pub fn redeem(&self) -> &Arc<RedeemNode> {
        &self.simplicity
    }

    /// Access the debug symbols for the Simplicity target code.
    pub fn debug_symbols(&self) -> &DebugSymbols {
        &self.debug_symbols
    }
}

/// Recursively implement [`PartialEq`], [`Eq`] and [`std::hash::Hash`]
/// using selected members of a given type. The type must have a getter
/// method for each selected member.
#[macro_export]
macro_rules! impl_eq_hash {
    ($ty: ident; $($member: ident),*) => {
        impl PartialEq for $ty {
            fn eq(&self, other: &Self) -> bool {
                true $(&& self.$member() == other.$member())*
            }
        }

        impl Eq for $ty {}

        impl std::hash::Hash for $ty {
            fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
                $(self.$member().hash(state);)*
            }
        }
    };

    ($ty:ident < $($gen:ident),+ > ; $($member:ident),*) => {
        impl<$($gen),+> PartialEq for $ty<$($gen),+>
        where
            $($gen: PartialEq,)+
        {
            fn eq(&self, other: &Self) -> bool {
                true $(&& self.$member() == other.$member())*
            }
        }

        impl<$($gen),+> Eq for $ty<$($gen),+>
        where
            $($gen: Eq,)+
        {}

        impl<$($gen),+> std::hash::Hash for $ty<$($gen),+>
        where
            $($gen: std::hash::Hash,)+
        {
            fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
                $(self.$member().hash(state);)*
            }
        }
    };
}

/// Helper trait for implementing [`arbitrary::Arbitrary`] for recursive structures.
///
/// [`ArbitraryRec::arbitrary_rec`] allows the caller to set a budget that is decreased every time
/// the generated structure gets deeper. The maximum depth of the generated structure is equal to
/// the initial budget. The budget prevents the generated structure from becoming too deep, which
/// could cause issues in the code that processes these structures.
///
/// <https://github.com/rust-fuzz/arbitrary/issues/78>
#[cfg(feature = "arbitrary")]
trait ArbitraryRec: Sized {
    /// Generate a recursive structure from unstructured data.
    ///
    /// Generate leaves or parents when the budget is positive.
    /// Generate only leaves when the budget is zero.
    ///
    /// ## Implementation
    ///
    /// Recursive calls of [`arbitrary_rec`] must decrease the budget by one.
    fn arbitrary_rec(u: &mut arbitrary::Unstructured, budget: usize) -> arbitrary::Result<Self>;
}

/// Helper trait for implementing [`arbitrary::Arbitrary`] for typed structures.
///
/// [`arbitrary::Arbitrary`] is intended to produce well-formed values.
/// Structures with an internal type should be generated in a well-typed fashion.
///
/// [`arbitrary::Arbitrary`] can be implemented for a typed structure as follows:
/// 1. Generate the type via [`arbitrary::Arbitrary`].
/// 2. Generate the structure via [`ArbitraryOfType::arbitrary_of_type`].
#[cfg(feature = "arbitrary")]
pub trait ArbitraryOfType: Sized {
    /// Internal type of the structure.
    type Type;

    /// Generate a structure of the given type.
    fn arbitrary_of_type(
        u: &mut arbitrary::Unstructured,
        ty: &Self::Type,
    ) -> arbitrary::Result<Self>;
}

#[cfg(test)]
pub(crate) mod tests {
    use crate::ast::{BitcoinJetHinter, CoreJetHinter, ElementsJetHinter, JetHinter};
    use crate::parse::ParseFromStr;
    use crate::source::CanonPath;
    use crate::str::Identifier;
    use crate::test_utils::TempWorkspace;
    use base64::display::Base64Display;
    use base64::engine::general_purpose::STANDARD;
    use simplicity::BitMachine;
    use std::borrow::Cow;
    use std::path::{Path, PathBuf};

    use crate::*;

    pub(crate) const MAIN: &str = "main.simf";

    /// Compare the crate and its flattened form with and without debug symbols.
    pub fn flatten_and_check_cmr(prog_path: &Path, features: &UnstableFeatures) -> String {
        let program_text = std::fs::read_to_string(prog_path).unwrap();
        let source = CanonSourceFile::new(
            CanonPath::canonicalize(prog_path).unwrap(),
            Arc::from(program_text),
        );

        let flattened = TemplateAst::flatten(source.clone(), features)
            .unwrap_or_else(|error| panic!("{error}"));

        for debug_symbols in [false, true] {
            let files = CompiledProgram::from_file(
                source.clone(),
                features,
                Arguments::default(),
                debug_symbols,
                Box::new(ElementsJetHinter::new()),
            )
            .unwrap();
            let single = CompiledProgram::new_with_unstable(
                flattened.as_str(),
                features,
                Arguments::default(),
                debug_symbols,
                Box::new(ElementsJetHinter::new()),
            )
            .unwrap();
            assert_eq!(files.witness_types(), single.witness_types(), "{flattened}");
            assert_eq!(
                files.commit().cmr(),
                single.commit().cmr(),
                "debug symbols: {debug_symbols}\n{flattened}"
            );
        }
        flattened
    }

    pub(crate) struct TestCase<T> {
        program: T,
        lock_time: elements::LockTime,
        sequence: elements::Sequence,
        include_fee_output: bool,
    }

    impl TestCase<TemplateAst> {
        pub fn template_file<P: AsRef<Path>>(program_file_path: P) -> Self {
            Self::template_file_with_unstable(program_file_path, UnstableFeatures::none())
        }

        pub fn template_file_with_unstable<P: AsRef<Path>>(
            program_file_path: P,
            unstable_features: UnstableFeatures,
        ) -> Self {
            let program_text = std::fs::read_to_string(program_file_path).unwrap();
            Self::template_text_with_unstable(Cow::Owned(program_text), unstable_features)
        }

        pub fn template_crate_with_unstable(
            prog_path: &Path,
            unstable_features: UnstableFeatures,
        ) -> Self {
            let program_text = std::fs::read_to_string(prog_path).unwrap();
            let source = CanonSourceFile::new(
                CanonPath::canonicalize(prog_path).unwrap(),
                Arc::from(program_text),
            );

            let program = match TemplateAst::from_file(
                source,
                &unstable_features,
                Box::new(ElementsJetHinter::new()),
            ) {
                Ok(x) => x,
                Err(error) => panic!("{}", &error),
            };

            Self {
                program,
                lock_time: elements::LockTime::ZERO,
                sequence: elements::Sequence::MAX,
                include_fee_output: false,
            }
        }

        pub fn template_text(program_text: Cow<str>) -> Self {
            Self::template_text_with_unstable(program_text, UnstableFeatures::none())
        }

        pub fn template_text_with_unstable(
            program_text: Cow<str>,
            unstable_features: UnstableFeatures,
        ) -> Self {
            let program = match TemplateAst::new_with_unstable(
                program_text.as_ref(),
                &unstable_features,
                Box::new(ElementsJetHinter::new()),
            ) {
                Ok(x) => x,
                Err(error) => panic!("{}", &error),
            };
            Self {
                program,
                lock_time: elements::LockTime::ZERO,
                sequence: elements::Sequence::MAX,
                include_fee_output: false,
            }
        }

        #[cfg(feature = "serde")]
        pub fn with_argument_file<P: AsRef<Path>>(
            self,
            arguments_file_path: P,
        ) -> TestCase<CompiledProgram> {
            let arguments_text = std::fs::read_to_string(arguments_file_path).unwrap();
            let unresolved = match serde_json::from_str::<UnresolvedValues>(&arguments_text) {
                Ok(x) => x,
                Err(error) => panic!("{error}"),
            };
            let arguments = match unresolved.resolve(self.program.parameters()) {
                Ok(x) => x,
                Err(error) => panic!("{error}"),
            };
            self.with_arguments(arguments)
        }

        pub fn with_arguments(self, arguments: Arguments) -> TestCase<CompiledProgram> {
            let program = match self.program.instantiate(arguments, true) {
                Ok(x) => x,
                Err(error) => panic!("{error}"),
            };
            TestCase {
                program,
                lock_time: self.lock_time,
                sequence: self.sequence,
                include_fee_output: self.include_fee_output,
            }
        }
    }

    impl TestCase<CompiledProgram> {
        pub fn program_file<P: AsRef<Path>>(program_file_path: P) -> Self {
            TestCase::<TemplateAst>::template_file(program_file_path)
                .with_arguments(Arguments::default())
        }

        pub fn program_file_with_unstable<P: AsRef<Path>>(
            program_file_path: P,
            unstable_features: UnstableFeatures,
        ) -> Self {
            TestCase::<TemplateAst>::template_file_with_unstable(
                program_file_path,
                unstable_features,
            )
            .with_arguments(Arguments::default())
        }

        pub fn program_text(program_text: Cow<str>) -> Self {
            TestCase::<TemplateAst>::template_text(program_text)
                .with_arguments(Arguments::default())
        }

        pub fn program_text_with_unstable(
            program_text: Cow<str>,
            unstable_features: UnstableFeatures,
        ) -> Self {
            TestCase::<TemplateAst>::template_text_with_unstable(program_text, unstable_features)
                .with_arguments(Arguments::default())
        }

        pub fn program_crate_with_unstable(
            prog_path: impl AsRef<Path>,
            unstable_features: UnstableFeatures,
        ) -> Self {
            TestCase::<TemplateAst>::template_crate_with_unstable(
                prog_path.as_ref(),
                unstable_features,
            )
            .with_arguments(Arguments::default())
        }

        #[cfg(feature = "serde")]
        pub fn with_witness_file<P: AsRef<Path>>(
            self,
            witness_file_path: P,
        ) -> TestCase<SatisfiedProgram> {
            let witness_text = std::fs::read_to_string(witness_file_path).unwrap();
            let unresolved = match serde_json::from_str::<UnresolvedValues>(&witness_text) {
                Ok(x) => x,
                Err(error) => panic!("{error}"),
            };
            let witness_values = match unresolved.resolve(self.program.witness_types()) {
                Ok(x) => x,
                Err(error) => panic!("{error}"),
            };
            self.with_witness_values(witness_values)
        }

        pub fn with_witness_values(
            self,
            witness_values: WitnessValues,
        ) -> TestCase<SatisfiedProgram> {
            let program = match self.program.satisfy(witness_values) {
                Ok(x) => x,
                Err(error) => panic!("{error}"),
            };
            TestCase {
                program,
                lock_time: self.lock_time,
                sequence: self.sequence,
                include_fee_output: self.include_fee_output,
            }
        }

        #[cfg(feature = "serde")]
        pub fn get_encoding(self) -> String {
            let program_bytes = self.program.commit().to_vec_without_witness();
            Base64Display::new(&program_bytes, &STANDARD).to_string()
        }
    }

    impl<T> TestCase<T> {
        #[allow(dead_code)]
        pub fn with_lock_time(mut self, height: u32) -> Self {
            let height = elements::locktime::Height::from_consensus(height).unwrap();
            self.lock_time = elements::LockTime::Blocks(height);
            if self.sequence.is_final() {
                self.sequence = elements::Sequence::ENABLE_LOCKTIME_NO_RBF;
            }
            self
        }

        #[allow(dead_code)]
        pub fn with_sequence(mut self, distance: u16) -> Self {
            self.sequence = elements::Sequence::from_height(distance);
            self
        }

        #[allow(dead_code)]
        pub fn print_sighash_all(self) -> Self {
            let env = dummy_env::dummy_with(self.lock_time, self.sequence, self.include_fee_output);
            dbg!(env.c_tx_env().sighash_all());
            self
        }
    }

    impl TestCase<SatisfiedProgram> {
        #[allow(dead_code)]
        pub fn print_encoding(self) -> Self {
            let (program_bytes, witness_bytes) = self.program.redeem().to_vec_with_witness();
            println!(
                "Program:\n{}",
                Base64Display::new(&program_bytes, &STANDARD)
            );
            println!(
                "Witness:\n{}",
                Base64Display::new(&witness_bytes, &STANDARD)
            );
            self
        }

        fn run(self) -> Result<(), simplicity::bit_machine::ExecutionError> {
            let env = dummy_env::dummy_with(self.lock_time, self.sequence, self.include_fee_output);
            let pruned = self.program.redeem().prune(&env)?;
            let mut mac = BitMachine::for_program(&pruned)
                .expect("program should be within reasonable bounds");
            mac.exec(&pruned, &env).map(|_| ())
        }

        pub fn assert_run_success(self) {
            match self.run() {
                Ok(()) => {}
                Err(error) => panic!("Unexpected error: {error}"),
            }
        }

        #[cfg(feature = "serde")]
        pub fn get_encoding_with_witness(self) -> (String, String) {
            let (program_bytes, witness_bytes) = self.program.redeem().to_vec_with_witness();
            (
                Base64Display::new(&program_bytes, &STANDARD).to_string(),
                Base64Display::new(&witness_bytes, &STANDARD).to_string(),
            )
        }
    }

    /// Compile and run the program in the file `main.simf` of the directory `root_path`.
    pub(crate) fn run_main_file_test(root_path: &str) {
        let main_path = PathBuf::from(root_path).join(MAIN);
        TestCase::program_file(main_path)
            .with_witness_values(WitnessValues::default())
            .assert_run_success();
    }

    /// Compile and run the crate whose root is `main.simf` in `root_path`.
    pub(crate) fn run_crate_test(root_path: &str) {
        let main_path = PathBuf::from(root_path).join(MAIN);
        TestCase::program_crate_with_unstable(main_path, UnstableFeatures::none())
            .with_witness_values(WitnessValues::default())
            .assert_run_success();
    }

    #[test]
    fn local_crate() {
        run_crate_test("./examples/local_crate");
    }

    #[test]
    fn module_tree() {
        run_crate_test("./examples/module_tree");
        let main = Path::new("./examples/module_tree/main.simf");
        let flattened = flatten_and_check_cmr(main, &UnstableFeatures::none());
        assert!(flattened.contains("mod math {\n    mod ops {") && !flattened.contains("mod ops;"));
    }

    #[test]
    fn test_crate_keyword_compilation_success() {
        let ws = TempWorkspace::new("crate_success");
        let root = ws.create_dir("workspace");
        ws.create_file(
            format!("workspace/{MAIN}").as_str(),
            "mod utils;\nuse crate::utils::add;\nfn main() { assert!(jet::eq_32(add(2, 2), 4)); }",
        );
        ws.create_file(
            "workspace/utils.simf",
            "pub fn add(a: u32, b: u32) -> u32 { let (_, sum): (bool, u32) = jet::add_32(a, b); sum }",
        );

        let main_path = root.join(MAIN);

        TestCase::<TemplateAst>::template_crate_with_unstable(&main_path, UnstableFeatures::none())
            .with_arguments(Arguments::default())
            .with_witness_values(WitnessValues::default())
            .assert_run_success();
    }

    fn crate_src(
        name: &str,
        main: &str,
        extra: &[(&str, &str)],
    ) -> (TempWorkspace, CanonSourceFile) {
        let ws = TempWorkspace::new(name);
        let path = ws.create_file(&format!("workspace/{MAIN}"), main);
        for (p, c) in extra {
            ws.create_file(&format!("workspace/{p}"), c);
        }
        let src = CanonSourceFile::new(CanonPath::canonicalize(&path).unwrap(), main.into());
        (ws, src)
    }

    #[test]
    fn flatten_checks_enum_construction_in_module_files() {
        // Only the child uses enum syntax. Flattening does not need to resolve E.
        let child = ("a.simf", "fn f() -> E { E::A }");
        let (_ws, src) = crate_src("module_enum", "mod a; fn main() {}", &[child]);
        let err = TemplateAst::flatten(src.clone(), &UnstableFeatures::none()).unwrap_err();
        assert!(err.to_string().contains("-Z enums"), "{err}");
        TemplateAst::flatten(src, &UnstableFeatures::new([UnstableFeature::Enums])).unwrap();
    }

    #[test]
    fn child_file_debug_symbols_resolve_from_child_source() {
        use std::{cell::RefCell, rc::Rc};

        let main = "mod child;\nuse crate::child::probe;\nfn main() {\n    let x: u32 = dbg!(probe(7));\n    assert!(jet::eq_32(x, 7));\n}\n";
        let child = "pub fn probe(v: u32) -> u32 { let (_, r): (bool, u32) = dbg!(jet::add_32(v, 0)); r }\n";
        let needle = "dbg!(jet::add_32(v, 0))";
        let off = child.find(needle).unwrap();
        assert!(main.get(off..off + needle.len()) != Some(needle));

        let (_ws, src) = crate_src("child_debug_symbols", main, &[("child.simf", child)]);
        let (feat, args) = (UnstableFeatures::none(), Arguments::default());
        let elem = || Box::new(ElementsJetHinter::new());
        let prog = CompiledProgram::from_file(src, &feat, args, true, elem()).unwrap();
        let sat = prog.satisfy(WitnessValues::default()).unwrap();

        let seen: Rc<RefCell<Vec<String>>> = Rc::default();
        let sink = Rc::clone(&seen);
        let mut tr = crate::tracker::DefaultTracker::build(sat.debug_symbols(), elem())
            .with_debug_sink(move |label, _| sink.borrow_mut().push(label.to_string()));
        sat.redeem()
            .prune_with_tracker(&dummy_env::dummy(), &mut tr)
            .unwrap();
        let labels = seen.borrow();
        let has = |s| labels.iter().any(|l| l == s);
        assert!(has("probe(7)") && has("jet::add_32(v, 0)"), "{labels:?}");
    }

    #[test]
    fn test_anonymous_source_compiles() {
        let code = "fn main() { assert!(true); }";
        let program = TemplateAst::new(code, Box::new(ElementsJetHinter::new()));
        assert!(
            program.is_ok(),
            "TemplateAst::new should successfully compile anonymous source files without requiring canonical paths"
        );
    }

    #[test]
    fn cat() {
        TestCase::program_file("./examples/cat.simf")
            .with_witness_values(WitnessValues::default())
            .assert_run_success();
    }

    #[test]
    fn modules() {
        TestCase::program_file("./examples/modules.simf")
            .with_witness_values(WitnessValues::default())
            .assert_run_success();
    }

    #[test]
    fn relative_imports_compile_by_default() {
        let source = "fn main() { check(); } use self::a::check;
            mod a { pub fn check() { assert!(ok()); } use super::ok; }
            fn ok() -> bool { true }";
        let jets = Box::new(ElementsJetHinter::new());
        CompiledProgram::new(source, Arguments::default(), false, jets).unwrap();
    }

    #[test]
    fn ctv() {
        TestCase::program_file("./examples/ctv.simf")
            .with_witness_values(WitnessValues::default())
            .assert_run_success();
    }

    #[test]
    fn raw_hash() {
        TestCase::program_file_with_unstable("./examples/raw_hash.simf", UnstableFeatures::all())
            .with_witness_values(WitnessValues::default())
            .assert_run_success();
    }

    #[test]
    fn regression_153() {
        TestCase::program_file("./fixtures/array_fold_2n.simf")
            .with_witness_values(WitnessValues::default())
            .assert_run_success();
    }

    #[test]
    fn pattern_matching() {
        TestCase::program_file("./examples/pattern_matching.simf")
            .with_witness_values(WitnessValues::default())
            .assert_run_success();
    }

    #[test]
    #[cfg(feature = "serde")]
    fn sighash_non_interactive_fee_bump() {
        let mut t = TestCase::program_file("./examples/non_interactive_fee_bump.simf")
            .with_witness_file("./examples/non_interactive_fee_bump.wit");
        t.sequence = elements::Sequence::ENABLE_LOCKTIME_NO_RBF;
        t.lock_time = elements::LockTime::from_time(1734967235 + 600).unwrap();
        t.include_fee_output = true;
        t.assert_run_success();
    }

    #[test]
    #[cfg(feature = "serde")]
    fn escrow_with_delay_timeout() {
        TestCase::program_file("./examples/escrow_with_delay.simf")
            .with_sequence(1000)
            .print_sighash_all()
            .with_witness_file("./examples/escrow_with_delay.timeout.wit")
            .assert_run_success();
    }

    #[test]
    fn hash_loop() {
        TestCase::program_file("./examples/hash_loop.simf")
            .with_witness_values(WitnessValues::default())
            .assert_run_success();
    }

    #[test]
    #[cfg(feature = "serde")]
    fn hodl_vault() {
        TestCase::program_file("./examples/hodl_vault.simf")
            .with_lock_time(1000)
            .print_sighash_all()
            .with_witness_file("./examples/hodl_vault.wit")
            .assert_run_success();
    }

    #[test]
    #[cfg(feature = "serde")]
    fn htlc_complete() {
        TestCase::program_file("./examples/htlc.simf")
            .print_sighash_all()
            .with_witness_file("./examples/htlc.complete.wit")
            .assert_run_success();
    }

    #[test]
    #[cfg(feature = "serde")]
    fn kitchen_sink() {
        TestCase::template_file_with_unstable(
            "./fixtures/kitchen_sink.simf",
            UnstableFeatures::all(),
        )
        .with_argument_file("./fixtures/kitchen_sink.args")
        .with_witness_file("./fixtures/kitchen_sink.wit")
        .assert_run_success();
    }

    #[test]
    #[cfg(feature = "serde")]
    fn last_will_inherit() {
        TestCase::program_file_with_unstable("./examples/last_will.simf", UnstableFeatures::all())
            .with_sequence(25920)
            .print_sighash_all()
            .with_witness_file("./examples/last_will.inherit.wit")
            .assert_run_success();
    }

    #[test]
    fn prune_removes_witness_in_unexecuted_match_branch_from_serialized_output() {
        use crate::value::ValueConstructible;
        // Program has three u8 witnesses: X, Y (true branch), Z (false branch).
        // With X=1 the true branch is taken, so Z is in the pruned (non-executed) branch.
        //
        // Without pruning: all three witnesses are serialized → 3 bytes.
        // With pruning:    Z's node is gone from the DAG     → 2 bytes.
        let compiled = CompiledProgram::new(
            std::borrow::Cow::Borrowed(
                r#"fn main() {
    let x: u8 = witness::X;
    match jet::eq_8(x, 1) {
        true  => { let y: u8 = witness::Y; assert!(jet::eq_8(y, 2)); },
        false => { let z: u8 = witness::Z; assert!(jet::eq_8(z, 3)); },
    }
}"#,
            ),
            Arguments::default(),
            false,
            Box::new(ElementsJetHinter::new()),
        )
        .expect("program compiles");

        let mut witnesses = std::collections::HashMap::new();
        witnesses.insert(TemplateProgramWitness::witness_from_str("X"), Value::u8(1));
        witnesses.insert(TemplateProgramWitness::witness_from_str("Y"), Value::u8(2));
        witnesses.insert(TemplateProgramWitness::witness_from_str("Z"), Value::u8(0));
        let witness_values = WitnessValues::from_map(witnesses);

        // Without pruning: all three witnesses (X, Y, Z) are serialized.
        let unpruned = compiled
            .satisfy(witness_values.shallow_clone())
            .expect("satisfy succeeds");
        let (_, unpruned_witness_bytes) = unpruned.redeem().to_vec_with_witness();
        assert_eq!(
            unpruned_witness_bytes.len(),
            3,
            "unpruned: expected 3 witness bytes (X + Z + Y), got {}",
            unpruned_witness_bytes.len()
        );

        // With pruning: Z's node is removed from the DAG, leaving only X and Y.
        let env = dummy_env::dummy_with(elements::LockTime::ZERO, elements::Sequence::MAX, false);
        let pruned = compiled
            .satisfy_with_env(witness_values, Some(&env))
            .expect("satisfy_with_env succeeds");
        let (_, pruned_witness_bytes) = pruned.redeem().to_vec_with_witness();
        assert_eq!(
            pruned_witness_bytes.len(),
            2,
            "pruned: expected 2 witness bytes (X + Y only), got {}",
            pruned_witness_bytes.len()
        );
    }

    #[test]
    fn prune_removes_unused_byte_of_u16_witness_from_serialized_output() {
        use crate::value::ValueConstructible;
        // Program has a single u16 witness which is destructured into two u8s. Only the most
        // significant byte is read so pruning should remove the least-significant byte.
        let compiled = CompiledProgram::new(
            std::borrow::Cow::Borrowed(
                r#"fn main() {
    let x: u16 = witness::X;
    let (x1, x0) : (u8, u8) = <u16>::into(x);
    assert!(jet::eq_8(x1, 0x12));
}"#,
            ),
            Arguments::default(),
            false,
            Box::new(ElementsJetHinter::new()),
        )
        .expect("program compiles");

        let mut witnesses = std::collections::HashMap::new();
        witnesses.insert(
            TemplateProgramWitness::witness_from_str("X"),
            Value::u16(0x1234),
        );
        let witness_values = WitnessValues::from_map(witnesses);

        // Without pruning: both bytes of X are serialized.
        let unpruned = compiled
            .satisfy(witness_values.shallow_clone())
            .expect("satisfy succeeds");
        let (_, unpruned_witness_bytes) = unpruned.redeem().to_vec_with_witness();
        assert_eq!(
            unpruned_witness_bytes.len(),
            2,
            "unpruned: expected 2 witness bytes, got {}",
            unpruned_witness_bytes.len()
        );

        // With pruning: the least significant byte of X is removed from the DAG leaving only a
        // most significant byte.
        let env = dummy_env::dummy_with(elements::LockTime::ZERO, elements::Sequence::MAX, false);
        let pruned = compiled
            .satisfy_with_env(witness_values, Some(&env))
            .expect("satisfy_with_env succeeds");
        let (_, pruned_witness_bytes) = pruned.redeem().to_vec_with_witness();
        assert_eq!(
            pruned_witness_bytes.len(),
            1,
            "pruned: expected 1 witness byte, got {}",
            pruned_witness_bytes.len()
        );
    }

    #[test]
    #[cfg(feature = "serde")]
    fn p2ms() {
        TestCase::program_file("./examples/p2ms.simf")
            .print_sighash_all()
            .with_witness_file("./examples/p2ms.wit")
            .assert_run_success();
    }

    #[test]
    #[cfg(feature = "serde")]
    fn p2pk() {
        TestCase::template_file("./examples/p2pk.simf")
            .with_argument_file("./examples/p2pk.args")
            .print_sighash_all()
            .with_witness_file("./examples/p2pk.wit")
            .assert_run_success();
    }

    #[test]
    #[cfg(feature = "serde")]
    fn p2pkh() {
        TestCase::program_file("./examples/p2pkh.simf")
            .print_sighash_all()
            .with_witness_file("./examples/p2pkh.wit")
            .assert_run_success();
    }

    #[test]
    #[cfg(feature = "serde")]
    fn presigned_vault_complete() {
        TestCase::program_file("./examples/presigned_vault.simf")
            .with_sequence(1000)
            .print_sighash_all()
            .with_witness_file("./examples/presigned_vault.complete.wit")
            .assert_run_success();
    }

    #[test]
    #[cfg(feature = "serde")]
    fn sighash_all_anyonecanpay() {
        TestCase::program_file("./examples/sighash_all_anyonecanpay.simf")
            .with_witness_file("./examples/sighash_all_anyonecanpay.wit")
            .assert_run_success();
    }

    #[test]
    #[cfg(feature = "serde")]
    fn sighash_all_anyprevout() {
        TestCase::program_file("./examples/sighash_all_anyprevout.simf")
            .with_witness_file("./examples/sighash_all_anyprevout.wit")
            .assert_run_success();
    }

    #[test]
    #[cfg(feature = "serde")]
    fn sighash_all_anyprevoutanyscript() {
        TestCase::program_file("./examples/sighash_all_anyprevoutanyscript.simf")
            .with_witness_file("./examples/sighash_all_anyprevoutanyscript.wit")
            .assert_run_success();
    }

    #[test]
    #[cfg(feature = "serde")]
    fn sighash_none() {
        TestCase::program_file("./examples/sighash_none.simf")
            .with_witness_file("./examples/sighash_none.wit")
            .assert_run_success();
    }

    #[test]
    #[cfg(feature = "serde")]
    fn sighash_single() {
        TestCase::program_file("./examples/sighash_single.simf")
            .with_witness_file("./examples/sighash_single.wit")
            .assert_run_success();
    }

    #[test]
    #[cfg(feature = "serde")]
    fn transfer_with_timeout_transfer() {
        TestCase::program_file("./examples/transfer_with_timeout.simf")
            .print_sighash_all()
            .with_witness_file("./examples/transfer_with_timeout.transfer.wit")
            .assert_run_success();
    }

    #[test]
    fn redefined_variable() {
        let prog_text = r#"fn main() {
    let beefbabe: (u16, u16) = (0xbeef, 0xbabe);
    let beefbabe: u32 = <(u16, u16)>::into(beefbabe);
}
"#;
        TestCase::program_text(Cow::Borrowed(prog_text))
            .with_witness_values(WitnessValues::default())
            .assert_run_success();
    }

    #[test]
    fn empty_function_body_nonempty_return() {
        let prog_text = r#"fn my_true() -> bool {
    // function body is empty, although function must return `bool`
}

fn main() {
    assert!(my_true());
}
"#;
        match SatisfiedProgram::new(
            prog_text,
            Arguments::default(),
            WitnessValues::default(),
            false,
            Box::new(ElementsJetHinter::new()),
        ) {
            Ok(_) => panic!("Accepted faulty program"),
            Err(error) => {
                assert!(
                    error.contains("Expected expression of type `bool`, found type `()`"),
                    "Unexpected error: {error}",
                );
            }
        }
    }

    #[test]
    fn fuzz_regression_2() {
        parse::Program::parse_from_str("fn dbggscas(h: bool, asyxhaaaa: a) {\nfalse}\n\n").unwrap();
    }

    #[test]
    fn fuzz_slow_unit_1() {
        parse::Program::parse_from_str("fn fnnfn(MMet:(((sssss,((((((sssss,ssssss,ss,((((((sssss,ss,((((((sssss,ssssss,ss,((((((sssss,ssssss,((((((sssss,sssssssss,(((((((sssss,sssssssss,(((((ssss,((((((sssss,sssssssss,(((((((sssss,ssss,((((((sssss,ss,((((((sssss,ssssss,ss,((((((sssss,ssssss,((((((sssss,sssssssss,(((((((sssss,sssssssss,(((((ssss,((((((sssss,sssssssss,(((((((sssss,sssssssssssss,(((((((((((u|(").unwrap_err();
    }

    #[test]
    fn type_alias() {
        let prog_text = r#"type MyAlias = u32;

fn main() {
    let x: MyAlias = 32;
    assert!(jet::eq_32(x, 32));
}"#;
        TestCase::program_text(Cow::Borrowed(prog_text))
            .with_witness_values(WitnessValues::default())
            .assert_run_success();
    }

    #[test]
    fn type_error_regression() {
        let prog_text = r#"fn main() {
    let (a, b): (u32, u32) = (0, 1);
    assert!(jet::eq_32(a, 0));

    let (c, d): (u32, u32) = (2, 3);
    assert!(jet::eq_32(c, 2));
    assert!(jet::eq_32(d, 3));
}"#;
        TestCase::program_text(Cow::Borrowed(prog_text))
            .with_witness_values(WitnessValues::default())
            .assert_run_success();
    }

    #[test]
    fn test_compilation_against_different_jet_hinters() {
        let code = r#"fn main() {
    let (_, sum): (bool, u32) = jet::add_32(10, 20);
    assert!(jet::eq_32(sum, 30));
    let and_result: u32 = jet::and_32(0xFF00FF00, 0x0F0F0F0F);
    assert!(jet::eq_32(and_result, 0x0F000F00));
}"#;

        let hinters: Vec<Box<dyn JetHinter>> = vec![
            Box::new(CoreJetHinter::new()),
            Box::new(ElementsJetHinter::new()),
            Box::new(BitcoinJetHinter::new()),
        ];

        for hinter in hinters {
            let program = TemplateAst::new(code, hinter);
            assert!(
                program.is_ok(),
                "TemplateAst::new should successfully compile the same program with different jet hinters: {:?}",
                program.err(),
            );
        }
    }

    #[test]
    fn test_fail_with_different_jet_hinters() {
        // Uses jets that exist only in Elements (not in Core).
        let code = r#"fn main() {
    let v: u32 = jet::version();
    let idx: u32 = jet::current_index();
    assert!(jet::eq_32(v, v));
    assert!(jet::eq_32(idx, idx));
}"#;

        let elements_result = TemplateAst::new(code, Box::new(ElementsJetHinter::new()));
        assert!(
            elements_result.is_ok(),
            "ElementsJetHinter should compile Elements-specific jets: {:?}",
            elements_result.err(),
        );

        let core_result = TemplateAst::new(code, Box::new(CoreJetHinter::new()));
        assert!(
            core_result.is_err(),
            "CoreJetHinter should fail to compile Elements-specific jets",
        );
    }

    #[test]
    fn test_bitcoin_jet_hinter() {
        // `current_value` exists only in Bitcoin, `current_amount` only in Elements.
        let bitcoin = "fn main() {
            let v: u64 = jet::current_value();
            assert!(jet::eq_64(v, v));
        }";
        let elements = "fn main() {
            let _: (Asset1, Amount1) = jet::current_amount();
        }";

        CompiledProgram::new(
            bitcoin,
            Arguments::default(),
            false,
            Box::new(BitcoinJetHinter::new()),
        )
        .expect("BitcoinJetHinter should compile Bitcoin-specific jets");

        assert!(TemplateAst::new(bitcoin, Box::new(ElementsJetHinter::new())).is_err());
        assert!(TemplateAst::new(elements, Box::new(ElementsJetHinter::new())).is_ok());
        assert!(TemplateAst::new(elements, Box::new(BitcoinJetHinter::new())).is_err());
    }

    #[test]
    fn satisfy_and_prune_in_bitcoin_env() {
        use std::str::FromStr;

        use simplicity::bitcoin::taproot::{ControlBlock, LeafVersion, TaprootMerkleBranch};
        use simplicity::bitcoin::{
            absolute, secp256k1, transaction, Amount, ScriptBuf, Transaction, TxIn, TxOut,
        };
        use simplicity::jet::BitcoinEnv;

        let bitcoin = CompiledProgram::new(
            "fn main() { assert!(jet::eq_64(jet::current_value(), 1000)); }",
            Arguments::default(),
            false,
            Box::new(BitcoinJetHinter::new()),
        )
        .expect("program compiles");

        let control_block = ControlBlock {
            leaf_version: LeafVersion::from_consensus(0xbe).unwrap(),
            output_key_parity: secp256k1::Parity::Even,
            internal_key: secp256k1::XOnlyPublicKey::from_str(
                "50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0",
            )
            .unwrap(),
            merkle_branch: TaprootMerkleBranch::default(),
        };
        let tx = Transaction {
            version: transaction::Version::TWO,
            lock_time: absolute::LockTime::ZERO,
            input: vec![TxIn::default()],
            output: vec![],
        };
        let utxo = TxOut {
            value: Amount::from_sat(1000),
            script_pubkey: ScriptBuf::new(),
        };
        let env = BitcoinEnv::new(tx, &[utxo], 0, bitcoin.commit().cmr(), control_block);

        bitcoin
            .satisfy_and_prune(WitnessValues::default(), &env)
            .expect("the input is worth 1000 sat");

        let elements = CompiledProgram::new(
            "fn main() { assert!(jet::eq_32(1, 1)); }",
            Arguments::default(),
            false,
            Box::new(ElementsJetHinter::new()),
        )
        .expect("program compiles");

        let err = elements
            .satisfy_and_prune(WitnessValues::default(), &env)
            .unwrap_err();
        assert!(err.contains("Jet type mismatch"), "{err}");
    }

    /// A jet set without the SHA-256 context jets, such as one written before
    /// they were added to `JetHinter`, cannot compile `raw_hash`.
    #[test]
    fn raw_hash_without_sha_jets() {
        use crate::error::Error;
        use crate::jet::JetHL;
        use simplicity::jet::Jet;

        #[derive(Debug, Clone)]
        struct NoShaJetHinter(CoreJetHinter);

        impl JetHinter for NoShaJetHinter {
            fn parse_jet(&self, name: &str) -> Option<Box<dyn JetHL>> {
                self.0.parse_jet(name)
            }
            fn construct_verify(&self) -> Box<dyn JetHL> {
                self.0.construct_verify()
            }
            fn conjure(&self, jet: &dyn Jet) -> Option<Box<dyn JetHL>> {
                self.0.conjure(jet)
            }
            fn clone_box(&self) -> Box<dyn JetHinter> {
                Box::new(self.clone())
            }
        }

        let code = "fn main() { let _: u256 = raw_hash::<(u8,)>((1,)); }";
        let diagnostics = TemplateAst::new_with_unstable(
            code,
            &UnstableFeatures::new([UnstableFeature::RawHash]),
            Box::new(NoShaJetHinter(CoreJetHinter::new())),
        )
        .unwrap_err();

        assert!(diagnostics
            .diagnostics()
            .iter()
            .any(|d| matches!(d.error(), Error::RawHashJetsUnavailable)));
    }

    #[cfg(feature = "serde")]
    mod regression {
        use super::TestCase;

        #[derive(serde::Deserialize)]
        struct Program {
            program: String,
            witness: Option<String>,
        }

        fn regression_test(name: &str) {
            regression_test_with_features(name, crate::UnstableFeatures::none());
        }

        fn regression_test_with_features(name: &str, features: crate::UnstableFeatures) {
            regression_test_in("./examples", name, features);
        }

        /// Compare the encoding of `<dir>/<name>.simf` with `test-data/<name>.json`.
        fn regression_test_in(dir: &str, name: &str, features: crate::UnstableFeatures) {
            let program = serde_json::from_str::<Program>(
                std::fs::read_to_string(format!("./test-data/{}.json", name))
                    .unwrap()
                    .as_str(),
            )
            .unwrap();

            let template =
                TestCase::template_file_with_unstable(format!("{dir}/{name}.simf"), features);
            let arguments_path = format!("{dir}/{name}.args");
            let test_case = if std::path::Path::new(&arguments_path).exists() {
                template.with_argument_file(arguments_path)
            } else {
                template.with_arguments(crate::Arguments::default())
            };
            match program.witness {
                Some(wit) => {
                    let (new_program, new_witness) = test_case
                        .with_witness_file(format!("{dir}/{name}.wit"))
                        .get_encoding_with_witness();
                    assert_eq!(
                        program.program, new_program,
                        "Byte code of programs should be the same"
                    );
                    assert_eq!(
                        wit, new_witness,
                        "Byte code of witnesses should be the same"
                    );
                }
                None => {
                    let new_program = test_case.get_encoding();

                    assert_eq!(
                        program.program, new_program,
                        "Byte code of programs should be the same"
                    )
                }
            }
        }

        #[test]
        fn array_fold_2n_regression() {
            regression_test_in(
                "./fixtures",
                "array_fold_2n",
                crate::UnstableFeatures::none(),
            );
        }

        #[test]
        fn array_fold_regression() {
            regression_test("array_fold");
        }

        #[test]
        fn cat_regression() {
            regression_test("cat");
        }

        #[test]
        fn ctv_regression() {
            regression_test("ctv");
        }

        #[test]
        fn escrow_with_delay_regression() {
            regression_test("escrow_with_delay");
        }

        #[test]
        fn hash_loop_regression() {
            regression_test("hash_loop");
        }

        #[test]
        fn hodl_vault_regression() {
            regression_test("hodl_vault");
        }

        #[test]
        fn htlc_regression() {
            regression_test("htlc");
        }

        #[test]
        fn kitchen_sink_regression() {
            regression_test_in("./fixtures", "kitchen_sink", crate::UnstableFeatures::all());
        }

        #[test]
        fn last_will_regression() {
            regression_test_with_features("last_will", crate::UnstableFeatures::all());
        }

        #[test]
        fn non_interactive_fee_bump_regression() {
            regression_test("non_interactive_fee_bump");
        }

        #[test]
        fn p2ms_regression() {
            regression_test("p2ms");
        }

        #[test]
        fn p2pkh_regression() {
            regression_test("p2pkh");
        }

        #[test]
        fn presigned_vault_regression() {
            regression_test("presigned_vault");
        }

        #[test]
        fn raw_hash_regression() {
            regression_test_with_features("raw_hash", crate::UnstableFeatures::all());
        }

        #[test]
        fn reveal_collision_regression() {
            regression_test("reveal_collision");
        }

        #[test]
        fn reveal_fix_point_regression() {
            regression_test("reveal_fix_point");
        }

        #[test]
        fn sighash_all_anyonecanpay_regression() {
            regression_test("sighash_all_anyonecanpay");
        }

        #[test]
        fn sighash_all_anyprevoutanyscript_regression() {
            regression_test("sighash_all_anyprevoutanyscript");
        }

        #[test]
        fn sighash_all_anyprevout_regression() {
            regression_test("sighash_all_anyprevout");
        }

        #[test]
        fn sighash_none_regression() {
            regression_test("sighash_none");
        }

        #[test]
        fn sighash_single_regression() {
            regression_test("sighash_single");
        }

        #[test]
        fn transfer_with_timeout_regression() {
            regression_test("transfer_with_timeout");
        }
    }

    // Smoke tests that the version check is wired into `TemplateAst::new`: one
    // compatible directive compiles, one incompatible directive aborts. The semver
    // matching and per-kind messages are covered exhaustively in `version`'s unit
    // tests, so they are not re-asserted through the pipeline here.
    #[test]
    fn compatible_directive_compiles() {
        // Ranges cannot name pre-releases, so an `-rc` compiler substitutes its base version.
        let version = crate::version::SimcDirective::current_version()
            .split('-')
            .next()
            .unwrap();
        let compatible = format!("simc \"{version}\";\nfn main() {{}}");
        assert!(
            TemplateAst::new(compatible, Box::new(crate::ast::ElementsJetHinter::new())).is_ok()
        );
    }

    /// The producing compiler's version is readable from the program objects.
    #[test]
    fn compiler_version_accessor() {
        let template = TemplateAst::new(
            "fn main() {}",
            Box::new(crate::ast::ElementsJetHinter::new()),
        )
        .unwrap();
        assert_eq!(template.compiler_version(), env!("CARGO_PKG_VERSION"));
        let compiled = template.instantiate(Arguments::default(), false).unwrap();
        assert_eq!(compiled.compiler_version(), env!("CARGO_PKG_VERSION"));
    }

    #[test]
    fn incompatible_directive_aborts() {
        let too_old = "simc \">= 99.99.99\";\nfn main() {}";
        let err = TemplateAst::new(too_old, Box::new(crate::ast::ElementsJetHinter::new()))
            .unwrap_err()
            .to_string();
        assert!(
            err.contains("Incompatible compiler version"),
            "Expected 'Incompatible compiler version', got: {}",
            err
        );
    }

    #[test]
    fn enum_construction_compiles_and_runs() {
        let src = "enum Action { Refresh(u32, bool), Cold, }
             fn pick() -> Action {
                 Action::Refresh(7, true)
             }
             fn main() {
                 let a: Action = pick();
                 match a {
                     Action::Refresh(n: u32, b: bool) => {
                         assert!(jet::eq_32(n, 7));
                         assert!(b);
                     },
                     Action::Cold => assert!(false),
                 }
             }";

        TestCase::program_text_with_unstable(Cow::Borrowed(src), UnstableFeatures::all())
            .with_witness_values(WitnessValues::default())
            .assert_run_success();
    }

    #[test]
    fn enum_unit_construction_compiles_and_runs() {
        let src = "enum Action { Hot, Cold, }
             fn main() {
                 let a: Action = Action::Cold;
                 match a {
                     Action::Hot => assert!(false),
                     Action::Cold => {},
                 }
             }";

        TestCase::program_text_with_unstable(Cow::Borrowed(src), UnstableFeatures::all())
            .with_witness_values(WitnessValues::default())
            .assert_run_success();
    }

    #[test]
    #[cfg(feature = "serde")]
    fn enum_match_witness_file_variant_name() {
        // The witness file names the variant; resolution constructs the
        // enum value at the declared type.
        let src = "enum Action { Hot, Cold, }
             fn main() {
                 let x: u32 = match witness::ACT {
                     Action::Hot => 1,
                     Action::Cold => 2,
                 };
                 assert!(jet::eq_32(x, 2));
             }";
        let compiled = CompiledProgram::new_with_unstable(
            src,
            &UnstableFeatures::all(),
            Arguments::default(),
            false,
            Box::new(ElementsJetHinter::new()),
        )
        .unwrap();
        let unresolved: UnresolvedValues =
            serde_json::from_str(r#"{ "ACT": "Action::Cold" }"#).unwrap();
        let witness: WitnessValues = unresolved.resolve(compiled.witness_types()).unwrap();
        assert!(witness
            .get(&TemplateProgramWitness::witness_from_str("ACT"))
            .is_some());
        TestCase::program_text_with_unstable(Cow::Borrowed(src), UnstableFeatures::all())
            .with_witness_values(witness)
            .assert_run_success();
    }

    #[test]
    fn strict_satisfy_rejects_missing_witness() {
        use crate::value::ValueConstructible;
        use std::collections::HashMap;

        let src = r#"
enum Branch { A, B }
fn main() {
    match witness::SELECTOR {
        Branch::A => assert!(jet::is_zero_32(witness::A)),
        Branch::B => assert!(jet::is_zero_32(witness::B)),
    }
}
"#;
        let compiled = CompiledProgram::new_with_unstable(
            src,
            &UnstableFeatures::all(),
            Arguments::default(),
            false,
            Box::new(ElementsJetHinter::new()),
        )
        .unwrap();
        let selector_ty = compiled
            .witness_types()
            .get(&TemplateProgramWitness::witness_from_str("SELECTOR"))
            .unwrap()
            .clone();

        // Only SELECTOR and A are provided; B is omitted. The strict entry
        // points must reject the omitted witness rather than zero-filling it.
        let mut map: HashMap<TemplateProgramWitness, Value> = HashMap::new();
        map.insert(
            TemplateProgramWitness::witness_from_str("SELECTOR"),
            Value::enum_variant(&selector_ty, &Identifier::from_str_unchecked("A"), vec![])
                .unwrap(),
        );
        map.insert(TemplateProgramWitness::witness_from_str("A"), Value::u32(0));

        let err = compiled
            .satisfy(WitnessValues::from_map(map))
            .expect_err("satisfy must reject a missing witness");
        assert!(
            err.contains('B'),
            "error should mention the missing witness B, got: {err}"
        );
    }

    #[test]
    fn enum_match_dispatches_every_variant() {
        use std::collections::HashMap;

        // Three and five variants cover leaves at unequal depths
        // of the balanced sum.
        for (variants, arms) in [
            ("A,", vec!["A"]),
            ("A, B, C,", vec!["A", "B", "C"]),
            ("A, B, C, D, E,", vec!["A", "B", "C", "D", "E"]),
        ] {
            let arm_lines: String = arms
                .iter()
                .enumerate()
                .map(|(i, name)| format!("Action::{} => {},\n", name, (i + 1) * 10))
                .collect();
            let src = format!(
                "enum Action {{ {variants} }}
                 fn main() {{
                     let selected: u32 = match witness::ACT {{
                         {arm_lines}
                     }};
                     assert!(jet::eq_32(selected, witness::EXPECTED));
                 }}"
            );

            let compiled = CompiledProgram::new_with_unstable(
                src.as_str(),
                &UnstableFeatures::all(),
                Arguments::default(),
                false,
                Box::new(ElementsJetHinter::new()),
            )
            .unwrap();
            let action_ty = compiled
                .witness_types()
                .get(&TemplateProgramWitness::witness_from_str("ACT"))
                .expect("ACT is declared")
                .clone();

            for (i, name) in arms.iter().enumerate() {
                let action =
                    Value::enum_variant(&action_ty, &Identifier::from_str_unchecked(name), vec![])
                        .expect("declared variant");
                let expected = u32::try_from((i + 1) * 10).unwrap();
                let map = HashMap::from([
                    (TemplateProgramWitness::witness_from_str("ACT"), action),
                    (
                        TemplateProgramWitness::witness_from_str("EXPECTED"),
                        crate::value::ValueConstructible::u32(expected),
                    ),
                ]);
                TestCase::program_text_with_unstable(
                    Cow::Owned(src.clone()),
                    UnstableFeatures::all(),
                )
                .with_witness_values(WitnessValues::from_map(map))
                .assert_run_success();
            }
        }
    }
}

#[cfg(test)]
mod error_tests {
    use std::path::Path;

    use super::tests::MAIN;
    use super::*;

    use crate::ast::ElementsJetHinter;
    use crate::error::Error;
    use crate::test_utils::{canon, TempWorkspace};

    fn source_file(path: &Path) -> CanonSourceFile {
        let content = std::fs::read_to_string(path).expect("Failed to read test file");
        CanonSourceFile::new(canon(path), Arc::from(content))
    }

    /// `fn main` of an inline module is not the `fn main` of the program.
    #[test]
    fn main_must_be_at_the_top_level_of_the_root_file() {
        let ws = TempWorkspace::new("main_in_module");
        let source = "mod m { fn main() { missing } }";
        let main = ws.create_file(&format!("workspace/{MAIN}"), source);

        let err = TemplateAst::from_file(
            source_file(&main),
            &UnstableFeatures::none(),
            Box::new(ElementsJetHinter::new()),
        )
        .expect_err("`fn main` of a module must not be accepted");
        let errors = err.presentation_order();
        assert_eq!(errors.len(), 3, "{err}");
        assert!(matches!(errors[0].error(), Error::MainRequired));
        assert!(matches!(errors[1].error(), Error::MainOutOfEntryFile));
        assert!(matches!(
            errors[1].location(),
            error::Location::Code(span) if span.to_slice(source) == Some("fn main() { missing }")
        ));
        assert!(matches!(errors[2].error(), Error::UndefinedVariable { .. }));
        assert!(TemplateAst::flatten(source_file(&main), &UnstableFeatures::none()).is_err());
    }
}

#[cfg(test)]
mod flatten_tests {
    use std::path::PathBuf;

    use super::tests::{flatten_and_check_cmr, MAIN};
    use super::*;

    use crate::test_utils::{canon, TempWorkspace};

    /// A project in a temporary directory.
    struct Project {
        main: PathBuf,
        _workspace: TempWorkspace,
    }

    impl Project {
        /// Write `files`, of which one is `main.simf`.
        fn new(name: &str, files: &[(&str, &str)]) -> Self {
            let workspace = TempWorkspace::new(name);
            let root = canon(&workspace.create_dir("workspace"));
            for (path, content) in files {
                workspace.create_file(&format!("workspace/{path}"), content);
            }
            Self {
                main: root.as_path().join(MAIN),
                _workspace: workspace,
            }
        }

        /// The flattened program, which must compile to the same program as the files.
        fn flatten(&self, features: &UnstableFeatures) -> String {
            flatten_and_check_cmr(&self.main, features)
        }

        fn source(&self) -> CanonSourceFile {
            let text: Arc<str> = std::fs::read_to_string(&self.main).unwrap().into();
            CanonSourceFile::new(canon(&self.main), text)
        }
    }

    #[test]
    fn flatten_reports_load_errors_before_skipped_files_and_missing_main() {
        use crate::error::Error;

        let flatten = |main: &str| {
            let project = Project::new("flatten_errors", &[(MAIN, main)]);
            TemplateAst::flatten(project.source(), &UnstableFeatures::all())
        };
        let only_error = |main: &str| {
            let diagnostics = flatten(main).unwrap_err();
            let [diagnostic] = diagnostics.diagnostics() else {
                panic!("expected one error for {main}: {diagnostics}");
            };
            diagnostic.error().clone()
        };

        assert!(matches!(
            only_error("mod a {} mod a; mod missing;"),
            Error::ModuleFileNotFound { name, .. } if name.as_str() == "missing"
        ));
        assert!(matches!(
            only_error("mod a {} mod a;"),
            Error::ModuleRedefined { name } if name.as_str() == "a"
        ));
        assert!(matches!(
            only_error("mod a {} mod a {}"),
            Error::CannotParse { msg } if msg == Error::MainOutOfEntryFile.to_string()
        ));
        flatten("mod a {} mod a {} fn main() {}").unwrap();
    }

    #[test]
    fn flattened_tree_cmr_idempotent_and_missing_module_recovery() {
        let files = [
            ("module.simf", "pub fn add(a: u32, b: u32) -> u32 { let (_, s): (bool, u32) = jet::add_32(a, b); s }"),
            (MAIN, "mod module; mod math; mod fees { pub mod tax; } use crate::fees::tax::with_tax; fn main() { assert!(jet::eq_32(dbg!(with_tax(4)), 9)); }"),
            ("math/mod.simf", "mod ops; pub use self::ops::double;"),
            ("math/ops.simf", "use crate::module::add; pub fn double(x: u32) -> u32 { dbg!(add(x, x)) }"),
            ("fees/tax.simf", "use crate::math::double; use super::super::module::add; pub fn with_tax(x: u32) -> u32 { add(double(x), 1) }"),
        ];
        let feat = UnstableFeatures::none();
        let flat = Project::new("flatten_tree", &files).flatten(&feat);
        assert!(
            flat.contains("\nmod math {\n    mod ops {")
                && flat.contains("\nmod fees {\n    pub mod tax {")
                && !flat.contains("mod ops;")
        );
        let again = Project::new("flatten_tree_again", &[(MAIN, &flat)]).flatten(&feat);
        assert_eq!(flat, again);

        let spaced_files = [
            ("x.simf", "pub fn f() -> u32 { 7 }"),
            (
                MAIN,
                "mod x; use self::x as jet; use self::jet ::f; \
                 use self::x as witness; use self::witness ::f as g; \
                 use self::x as param; use self::param ::f as h; \
                 fn main() { assert!(jet::eq_32(f(), g())); assert!(jet::eq_32(g(), h())); }",
            ),
        ];
        let spaced_flat = Project::new("flatten_spaced_prefix", &spaced_files).flatten(&feat);
        assert_eq!(
            spaced_flat,
            Project::new("flatten_spaced_again", &[(MAIN, &spaced_flat)]).flatten(&feat)
        );

        let err_of = |p: &Project| {
            let h = Box::new(ast::ElementsJetHinter::new());
            TemplateAst::from_file(p.source(), &feat, h).unwrap_err()
        };
        let rec_src = "mod gone; use crate::gone::f; fn main() { f(); let _: bool = 1; }";
        let diags = err_of(&Project::new("missing_mod_rec", &[(MAIN, rec_src)]));
        let msg = diags.to_string();
        assert!(
            diags.error_count() == 2
                && msg.contains("`gone` not found")
                && msg.contains("type `bool`"),
            "{msg}"
        );

        let alone = Project::new("missing_mod_alone", &[(MAIN, "mod gone; fn main() {}")]);
        assert_eq!(err_of(&alone).error_count(), 1);
        assert!(TemplateAst::flatten(alone.source(), &feat).is_err());
    }

    #[test]
    fn flattening_preserves_enum_aliases_and_witness_types() {
        let feat = UnstableFeatures::new([UnstableFeature::Enums]);
        // Printing `witness::A` would introduce a witness into a program with none.
        let main =
            "pub enum E { A, B } use crate::E as witness; fn main() { let _: E = witness ::A; }";
        Project::new("flatten_enum_alias", &[(MAIN, main)]).flatten(&feat);

        let main = "pub enum E { A, B } mod child; use crate::child::choose; use crate::E as jet;
            fn main() {
                let _: E = match witness::CHOICE { jet ::A => choose(), jet ::B => jet ::A, };
            }";
        let child = "use super::E as param; pub fn choose() -> param { param ::B }";
        Project::new("flatten_enum_match", &[(MAIN, main), ("child.simf", child)]).flatten(&feat);
    }

    #[test]
    fn flattening_is_idempotent() {
        let source = "enum Side { Left, Right, }
            mod a { pub mod b { pub fn f() -> u32 { 1 } } use crate::a::b::f; pub fn g() -> u32 { f() } }
            use crate::a::g;
            fn main() { assert!(jet::eq_32(g(), 1)); }";
        let feat = UnstableFeatures::new([UnstableFeature::Enums]);
        let once = Project::new("flatten_once", &[(MAIN, source)]).flatten(&feat);
        let twice = Project::new("flatten_twice", &[(MAIN, &once)]).flatten(&feat);
        assert_eq!(once, twice);
    }
}

#[cfg(test)]
mod functional_tests {
    use crate::tests::run_crate_test;
    use crate::tests::run_main_file_test;

    const VALID_TESTS_DIR: &str = "./functional-tests/valid-test-cases";
    const ERROR_TESTS_DIR: &str = "./functional-tests/error-test-cases";

    #[test]
    fn module_simple() {
        run_main_file_test(format!("{}/module-simple", VALID_TESTS_DIR).as_str());
    }

    #[test]
    fn diamond_dependency_resolution() {
        run_main_file_test(format!("{}/diamond-dependency-resolution", VALID_TESTS_DIR).as_str());
    }

    #[test]
    fn deep_reexport_chain() {
        run_main_file_test(format!("{}/deep-reexport-chain", VALID_TESTS_DIR).as_str());
    }

    #[test]
    fn leaky_signature() {
        run_main_file_test(format!("{}/leaky-signature", VALID_TESTS_DIR).as_str());
    }

    #[test]
    fn reexport_diamond() {
        run_main_file_test(format!("{}/reexport-diamond", VALID_TESTS_DIR).as_str());
    }

    // Error tests
    #[test]
    #[should_panic(expected = "Item `SecretType` is private")]
    fn private_type_visibility_error() {
        run_main_file_test(format!("{}/private-visibility", ERROR_TESTS_DIR).as_str());
    }

    #[test]
    #[should_panic(expected = "Item `add` was defined multiple times")]
    fn name_collision_error() {
        run_main_file_test(format!("{}/name-collision", ERROR_TESTS_DIR).as_str());
    }

    // Reference to the following bug: https://github.com/BlockstreamResearch/SimplicityHL/issues/220
    #[test]
    #[should_panic(expected = "Type alias `A` was defined multiple times")]
    fn type_alias_duplication_error() {
        run_main_file_test(format!("{}/type-alias-duplication", ERROR_TESTS_DIR).as_str());
    }

    #[test]
    fn local_crate_resolution() {
        run_crate_test(format!("{}/local-crate", VALID_TESTS_DIR).as_str());
    }

    #[test]
    fn local_crate_nested_resolution() {
        run_crate_test(format!("{}/local-crate-nested", VALID_TESTS_DIR).as_str());
    }
}
