# Unreleased

## Breaking Changes

* Remove `simc --dep` and `--project-root`. The input file is the crate root. Its directory anchors the module tree.
* Replace `TemplateAst::new_with_dep` and `CompiledProgram::new_with_dep` with the corresponding `from_file` constructors.
  Omit the dependency map when calling `TemplateAst::flatten`.
* Remove the `resolution` module, the dependency-related `Error` variants, `CanonSourceFile::str_name` and `CanonPath::join`.
* Reserve `self` and `super` as keywords and add `lexer::Token::{SelfLower, Super}`.
* Change `parse::UseDecl::path()` from `&[Identifier]` to `&parse::UsePath`.
  Use `root()` and `segments()` in place of the removed `UseDecl::drp_name` and `UseDecl::str_path`.
* Use `parse::Module::body()` to distinguish the `ModuleBody` variants `Inline`, `File` and `Failed`.
  `Module::items()` returns an empty slice for an unloaded module.
* Retire `-Z imports`. Remove it from `simc` commands and drop the `Imports` variant from library feature lists.
* Require `fn main` at the top level of the crate root.
* Modules and types share one namespace. Declaring `type a = u8;` next to `mod a {}` is now an error.
* Reject whitespace and comments around witness and parameter names in JSON files.

## Added

* Stabilize [MOD-1 internal modules](doc/roadmap/MOD.md#mod-1-internal-modules).
  Define a module inline with `mod x { ... }` or use `mod x;` to load exactly one of `x.simf` and `x/mod.simf`.
* Import names with `use` and re-export them with `pub use`.
  Start paths with `crate::` for the root, `self::` for the current module or one or more `super::` segments for ancestors.
* Resolve imports independently of declaration order and analyze definitions in dependency order.
  Report import cycles, recursive definitions and module files that are missing, ambiguous or loaded more than once.
* Load a crate with `TemplateAst::from_file` or `CompiledProgram::from_file`.
  Use `TemplateAst::flatten` to inline file modules in place while preserving the program's CMR.

## Fixed

* Read debug labels for tracked calls from the file containing each call. [#463](https://github.com/BlockstreamResearch/SimplicityHL/issues/463)
* Prevent a `.simf` file from silently replacing an inline module of the same name. [#467](https://github.com/BlockstreamResearch/SimplicityHL/issues/467)
* Keep root enum declarations at the top level when flattening a crate. [#380](https://github.com/BlockstreamResearch/SimplicityHL/issues/380)
* Accept keyword witness and parameter names such as `self` and `super` in JSON files.

# 0.10.0 - 2026-12-01

## Breaking Changes

* Upgrade the re-exported `simplicity` crate to `simplicity-lang` 0.10.0, which requires `bitcoin` 0.32.4 or later.
  It replaces the `BitcoinEnv` stub with a working Bitcoin environment and adds `ExecutionError::PruningFailed`.
  See the [rust-simplicity release notes](https://github.com/BlockstreamResearch/rust-simplicity/blob/simplicity-lang-0.10.0/CHANGELOG.md) for further upstream API changes. [#436](https://github.com/BlockstreamResearch/SimplicityHL/pull/436)

## Added

* Add `simc --target bitcoin` and `ast::BitcoinJetHinter` to compile against the Bitcoin jets. [#436](https://github.com/BlockstreamResearch/SimplicityHL/pull/436)
* Add `CompiledProgram::satisfy_and_prune`, which prunes a satisfied program in any jet environment, such as a `BitcoinEnv`. [#436](https://github.com/BlockstreamResearch/SimplicityHL/pull/436)

## Fixed

* Reject tuple patterns whose number of elements differs from the tuple type, as array patterns already do. [#469](https://github.com/BlockstreamResearch/SimplicityHL/pull/469)

# 0.9.0 - 2026-10-26

## Breaking Changes

* Remove the `external-jets` cargo feature, which loaded custom jets from a shared library at runtime. [#440](https://github.com/BlockstreamResearch/SimplicityHL/pull/440)

## Added

* Add the unstable `raw_hash::<T>(tuple)` builtin, which hashes a tuple of unsigned integers (`u8`, `u16`, `u32`, `u64`, `u128`, `u256`) with SHA-256, using one `sha_256_ctx_8_add_N` jet per element in source order. Enable with `-Z raw_hash`.  
**Use with care:** the digest commits only to the bytes, not to the type, so `(u8, u8)` and `u16` hash identically. See `doc/unstable-features.md`. [#423](https://github.com/BlockstreamResearch/SimplicityHL/pull/423)
* Add `simc --target <elements|core>` to select the jet set used for compilation. The default is `elements`.
  The compiler output, including JSON, now reports the target. [#438](https://github.com/BlockstreamResearch/SimplicityHL/pull/438)
* Add `ResolvedType::builtin_alias()`, which returns the builtin alias a type was resolved from.
  Previously `Pubkey`, `Fe` and `Scalar` all became `u256` after resolution, so tools reading `AbiMeta` could not tell a public key from an arbitrary 256-bit number.
  Type checking is unchanged: `Pubkey` and `u256` stay interchangeable. [#443](https://github.com/BlockstreamResearch/SimplicityHL/pull/443)
* Add the Bitcoin jet set as `jet::bitcoin`, in preparation for Bitcoin support. It cannot be selected with `simc --target` yet. [#437](https://github.com/BlockstreamResearch/SimplicityHL/pull/437)

## Changed

* Report more errors in a single run. The compiler no longer stops at the first failing statement, function body or undefined type. Like rustc, it does not report follow-up errors caused by an undefined type. [#424](https://github.com/BlockstreamResearch/SimplicityHL/pull/424), [#430](https://github.com/BlockstreamResearch/SimplicityHL/pull/430), [#448](https://github.com/BlockstreamResearch/SimplicityHL/pull/448)
* Compile programs with many `let` bindings much faster: compile time now grows linearly with the number of bindings instead of quadratically. The compiled program is unchanged. [#439](https://github.com/BlockstreamResearch/SimplicityHL/pull/439)

## Fixed

* Reject functions that declare the same parameter more than once, such as `fn f(a: u32, a: u32)`. [#435](https://github.com/BlockstreamResearch/SimplicityHL/pull/435)
* Correct the documented input order of the `build_tapbranch` jet. [#427](https://github.com/BlockstreamResearch/SimplicityHL/pull/427)

# 0.8.0 - 2026-09-23

## Breaking Changes

* Rename the source-level `TemplateProgram` to `TemplateAst`.
  `TemplateProgram` now represents the intermediate compiled program returned by `ast::Program::compile`.
  Replace `str::WitnessName` with `TemplateProgramWitness`, using separate constructors for witnesses and parameters.
  `Arguments`, `WitnessValues`, `WitnessTypes` and `Parameters` now use `TemplateProgramWitness` keys.
  Import `WitnessNameToValueMap` for value-map methods and replace `Arguments::from(map)` and `WitnessValues::from(map)` with `from_map`. [#388](https://github.com/BlockstreamResearch/SimplicityHL/pull/388)
* String-wrapper `as_inner()` methods now return `&Arc<str>`.
  Use `as_str()` for `&str`.
  `UnresolvedValues` now uses `Identifier` keys. [#388](https://github.com/BlockstreamResearch/SimplicityHL/pull/388)
* Change `ast::Program::analyze` to accept `&mut DiagnosticManager` and return `Option<Program>`.
  Analysis failures are recorded in the supplied manager. [#418](https://github.com/BlockstreamResearch/SimplicityHL/pull/418)
* Remove `UIntType::try_from` conversions from `&ResolvedType` and `&StructuralType`. [#407](https://github.com/BlockstreamResearch/SimplicityHL/pull/407)
* Upgrade the re-exported `simplicity` crate to `simplicity-lang` 0.9.0 and `elements` to 0.27.0.
  Downstream callers must update to the new hash and witness APIs.
  Hash constructors use `from_byte_array` instead of `from_slice` or `all_zeros`, hex decoding uses `hex::decode_to_vec`, and transaction witnesses use `elements::Witness`.
  `Final::two_two_n` is now fallible, with `two_two_n_fixed` for constant sizes.
  Custom `CoreConstructible` implementations must provide `arrow()` and `jet()`.
  See the [rust-simplicity release notes](https://github.com/BlockstreamResearch/rust-simplicity/blob/simplicity-lang-0.9.0/CHANGELOG.md) for further upstream API changes.
* Compiler directives restricted to 0.7, such as `simc "0.7"`, reject this release.
  Update the declared range after checking compatibility with 0.8.0.

## Added

* Add `as_str()` to string wrappers and `TemplateProgramWitness` for borrowing the inner `&str`. [#388](https://github.com/BlockstreamResearch/SimplicityHL/pull/388)
* Add the uninhabited type `TypeInner::Never` with `ResolvedType::never` and `ResolvedType::is_never`.
  It has no values and no structural type. [#417](https://github.com/BlockstreamResearch/SimplicityHL/pull/417)
* Add `DiagnosticManager::presentation_order()` for callers that need diagnostics in the same order as rendered output.
  `diagnostics()` retains insertion order. [#413](https://github.com/BlockstreamResearch/SimplicityHL/pull/413)

## Changed

* Report all errors in tuple, array and list elements, call arguments, match arms and enum payloads. [#420](https://github.com/BlockstreamResearch/SimplicityHL/pull/420)
* Replace the deprecated relative-distance timelock jet in the last-will example with explicit transaction-version and input-sequence checks.
  Clarify that its 25,920-block delay is about 18 days on Liquid. [#395](https://github.com/BlockstreamResearch/SimplicityHL/pull/395)
* Deduplicate identical compiler diagnostics and present multi-file diagnostics in deterministic dependency and source order. [#413](https://github.com/BlockstreamResearch/SimplicityHL/pull/413)
* Parse nested block bodies in linear time instead of exponential time. [#410](https://github.com/BlockstreamResearch/SimplicityHL/pull/410)

## Fixed

* Correct the `gej_ge_add_ex` documentation to describe the ratio of the result's z-coordinate to the input's z-coordinate. [#419](https://github.com/BlockstreamResearch/SimplicityHL/pull/419)
* Restore analysis scopes after errors in blocks, functions, match arms and modules. [#406](https://github.com/BlockstreamResearch/SimplicityHL/pull/406)
* Make each `use` declaration atomic so a failed import cannot leave partially imported names or visibility changes. [#416](https://github.com/BlockstreamResearch/SimplicityHL/pull/416)

# 0.7.2 - 2026-08-25

## Added

* Add `simc --project-root <path>` to anchor `crate::` imports and unscoped `--dep` aliases at an explicit project root while allowing the entry file to live in a nested directory. [#392](https://github.com/BlockstreamResearch/SimplicityHL/pull/392)
* The entry file must be contained within the selected root. Omitting the option preserves the existing entry-directory behavior.
* Add a security policy with instructions for privately reporting vulnerabilities. [#393](https://github.com/BlockstreamResearch/SimplicityHL/pull/393)

## Changed

* Relicense SimplicityHL from CC0-1.0 to the user's choice of MIT or Apache-2.0. [#389](https://github.com/BlockstreamResearch/SimplicityHL/pull/389)

# 0.7.1 - 2026-08-06

## Added

* Add the `fmt` cargo feature: a lossless lexer producing `FmtTokens` with comments, newlines, and whitespace (via `FmtToken` and `TriviaKind`, both `#[non_exhaustive]`) for formatter tooling. Preserves underscored digit spellings for round-tripping, attaches spans to more AST nodes. Regular lexing/parsing is unchanged and discards trivia. [#372](https://github.com/BlockstreamResearch/SimplicityHL/pull/372)

## Changed

* Lex whitespace in contiguous chunks rather than character-by-character. [#372](https://github.com/BlockstreamResearch/SimplicityHL/pull/372)

# 0.7.0 - 2026-07-27

## Breaking Changes

* Reserve the `simc` keyword for the compiler version directive: identifiers named `simc` no longer lex. [#263](https://github.com/BlockstreamResearch/SimplicityHL/pull/263)
* Rework the diagnostics API: `RichError` -> `Diagnostic`, `ErrorCollector` -> `DiagnosticManager` (now owns `SourceMap`), `WithContent`/`WithSource` removed, `file_id` moved into `Span`, `TemplateProgram::source_map()` now returns `Option<&SourceMap>`, `SourceMap` accessor methods renamed, and `lexer::lex` gained `file_id` and `start` parameters. [#263](https://github.com/BlockstreamResearch/SimplicityHL/pull/263), [#363](https://github.com/BlockstreamResearch/SimplicityHL/pull/363), [#368](https://github.com/BlockstreamResearch/SimplicityHL/pull/368), [#369](https://github.com/BlockstreamResearch/SimplicityHL/pull/369), [#370](https://github.com/BlockstreamResearch/SimplicityHL/pull/370)
* Nominative enum types with `EnumName::Variant` and match arms, gated behind `simc -Z enums` (or `UnstableFeature::Enums`). Not allowed across module dependencies. [#376](https://github.com/BlockstreamResearch/SimplicityHL/pull/376)
* Multi-error reporting with deterministic ordering in `Arguments::is_consistent` and `WitnessValues::is_consistent`. [#378](https://github.com/BlockstreamResearch/SimplicityHL/pull/378), [#381](https://github.com/BlockstreamResearch/SimplicityHL/pull/381)

## Added

* Add the optional `simc "<range>";` compiler version directive: a fail-fast SemVer compatibility check run on the raw source before lexing, covering the entry file and every reachable dependency. A missing directive produces a CLI warning; tooling can read the declared range without compiling via `version::SimcDirective::requirement_of`. See `doc/versioning.md`. [#263](https://github.com/BlockstreamResearch/SimplicityHL/pull/263)
* Add `compiler_version` to `simc` output (JSON field and text printout) and `compiler_version()` accessors on `TemplateProgram` and `CompiledProgram`, identifying the exact compiler that produced a program. [#263](https://github.com/BlockstreamResearch/SimplicityHL/pull/263)
* Expose `array::btree_split_index` as a public helper for splitting a sequence at its natural balanced-binary-tree boundary. [#376](https://github.com/BlockstreamResearch/SimplicityHL/pull/376)

## Changed

* Render errors via `ariadne`: source-annotated diagnostics with colored output when the terminal supports it. `SourceMap` owns file contents; internal `Result<_, String>` replaced by `DiagnosticManager`. [#363](https://github.com/BlockstreamResearch/SimplicityHL/pull/363), [#368](https://github.com/BlockstreamResearch/SimplicityHL/pull/368), [#369](https://github.com/BlockstreamResearch/SimplicityHL/pull/369), [#370](https://github.com/BlockstreamResearch/SimplicityHL/pull/370)
* `simc` writes diagnostics to `stderr`, with color enabled when the target is a TTY. [#378](https://github.com/BlockstreamResearch/SimplicityHL/pull/378)
* Resolve witness and argument values against the program's declared types, so `.wit`/`.args` files no longer need type annotations. Adds `simplicityhl::UnresolvedValues` (re-exported under the `serde` feature) and `CompiledProgram::witness_types()`. [#371](https://github.com/BlockstreamResearch/SimplicityHL/pull/371)

## Fixed

* Prevent malformed input from panicking during parser recovery when constructing an empty span. [#376](https://github.com/BlockstreamResearch/SimplicityHL/pull/376)

# 0.6.0 - 2026-06-26

## Breaking Changes

* Remove `ModuleProgram` and the parsing of arguments and witnesses from the core compiler. [#323](https://github.com/BlockstreamResearch/SimplicityHL/pull/323)
* Replace the deprecated `WithFile` trait with `WithContent` and `WithSource` to cleanly separate single-file execution from multi-file environments. Replace `RichError::file()` with `source()`. [#266](https://github.com/BlockstreamResearch/SimplicityHL/pull/266)
* Rename the lock-distance/duration jets: `jet::check_lock_distance`, `jet::check_lock_duration`, `jet::tx_lock_distance`, and `jet::tx_lock_duration` are now `jet::broken_do_not_use_check_lock_distance`, `jet::broken_do_not_use_check_lock_duration`, `jet::broken_do_not_use_tx_lock_distance`, and `jet::broken_do_not_use_tx_lock_duration`. Existing `.simf` programs using these jets must be updated. [#314](https://github.com/BlockstreamResearch/SimplicityHL/pull/314)
* Public API changes around `CanonSourceFile`, `DependencyMapBuilder`, `UnstableFeatures`, `JetHinter`, and several constructor signatures. [#315](https://github.com/BlockstreamResearch/SimplicityHL/pull/315), [#330](https://github.com/BlockstreamResearch/SimplicityHL/pull/330), [#356](https://github.com/BlockstreamResearch/SimplicityHL/pull/356), [#361](https://github.com/BlockstreamResearch/SimplicityHL/pull/361)

## Added

* Add unstable-features gating via `simc -Z <feature>`, backed by an `UnstableFeature` enum and a `RequireFeature` trait implemented exhaustively on every AST node, with parse-time checks and docs in `doc/unstable-features.md`. [#354](https://github.com/BlockstreamResearch/SimplicityHL/pull/354)
* Add imports, modules, and dependency resolution: `pub`/`use` syntax, `mod` blocks with nesting, re-exports, aliases, transitive dependencies, collision diagnostics, and `simc --dep` for compiling multi-file programs. The driver flattens multi-file programs by wrapping each file in `mod unit_N { ... }` (no effect on CMR). Currently gated behind `simc -Z imports`. [#264](https://github.com/BlockstreamResearch/SimplicityHL/pull/264), [#337](https://github.com/BlockstreamResearch/SimplicityHL/pull/337)
* Add `crate::` paths for local dependencies and tighten dependency validation. [#303](https://github.com/BlockstreamResearch/SimplicityHL/pull/303), [#312](https://github.com/BlockstreamResearch/SimplicityHL/pull/312)
* Add jet extensibility: introduce `JetHL` and `CoreJetHinter`, expose an external-jets feature/API with an example, and bump `simplicity-lang` to 0.8.0. [#322](https://github.com/BlockstreamResearch/SimplicityHL/pull/322), [#334](https://github.com/BlockstreamResearch/SimplicityHL/pull/334), [#340](https://github.com/BlockstreamResearch/SimplicityHL/pull/340), [#344](https://github.com/BlockstreamResearch/SimplicityHL/pull/344), [#357](https://github.com/BlockstreamResearch/SimplicityHL/pull/357)

## Changed

* Move the VS Code extension and LSP to a separate repository. [#326](https://github.com/BlockstreamResearch/SimplicityHL/pull/326)
* Clean up whitespace in the generated jet documentation. [#276](https://github.com/BlockstreamResearch/SimplicityHL/pull/276)
* Reshape public error and diagnostic types. [#325](https://github.com/BlockstreamResearch/SimplicityHL/pull/325), [#328](https://github.com/BlockstreamResearch/SimplicityHL/pull/328)

## Deprecated

* Deprecate `DefaultTracker::new`. [#355](https://github.com/BlockstreamResearch/SimplicityHL/pull/355)

# 0.5.0 - 2026-04-17

* Migrate from the `pest` parser to a new `chumsky`-based parser, improving parser recovery and enabling multiple parse errors to be reported in one pass [#185](https://github.com/BlockstreamResearch/SimplicityHL/pull/185)
* `simc` now accepts `--args <file>` for parameterized contracts, witness input is supplied explicitly via `--wit <file>`, and JSON output now includes the program Commitment Merkle Root (CMR) [#200](https://github.com/BlockstreamResearch/SimplicityHL/pull/200), [#231](https://github.com/BlockstreamResearch/SimplicityHL/pull/231)
* Expose contract ABI metadata for tooling via `simc --abi`, and add library accessors for parameter and witness types [#201](https://github.com/BlockstreamResearch/SimplicityHL/pull/201), [#219](https://github.com/BlockstreamResearch/SimplicityHL/pull/219)
* Improve pattern matching in `match` statements, including more complex destructuring forms [#242](https://github.com/BlockstreamResearch/SimplicityHL/pull/242)
* Improve parser and type diagnostics by rejecting duplicate type-alias definitions and built-in alias redefinitions, and by fixing lexer/parser handling around `::` and angle-bracket-delimited syntax [#221](https://github.com/BlockstreamResearch/SimplicityHL/pull/221), [#222](https://github.com/BlockstreamResearch/SimplicityHL/pull/222), [#243](https://github.com/BlockstreamResearch/SimplicityHL/pull/243), [#247](https://github.com/BlockstreamResearch/SimplicityHL/pull/247)
* Improve compiler diagnostics rendering for UTF-16 text in both single-line and multiline spans [#255](https://github.com/BlockstreamResearch/SimplicityHL/pull/255), [#257](https://github.com/BlockstreamResearch/SimplicityHL/pull/257)
* Move jet documentation into the compiler, add the `simplicityhl-codegen` binary behind the `docs` feature, and correct docs for `build_tapleaf_simplicity`, `unwrap_left`, and `unwrap_right` [#229](https://github.com/BlockstreamResearch/SimplicityHL/pull/229), [#230](https://github.com/BlockstreamResearch/SimplicityHL/pull/230), [#251](https://github.com/BlockstreamResearch/SimplicityHL/pull/251)
* Update the LSP to use the new `chumsky` parser [#223](https://github.com/BlockstreamResearch/SimplicityHL/pull/223)
* Correct `FullMultiply` signatures and tracker argument decoding [#274](https://github.com/BlockstreamResearch/SimplicityHL/pull/274)

# 0.4.1 - 2026-01-22

* VSCode and LSP developer experience improvements -- [#199](https://github.com/BlockstreamResearch/SimplicityHL/pull/199), [#214](https://github.com/BlockstreamResearch/SimplicityHL/pull/214)
* Adjust jet trace debug-wrapper removal heuristic [#198](https://github.com/BlockstreamResearch/SimplicityHL/pull/198) — not an ideal solution, but adopted as a temporary approach per the discussion in [#197](https://github.com/BlockstreamResearch/SimplicityHL/issues/197).
* `analyze_named_module`: make missing modules equivalent to empty ones [#187](https://github.com/BlockstreamResearch/SimplicityHL/pull/187)

# 0.4.0 - 2025-12-18

* Add `DefaultTracker` [#184](https://github.com/BlockstreamResearch/SimplicityHL/pull/184)
* feature(simc): flag for json output [#180](https://github.com/BlockstreamResearch/SimplicityHL/pull/180)

# 0.3.0 - 2025-11-04

* Add `array_fold` builtin function [#145](https://github.com/BlockstreamResearch/SimplicityHL/pull/145)
* Add getters for `Span` and improve error handling [#146](https://github.com/BlockstreamResearch/SimplicityHL/pull/146)
* Add VSCode extension with LSP support
  [#148](https://github.com/BlockstreamResearch/SimplicityHL/pull/148)
  [#149](https://github.com/BlockstreamResearch/SimplicityHL/pull/149)
* Switch NUMS key to BIP-0341 suggested key [#143](https://github.com/BlockstreamResearch/SimplicityHL/pull/143)
* Fix `array_fold` powers-of-two bug; fix simc CLI when serde is disabled; enable serde by default [#159](https://github.com/BlockstreamResearch/SimplicityHL/pull/159)
* Update rust-simplicity to 0.6
  [#143](https://github.com/BlockstreamResearch/SimplicityHL/pull/143)
  [#160](https://github.com/BlockstreamResearch/SimplicityHL/pull/160)

# 0.2.0 - 2025-07-29

* Renamed from [Simfony](https://crates.io/crates/simfony)
* Initial release. Not recommended for production use.
