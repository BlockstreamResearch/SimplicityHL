//! Enforcement of `simc "...";` directives through the driver, which checks
//! the entry file and every declared module file. Semver matching itself is
//! covered by `crate::version`'s unit tests.

use crate::driver::tests::build_crate;

/// Builds the given files (with `{v}` replaced by the current compiler version)
/// as a crate, returning success and collected diagnostics.
fn build(files: &[(&str, &str)]) -> (bool, String) {
    // Ranges cannot name pre-releases, so an `-rc` compiler substitutes its base version.
    let v = env!("CARGO_PKG_VERSION").split('-').next().unwrap();
    let owned: Vec<(&str, String)> = files
        .iter()
        .map(|(p, c)| (*p, c.replace("{v}", v)))
        .collect();

    let refs: Vec<(&str, &str)> = owned.iter().map(|(p, c)| (*p, c.as_str())).collect();
    let (program, diagnostics) = build_crate(&refs);

    let ok = program.is_some() && !diagnostics.has_errors();
    (ok, diagnostics.to_string())
}

fn assert_builds(files: &[(&str, &str)]) {
    let (ok, errors) = build(files);
    assert!(ok, "build failed unexpectedly. Errors:\n{errors}");
}

/// Like [`assert_builds`], but the build must fail with a diagnostic containing
/// `expected_err`.
fn assert_build_fails(expected_err: &str, files: &[(&str, &str)]) {
    let (ok, errors) = build(files);
    assert!(!ok, "build succeeded when it should have failed");
    assert!(
        errors.contains(expected_err),
        "Expected error containing '{expected_err}' but got:\n{errors}"
    );
}

/// The entry file's directive is checked.
#[test]
fn main_too_old_fails() {
    assert_build_fails(
        "Incompatible compiler version",
        &[(
            "main.simf",
            r#"simc ">99.0.0";
fn main() {}"#,
        )],
    );
}

/// An omitted directive is allowed through the driver: only a present directive is
/// enforced, so a directive-less entry file builds successfully.
#[test]
fn directive_omitted() {
    assert_builds(&[("main.simf", "fn main() {}")]);
}

/// The compatibility check runs on the raw text, before lexing: an incompatible
/// compiler is reported even when the file's body cannot be tokenized (here a string
/// literal, which the language does not have), instead of a pile of lex errors.
#[test]
fn incompatible_reported_despite_unlexable_body() {
    assert_build_fails(
        "Incompatible compiler version",
        &[(
            "main.simf",
            r#"simc ">99.0.0";
fn main() { let s = "future syntax"; }"#,
        )],
    );
}

/// A stray directive is reported alone: its `"<range>";` remnant and the rest of
/// the parse must not add noise on top of the reserved-keyword error.
#[test]
fn stray_directive_reports_single_error() {
    let (ok, errors) = build(&[(
        "main.simf",
        r#"simc "={v}";
simc "={v}";
fn main() {}"#,
    )]);
    assert!(!ok, "duplicate directive must fail the build");
    assert!(
        errors.contains("reserved"),
        "expected the reserved-keyword error, got:\n{errors}"
    );
    assert!(
        !errors.contains("Cannot parse"),
        "remnant noise must be suppressed, got:\n{errors}"
    );
}

/// A file may declare at most one directive: a second one is misplaced and gets a
/// targeted diagnostic.
#[test]
fn multiple_directives_same_file_fails() {
    assert_build_fails(
        "must be the first item",
        &[(
            "main.simf",
            r#"simc "={v}";
simc "={v}";
fn main() {}"#,
        )],
    );
}

/// A directive after another item is misplaced and gets a targeted diagnostic,
/// with no noise from its `"<range>";` remnant.
#[test]
fn directive_after_item_fails() {
    let (ok, errors) = build(&[(
        "main.simf",
        r#"fn main() {}
simc "={v}";"#,
    )]);
    assert!(!ok, "misplaced directive must fail the build");
    assert!(
        errors.contains("must be the first item"),
        "expected the reserved-keyword error, got:\n{errors}"
    );
    assert!(
        !errors.contains("Cannot parse"),
        "remnant noise must be suppressed, got:\n{errors}"
    );
}

/// A malformed version requirement surfaces through the pipeline.
#[test]
fn invalid_syntax_main() {
    assert_build_fails(
        "Invalid version requirement",
        &[(
            "main.simf",
            r#"simc "foo";
fn main() {}"#,
        )],
    );
}

/// A directive may follow a leading line comment; a commented-out directive does not
/// count.
#[test]
fn version_in_comment_ignored() {
    assert_builds(&[(
        "main.simf",
        r#"// simc "=99.0.0";
simc "={v}";
fn main() {}"#,
    )]);
}

/// A directive may follow a leading block comment; one inside the comment does not
/// count.
#[test]
fn version_in_block_comment_ignored() {
    assert_builds(&[(
        "main.simf",
        r#"/*
simc "=99.0.0";
*/
simc "={v}";
fn main() {}"#,
    )]);
}

/// Only declared module files get a version check.
#[test]
fn module_file_version_directives() {
    assert_build_fails(
        "Incompatible compiler version",
        &[
            ("main.simf", "simc \"={v}\";\nmod A;\nfn main() {}"),
            ("A.simf", "simc \">99.0.0\";\npub fn foo() {}"),
        ],
    );
    assert_builds(&[
        ("main.simf", "simc \"={v}\";\nmod a;\nmod b;\nfn main() {}"),
        ("a.simf", "simc \"={v}\";\npub fn f() {}"),
        ("b.simf", "pub fn g() {}"),
        ("undeclared.simf", "simc \">99.0.0\";\npub fn unused() {}"),
    ]);
}
