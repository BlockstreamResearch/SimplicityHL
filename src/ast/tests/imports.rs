use std::fmt::Write;

use itertools::Itertools;

use crate::ast::ElementsJetHinter;
use crate::error::Location;
use crate::test_utils::assert_errors;
use crate::{TemplateAst, UnstableFeatures};

use super::analyze;

#[test]
fn modules_import_from_each_other() {
    analyze(
        "mod a { use crate::b::g; pub fn f() {} }
         mod b { use crate::a::f; pub fn g() {} }
         fn main() {}",
    )
    .unwrap();
}

#[test]
fn alias_made_by_a_later_use() {
    let uses = [
        "use crate::p::f;",
        "use crate::a as p;",
        "use crate::fns::p;",
    ];
    for order in uses.iter().permutations(uses.len()) {
        let source = format!(
            "pub mod a {{ pub fn f() {{}} }}
             pub mod fns {{ pub fn p() {{}} }}
             {}
             fn main() {{ f(); p(); }}",
            order.iter().join("\n")
        );
        analyze(&source).unwrap_or_else(|error| panic!("{source}\n{error}"));
    }
}

#[test]
fn import_waits_for_its_other_namespace() {
    analyze(
        "use crate::b::x;
         mod b { pub use crate::a::x; pub type x = u8; }
         mod a { pub fn x() {} }
         fn main() { let v: x = 0; x(); }",
    )
    .unwrap();
}

#[test]
fn cyclic_private_uses_across_namespaces() {
    analyze(
        "mod a { use crate::b::x; pub use crate::c::x; }
         mod b { use crate::a::x; pub fn x() {} }
         mod c { pub type x = u8; }
         fn main() {}",
    )
    .unwrap();
}

#[test]
fn privacy_follows_identity() {
    analyze(
        "pub mod a {
             mod hidden { pub fn f() {} }
             pub mod child { use crate::p::hidden::f; }
         }
         use crate::a as p;
         fn main() {}",
    )
    .unwrap();

    // A public item of a private module can be re-exported as a public facade.
    analyze(
        "pub mod api {
             mod hidden { pub fn f() {} }
             pub use crate::api::hidden::f;
         }
         use crate::api::f;
         fn main() { f(); }",
    )
    .unwrap();

    // Aliasing a module does not expose its private submodule outside it.
    assert_errors(
        "pub mod a {
             mod hidden { pub fn f() {} }
         }
         use crate::a as p;
         use crate::p::hidden::f;
         fn main() {}",
        &["Module `hidden` is private"],
    );
}

#[test]
fn second_binding_is_reported() {
    for (source, error, at) in [
        (
            "mod a { pub fn f() {} }\nuse crate::a::f;\nfn f() { }\nfn main() {}",
            "Function `f` was defined multiple times",
            "fn f() { }",
        ),
        (
            "mod m {}\ntype m = u8;\nfn main() {}",
            "Item `m` was defined multiple times",
            "type m = u8;",
        ),
        (
            "type m = u8;\nmod m {}\nfn main() {}",
            "Item `m` was defined multiple times",
            "mod m {}",
        ),
        (
            "enum m { A }\nmod m {}\nfn main() {}",
            "Item `m` was defined multiple times",
            "mod m {}",
        ),
        (
            "fn keep() {}\nmod m {}\nmod m { }\nfn main() {}",
            "Module `m` was defined multiple times",
            "mod m { }",
        ),
        (
            "mod a { pub mod f {} pub fn f() {} }\nfn f() {}\nuse crate::a::f;\nfn main() {}",
            "Item `f` was defined multiple times",
            "use crate::a::f;",
        ),
        (
            "pub mod a { pub fn f() {} }\nmod b { pub fn f() {} }\nuse crate::p::f;\nuse crate::b::f;\nuse crate::a as p;\nfn main() {}",
            "Item `f` was defined multiple times",
            "use crate::b::f;",
        ),
        (
            "mod a { pub fn f() {} pub fn g() {} }\nuse crate::a::{f as x, g as x};\nfn main() {}",
            "Item `x` was defined multiple times",
            "use crate::a::{f as x, g as x};",
        ),
    ] {
        let diagnostics = TemplateAst::new_with_unstable(
            source,
            &UnstableFeatures::all(),
            Box::new(ElementsJetHinter::new()),
        )
        .expect_err(source);
        let [diagnostic] = diagnostics.diagnostics() else {
            panic!("expected one error: {diagnostics}");
        };
        let Location::Code(span) = diagnostic.location() else {
            panic!("expected a code location");
        };
        assert_eq!(diagnostic.to_string(), error);
        assert_eq!(span.to_slice(source), Some(at));
    }
}

#[test]
fn long_path_through_module_aliases() {
    const N: usize = 1_000;
    let mut source = format!("use crate::m0::{}f;\n", "next::".repeat(N));
    // Each module needs its predecessor's `next` alias to resolve its own.
    // Declare them in reverse order so the path has to wait at each segment.
    for i in (1..N).rev() {
        writeln!(
            source,
            "pub mod m{i} {{
                pub use crate::m{} as target;
                pub use crate::m{}::next::target as next;
            }}",
            i + 1,
            i - 1,
        )
        .unwrap();
    }
    source.push_str("pub mod m0 { pub use crate::m1 as next; }\n");
    writeln!(source, "pub mod m{N} {{ pub fn f() {{}} }}").unwrap();
    source.push_str("fn main() { f(); }");

    analyze(&source).unwrap();
}

#[test]
fn descendant_private_visibility_and_reexport_rules() {
    for source in [
        "mod a { fn s() {} type T = u8; mod h { pub fn f() {} }
             pub mod c {
                 use crate::a::{s, T, h}; use crate::a::c::h::f; use crate::a as p;
                 use crate::a::c::p::{s as s2, T as T2}; use crate::a::c::p::h::f as f2;
                 pub fn g() { s(); s2(); f(); f2(); let _: (T, T2) = (1, 2); }
             } }
         use crate::a::c::g; fn main() { g() }",
        "mod a { pub fn f() {} } use crate::a as p; use crate::p::f; fn main() { f() }",
        "pub mod a { mod h { pub fn f() {} } pub use crate::a::h::f; }
         mod b { use crate::a::f; pub use crate::a::f as g; }
         use crate::b::g; fn main() { g() }",
    ] {
        analyze(source).unwrap_or_else(|error| panic!("{source}\n{error}"));
    }

    assert_errors(
        "mod b { pub fn f() {} }
         mod a { fn s() {} type T = u8; mod h {} use crate::b::f; pub use crate::a::h;
             pub mod c { pub use crate::a::{s, T, f}; } }
         mod sib { use crate::a::{s, h}; }
         fn main() {}",
        &[
            "Item `h` is private and cannot be re-exported with `pub use`",
            "Item `s` is private and cannot be re-exported with `pub use`",
            "Item `T` is private and cannot be re-exported with `pub use`",
            "Item `f` is private and cannot be re-exported with `pub use`",
            "Item `s` is private",
            "Item `h` is private",
        ],
    );
}

#[test]
fn import_cycles_and_downstream_suppression() {
    for &(source, expected) in &[
        (
            "mod a { pub use crate::b::m; } mod b { pub use crate::a::m; } use crate::a::m::f;",
            &["Imports depend on each other in a cycle: `crate::b::m` -> `crate::a::m` -> `crate::b::m`"][..],
        ),
        (
            "mod a { pub use crate::b::f; } mod b { pub use crate::c::f; } mod c { pub use crate::a::f; }",
            &["Imports depend on each other in a cycle: `crate::b::f` -> `crate::c::f` -> `crate::a::f` -> `crate::b::f`"],
        ),
        (
            "use crate::a; use crate::b as a; use crate::a as b; use crate::typo; use crate::missing::h;",
            &[
                "Imports depend on each other in a cycle: `crate::a` -> `crate::b` -> `crate::a`",
                "Item `typo` could not be found",
                "Module `missing` not found",
            ],
        ),
        (
            "use crate::x::f; use crate::f as x; mod m { use crate::m::nope::g; }",
            &[
                "Imports depend on each other in a cycle: `crate::x` -> `crate::f` -> `crate::x`",
                "Module `nope` not found",
            ],
        ),
        (
            "mod m { fn s() {} } use crate::m::s; use crate::nowhere::a as x;
             mod n { pub use crate::s as t; pub use crate::x::f; }",
            &["Item `s` is private", "Module `nowhere` not found"],
        ),
        // Parked single-namespace hazards, cross-namespace privacy isolation, and list order.
        (
            "mod a { pub fn x() {} } mod b { pub use crate::a::x; } use crate::b::x::f;",
            &["Module `x` not found"],
        ),
        (
            "mod a { pub fn q() {} pub use crate::b::p::foo as q; } mod b { pub use crate::a::q as p; }",
            &["Imports depend on each other in a cycle: `crate::b::p` -> `crate::a::q` -> `crate::b::p`"],
        ),
        (
            "mod a { pub fn f() {} pub use crate::b::f; } mod b { pub use crate::a::f; }",
            &["Item `f` was defined multiple times"],
        ),
        (
            "mod m { fn x() {} } use crate::m::{missing, x};
             use crate::x::f as y; use crate::y::g as x;",
            &[
                "Item `missing` could not be found",
                "Item `x` is private",
                "Imports depend on each other in a cycle: `crate::x` -> `crate::y` -> `crate::x`",
            ],
        ),
        (
            "mod m { fn s() {} } use crate::m::s; use crate::s as x;
             use crate::x::f as y; use crate::y::g as x;",
            &[
                "Item `s` is private",
                "Imports depend on each other in a cycle: `crate::x` -> `crate::y` -> `crate::x`",
            ],
        ),
        // A denied function does not explain a cycle among the modules that a path needs.
        (
            "mod p { fn f() {} } use crate::p::f as x; use crate::x as y; use crate::y as x;
             use crate::x::z;",
            &[
                "Item `f` is private",
                "Imports depend on each other in a cycle: `crate::x` -> `crate::y` -> `crate::x`",
            ],
        ),
        (
            "mod p { fn f() {} } use crate::p::f as x; use crate::x as y; use crate::y as x;",
            &["Item `f` is private"],
        ),
        // An invalid alias never binds `main`, so it neither joins nor hides a cycle.
        (
            "use crate::x::f as main; use crate::main as x;",
            &["Item `main` could not be found"],
        ),
        (
            "fn f() {} use crate::f as main; use crate::main::x; use crate::x::main;",
            &[
                "Main function cannot be alias",
                "Imports depend on each other in a cycle: `crate::main` -> `crate::x` -> `crate::main`",
            ],
        ),
        // A printed cycle follows only edges visibility allows.
        (
            "use crate::a::x; mod a { pub use crate::a::c::x; use crate::x; mod c { pub use crate::a::x; } }",
            &["Imports depend on each other in a cycle: `crate::a::x` -> `crate::a::c::x` -> `crate::a::x`"],
        ),
    ] {
        assert_errors(&format!("{source} fn main() {{}}"), expected);
    }
    analyze("mod a { pub fn f() {} pub use crate::b::g; } mod b { pub fn g() {} pub use crate::a::f; } fn main() {}").unwrap();

    let n = 1_000;
    let mut cycle = String::new();
    for i in 0..n {
        writeln!(cycle, "mod m{i} {{ pub use crate::m{}::f; }}", (i + 1) % n).unwrap();
    }
    cycle.push_str("fn main() {}");
    let errors = crate::test_utils::analysis_errors(&cycle);
    assert_eq!(errors.len(), 1);
    assert!(
        errors[0].starts_with("Imports depend on each other in a cycle: `crate::m1::f` -> ")
            && errors[0].ends_with(" -> `crate::m0::f` -> `crate::m1::f`"),
        "unexpected error: {}",
        errors[0],
    );
}

#[test]
fn duplicate_modules_have_independent_import_cycles() {
    let cycle =
        "Imports depend on each other in a cycle: `crate::d::a` -> `crate::d::b` -> `crate::d::a`";
    assert_errors(
        "mod d { use self::a as b; use self::b as a; }
         mod d { use self::a as b; use self::b as a; }
         fn main() {}",
        &[cycle, "Module `d` was defined multiple times", cycle],
    );
}

#[test]
fn relative_use_paths_resolution_and_privacy() {
    for valid in [
        "fn top() -> u32 { 1 } mod a { pub fn f() -> u32 { 2 } pub mod b { \
         use self::c::deep; use super::f; use super::super::top; pub mod c { pub fn deep() -> u32 { 3 } } \
         pub fn sum() -> u32 { let (_, x): (bool, u32) = jet::add_32(f(), top()); let (_, y): (bool, u32) = jet::add_32(x, deep()); y } \
         } } use self::a::b::sum; fn main() { assert!(jet::eq_32(sum(), 6)); }",
        "mod a { mod inner { pub fn f() {} } pub use self::inner::f; } use crate::a::f; fn main() { f() }",
        "mod a { fn secret() {} mod child { use crate::a as p; use self::p::secret; } } fn main() {}",
        "fn f() {} mod a { mod b { use super::super::f; } } fn main() {}",
    ] {
        analyze(valid).unwrap();
    }
    let above = "`super` cannot go above the crate root";
    for &(src, expected) in &[
        ("use super::f; fn main() {}", &[above][..]),
        ("mod a { use super::super::f; } fn main() {}", &[above]),
        ("mod a { mod b { use super::super::super::f; } } fn main() {}", &[above]),
        ("mod m { fn s() {} } mod n { use crate::m::s; use self::s as a; pub mod d { pub use super::s; } } use crate::n::d::s; fn main() { s(); }", &["Item `s` is private"]),
        (
            "mod o { mod a { mod h { pub type W = u16; pub fn g() -> u16 { 1 } } } \
             mod b { use super::a::h::{W, g}; fn c() { let w: W = g(); let _: bool = w; } } \
             use self::a::h::W as SW; fn cs() { let w: SW = 1; let _: bool = w; } } fn main() {}",
            &[
                "Module `h` is private", "Expected expression of type `bool`, found type `u16`",
                "Module `h` is private", "Expected expression of type `bool`, found type `u16`",
            ],
        ),
    ] {
        assert_errors(src, expected);
    }
}
