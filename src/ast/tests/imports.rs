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
