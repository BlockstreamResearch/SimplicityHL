use itertools::Itertools;

use crate::test_utils::assert_errors;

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
