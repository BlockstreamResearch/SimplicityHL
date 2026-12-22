use itertools::Itertools;

use super::{analyze, template};
use crate::error::{Location, Span};
use crate::test_utils::assert_errors;
use crate::Arguments;

#[test]
fn forward_references_in_signatures_bodies_and_enum_payloads() {
    analyze(
        "fn main() -> Unit {
             let _: Pair = (id(3), false);
             let _: u16 = <Bytes>::into((1, 2));
             let _: bool = is_none::<Element>(None);
             let _: u8 = unwrap_left::<OtherRight>(Left(1));
             let _: u8 = unwrap_right::<OtherLeft>(Right(2));
             let _: u256 = raw_hash::<HashInput>((1, 2));
             let _: u8 = fold::<list_step, 2>(list![1], 0);
             let _: u8 = array_fold::<array_step, 2>([1, 2], 0);
             let _: Either<bool, u8> = for_while::<step>(0, ());
             match Left(1) { Left(x: L) => {}, Right(y: R) => {} };
             let choice: Choice = Build::Value(id(2));
             match choice {
                 Inspect::Value(n: Binding) => check(n),
                 Inspect::Empty => {},
             }
         }
         use crate::later::id;
         mod later {
             use crate::{Input, Output};
             pub fn id(x: Input) -> Output { x }
         }
         fn check(x: u8) { assert!(jet::eq_8(x, 2)); }
         fn list_step(x: u8, acc: u8) -> u8 { x }
         fn array_step(x: u8, acc: u8) -> u8 { acc }
         fn step(acc: u8, ctx: (), i: u1) -> Either<bool, u8> { Right(acc) }
         type Input = Byte; type Output = u8; type Unit = ();
         type Pair = (Byte, bool);
         type Bytes = (u8, u8); type HashInput = (u8, u32);
         type Element = u32; type OtherRight = u16; type OtherLeft = bool;
         type L = u8; type R = bool;
         type Build = Choice; type Inspect = Choice; type Binding = u8;
         enum Choice { Value(Payload), Empty }
         type Payload = Byte; type Byte = u8;",
    )
    .unwrap();
}

#[test]
fn reexports_preserve_private_names_and_cmr() {
    let mut items: [&str; 6] = [
        "mod a {
             type Word = u8;
             fn helper(x: Word) -> Word { dbg!(x) }
             pub fn first(x: Word) -> Word { helper(x) }
         }",
        "mod b {
             type Word = u16;
             fn helper(x: Word) -> Word { dbg!(x) }
             pub fn second(x: Word) -> Word { helper(x) }
         }",
        "mod c { pub use crate::a::first; pub use crate::b::second; }",
        "use crate::c::{first, second};",
        "fn helper(x: u32) -> u32 { dbg!(x) }",
        "fn main() {
             assert!(jet::eq_16(second(2), 2));
             assert!(jet::eq_8(first(1), 1));
             assert!(jet::eq_32(helper(3), 3));
         }",
    ];
    let cmr = |source: &str, debug| {
        let ast = template(source).unwrap_or_else(|e| panic!("{source}\n{e}"));
        let program = ast.instantiate(Arguments::default(), debug).unwrap();
        program.commit().cmr().to_string()
    };

    // Recorded before dependency ordering. Debug IDs depend on source order.
    let debug = "f942f0f103c9ba0593d2d2511cb7e07b0f90123a7f217082e0e95c2fa40ed778";
    let plain = "1690391b16413a0dfa5644868236713817ff4b7fae2e8227ba2a2b73131884b9";
    assert_eq!(cmr(&items.join("\n"), true), debug);
    for order in items.into_iter().permutations(items.len()) {
        let source = order.join("\n");
        assert_eq!(cmr(&source, false), plain, "{source}");
    }

    items[0] = "mod a { pub fn first(x: u8) -> u8 { helper(x) } }";
    let missing = "Function `helper` was called but not defined";
    assert_errors(&items.join("\n"), &[missing]);
}

const RECURSIVE_F: &str = "Function `f` calls itself, directly or through other functions, which Simplicity cannot express";
const RECURSIVE_A: &str = "Type alias `A` is defined in terms of itself";

#[test]
fn recursion_is_reported_once_at_the_closing_reference() {
    let functions = "mod a { use crate::b::g; pub fn f() { g() } }
                     mod b { use crate::a::f; pub fn g() { f() } }";
    let aliases = "mod a { use crate::b::B; pub type A = B; }
                   mod b { use crate::a::A; pub type B = A; }";
    let fold = "fn f(x: u8, acc: u8) -> u8 { fold::<f, 2>(list![x], acc) }";
    let nested = "type A = (u8, B); type B = Option<C>; type C = [A; 2];";
    let enums = "enum A { To(B) } enum B { Back(A) }";
    for (items, closing, message) in [
        ("fn f() { f() }", "f()", RECURSIVE_F),
        ("fn f() { g() } fn g() { f() }", "f()", RECURSIVE_F),
        (functions, "f()", RECURSIVE_F),
        (fold, "fold::<f, 2>(list![x], acc)", RECURSIVE_F),
        ("type A = A;", "type A = A;", RECURSIVE_A),
        (nested, "type C = [A; 2];", RECURSIVE_A),
        (aliases, "pub type B = A;", RECURSIVE_A),
        ("enum A { Leaf, Node(A, A) }", "Node(A, A)", RECURSIVE_A),
        (enums, "Back(A)", RECURSIVE_A),
    ] {
        let errors = template(&format!("{items} fn main() {{}}")).expect_err(items);
        let [error] = errors.diagnostics() else {
            panic!("{items}\n{errors}")
        };
        let Location::Code(span) = error.location() else {
            panic!("{items}")
        };
        let start = items.rfind(closing).unwrap();
        assert_eq!(*span, Span::new(0, start..start + closing.len()), "{items}");
        assert_eq!(error.to_string(), message, "{items}");
    }
}

#[test]
fn cycles_do_not_cascade_or_hide_other_errors() {
    assert_errors(
        "type A = B; type B = A;
         fn f() { g() }
         fn g() { f(); missing }
         fn main() { let _: A = 1; f(); undefined(); }",
        &[
            RECURSIVE_A,
            RECURSIVE_F,
            "Variable `missing` is not defined",
            "Function `undefined` was called but not defined",
        ],
    );
}

#[test]
fn long_forward_chain_fits_on_a_fixed_stack() {
    let chain = (1..1_000)
        .map(|i| format!("fn f{i}() {{ f{}() }}", i + 1))
        .join("\n");
    let source = format!("fn main() {{ f1() }}\n{chain}\nfn f1000() {{}}");
    std::thread::Builder::new()
        .stack_size(8 * 1024 * 1024)
        .spawn(move || analyze(&source).unwrap())
        .unwrap()
        .join()
        .unwrap();
}
