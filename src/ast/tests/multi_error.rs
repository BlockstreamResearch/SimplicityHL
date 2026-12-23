use crate::test_utils::{analysis_errors, assert_errors};

#[test]
fn tuple_elements() {
    assert_errors(
        "fn main() { let pair: (u32, u32) = (x, y); }",
        &["Variable `x` is not defined", "Variable `y` is not defined"],
    );
}

#[test]
fn array_length_and_elements() {
    assert_errors(
        "fn main() { let array: [u32; 3] = [x, y]; }",
        &[
            "Expected expression of type `[u32; 3]`; found something else",
            "Variable `x` is not defined",
            "Variable `y` is not defined",
        ],
    );
}

#[test]
fn call_output_type_and_arguments() {
    assert_errors(
        "fn main() { let sum: bool = jet::add_32(a, b); }",
        &[
            "Expected expression of type `bool`, found type `(bool, u32)`",
            "Variable `a` is not defined",
            "Variable `b` is not defined",
        ],
    );
}

#[test]
fn nested_errors_are_reported_once() {
    assert_errors(
        "fn main() { let pair: (u32, u32) = (jet::add_32(a, 1), b); }",
        &[
            "Expected expression of type `u32`, found type `(bool, u32)`",
            "Variable `a` is not defined",
            "Variable `b` is not defined",
        ],
    );
}

#[test]
fn match_arms() {
    assert_errors(
        "fn main() {
                let input: Either<u32, u32> = Left(1);
                let result: u32 = match input {
                    Left(l: u32) => left_var,
                    Right(r: u32) => right_var,
                };
            }",
        &[
            "Variable `left_var` is not defined",
            "Variable `right_var` is not defined",
        ],
    );
}

#[test]
fn enum_match_misspelled_variants_are_not_reported_as_missing() {
    assert_errors(
        "enum Color { Red, Green, Blue }
            fn main() {
                let c: Color = Color::Red;
                match c {
                    Color::Rd => {},
                    Color::Gren => {},
                    Color::Blue => {},
                }
            }",
        &[
            "Grammar error: variant 'Rd' is not defined in enum 'Color'",
            "Grammar error: variant 'Gren' is not defined in enum 'Color'",
        ],
    );
}

#[test]
fn enum_match_arms() {
    assert_errors(
        "enum Color { Red, Green }
            fn main() {
                let c: Color = Color::Red;
                let n: u32 = match c {
                    Color::Red => x,
                    Color::Green => y,
                };
            }",
        &["Variable `x` is not defined", "Variable `y` is not defined"],
    );
}

#[test]
fn main_visibility_and_inputs() {
    // The body is not analyzed: it could use the parameters,
    // which would only repeat the error about inputs.
    assert_errors(
        "pub fn main(a: u32) -> u32 { undefined }",
        &[
            "Main function cannot be public",
            "Main function takes no input parameters",
        ],
    );
}

#[test]
fn main_visibility_and_body() {
    assert_errors(
        "pub fn main() { let a: u32 = undefined; }",
        &[
            "Main function cannot be public",
            "Variable `undefined` is not defined",
        ],
    );
}

#[test]
fn enum_duplicate_variants() {
    assert_errors(
        "enum Color { Red, Red, Green, Green }
            fn main() {}",
        &[
            "Grammar error: enum 'Color' has duplicate variant name 'Red'",
            "Grammar error: enum 'Color' has duplicate variant name 'Green'",
        ],
    );
}

#[test]
fn enum_payload_types() {
    assert_errors(
        "enum Shape { Circle(Radius), Square(Side) }
            fn main() {}",
        &[
            "Type alias `Radius` is not defined",
            "Type alias `Side` is not defined",
        ],
    );
}

#[test]
fn statement_position_requires_a_unit_expression() {
    assert_errors(
        "fn helper() -> u32 { 0 }
         fn main() {
             let value: u32 = {
                 let x: u32 = helper();
                 helper();
                 x
             };
         }",
        &["Expected expression of type `()`, found type `u32`"],
    );
}

#[test]
fn errors_after_a_failed_expression_statement() {
    assert_errors(
        "fn helper() -> u32 { 0 }
         fn main() {
             let _: u32 = { helper(); missing; true };
         }",
        &[
            "Expected expression of type `()`, found type `u32`",
            "Variable `missing` is not defined",
            "Expected expression of type `u32`, found type `bool`",
        ],
    );
}

#[test]
fn failed_check_does_not_stop_the_next_statement() {
    assert_errors(
        "fn main() {
                let b: bool = jet::add_32(1, 2);
                let c: u32 = z;
            }",
        &[
            "Expected expression of type `bool`, found type `(bool, u32)`",
            "Variable `z` is not defined",
        ],
    );
}

#[test]
fn every_broken_function_is_reported() {
    assert_errors(
        "fn a() -> u32 { x }
            fn b() -> u32 { y }
            fn main() {}",
        &["Variable `x` is not defined", "Variable `y` is not defined"],
    );
}

#[test]
fn wrong_call_of_function_with_broken_body_is_reported() {
    assert_errors(
        "fn f(a: u32) -> u32 { x }
            fn main() { let y: bool = f(true); }",
        &[
            "Variable `x` is not defined",
            "Expected expression of type `bool`, found type `u32`",
            "Expected expression of type `u32`, found type `bool`",
        ],
    );
}

#[test]
fn function_with_broken_body_can_still_be_folded() {
    assert_errors(
        "fn add(element: u32, acc: u32) -> u32 { x }
            fn main() {
                let array: [u32; 3] = [1, 2, 3];
                let sum: u32 = array_fold::<add, 3>(array, 0);
            }",
        &["Variable `x` is not defined"],
    );
}

#[test]
fn function_with_broken_body_can_still_be_imported() {
    assert_errors(
        "mod m { pub fn f() -> u32 { x } }
            use crate::m::f;
            fn main() { let y: u32 = f(); }",
        &["Variable `x` is not defined"],
    );
}

#[test]
fn broken_function_in_module_does_not_stop_the_next_item() {
    assert_errors(
        "mod m { fn f() -> u32 { x } }
            fn g() -> u32 { y }
            fn main() {}",
        &["Variable `x` is not defined", "Variable `y` is not defined"],
    );
}

#[test]
fn broken_main_does_not_stop_the_next_item() {
    assert_errors(
        "fn main() { let a: u32 = x; }
            fn g() -> u32 { y }",
        &["Variable `x` is not defined", "Variable `y` is not defined"],
    );
}

#[test]
fn failed_bodies_share_parameters_but_isolate_locals_and_witness_access() {
    assert_errors(
        "fn main() { let x: u8 = 1; missing }
         fn helper() { let x: u8 = x; let _: u8 = witness::W; }",
        &[
            "Variable `missing` is not defined",
            "Variable `x` is not defined",
            "Witness expressions are not allowed outside the `main` function",
        ],
    );
    assert_errors(
        "fn helper() { let _: u8 = param::X; missing }
         fn main() { let _: bool = param::X; }",
        &[
            "Variable `missing` is not defined",
            "Expected expression of type `u8`, found type `bool`",
        ],
    );
}

#[test]
fn broken_enum_does_not_stop_the_next_item() {
    assert_errors(
        "enum E {}
            fn g() -> u32 { y }
            fn main() {}",
        &[
            "Grammar error: enum 'E' must have at least one variant",
            "Variable `y` is not defined",
        ],
    );
}

#[test]
fn missing_main_is_reported_with_other_errors() {
    assert_errors(
        "fn f() -> u32 { x }",
        &["Main function is required", "Variable `x` is not defined"],
    );
}

#[test]
fn only_root_main_counts_even_when_its_body_fails() {
    assert_errors(
        "fn main() { missing } mod m { fn main() {} } fn main() {}",
        &[
            "Variable `missing` is not defined",
            "The 'main' function must be defined in the entry point file",
            "Function `main` was defined multiple times",
        ],
    );
}

#[test]
fn broken_main_in_module_does_not_stop_the_next_item() {
    assert_errors(
        "mod entry { fn main() { let x: u32 = missing; } }
            fn later() -> u32 { later_missing }",
        &[
            "Main function is required",
            "The 'main' function must be defined in the entry point file",
            "Variable `missing` is not defined",
            "Variable `later_missing` is not defined",
        ],
    );
}

#[test]
fn broken_main_in_nested_module_does_not_stop_the_next_item() {
    assert_errors(
        "mod outer {
                mod inner { fn main() { let x: u32 = missing; let _: u8 = witness::W; } }
                fn sibling() -> u32 { sibling_missing }
            }
            fn later() -> u32 { later_missing }",
        &[
            "Main function is required",
            "The 'main' function must be defined in the entry point file",
            "Variable `missing` is not defined",
            "Witness expressions are not allowed outside the `main` function",
            "Variable `sibling_missing` is not defined",
            "Variable `later_missing` is not defined",
        ],
    );
}

#[test]
fn undefined_types_are_reported_once() {
    assert_errors(
        "type Alias = Missing;
            fn f(a: Alias) -> Alias { a }
            fn g(a: Undefined) -> Unknown { a }
            fn h() -> u32 { y }

            fn main() { let x: u32 = f(1); }",
        &[
            "Type alias `Missing` is not defined",
            "Type alias `Undefined` is not defined",
            "Type alias `Unknown` is not defined",
            "Variable `y` is not defined",
        ],
    );
}

#[test]
fn broken_parameter_does_not_hide_other_errors() {
    assert_errors(
        "fn f(a: Missing, b: u32) -> u32 { b }
            fn main() {
                let t: bool = true;
                let y: u32 = f((1, x), t);
            }",
        &[
            "Type alias `Missing` is not defined",
            "Variable `x` is not defined",
            "Expected expression of type `u32`, found type `bool`",
        ],
    );
}

#[test]
fn broken_enum_payload_does_not_hide_the_enum() {
    assert_errors(
        "enum E { A(Missing), B }
            fn main() {
                let e: E = E::B;
                let n: u32 = match e {
                    E::A(a: u32) => a,
                    E::B => x,
                };
            }",
        &[
            "Type alias `Missing` is not defined",
            "Variable `x` is not defined",
        ],
    );
}

#[test]
fn parameter_ignores_uses_of_broken_types() {
    assert_errors(
        "type Alias = Missing;
            fn main() {
                let a: Alias = param::X;
                let b: u32 = param::X;
                let c: bool = param::X;
            }",
        &[
            "Type alias `Missing` is not defined",
            "Expected expression of type `u32`, found type `bool`",
        ],
    );
}

#[test]
fn cast_of_enum_with_broken_payload() {
    assert_errors(
        "enum E { A(Missing), B }
            enum F { A(u8), B }
            fn different(e: E) -> F { <E>::into(e) }
            fn same(e: E) -> Option<E> { <Option<E>>::into(Some(e)) }

            fn main() {}",
        &[
            "Type alias `Missing` is not defined",
            "Cannot cast values of type `E` as values of type `F`",
        ],
    );
}

#[test]
fn constant_of_broken_type_is_rejected() {
    use crate::parse::{self, ParseFromStr};
    use crate::types::{ResolvedType, TypeConstructible};

    let never = ResolvedType::never();
    let option_never = ResolvedType::option(never.clone());

    for (source, ty) in [
        ("5", never),
        ("5", option_never.clone()),
        ("[None, None]", ResolvedType::array(option_never, 3)),
    ] {
        let parsed = parse::Expression::parse_from_str(source).expect("value parses");
        assert!(crate::ast::Expression::analyze_const(&parsed, &ty).is_err());
    }
}

#[test]
fn construction_through_broken_enum_alias() {
    assert_errors(
        "type Bad = Missing;
            enum Color { Red, Green }

            fn unknown_variant() -> Color { Bad::Blue }
            fn payload_count() -> Color { Bad::Red(x) }
            fn mixed_arms(c: Color) {
                match c {
                    Color::Red => {},
                    Bad::Green => {}
                }
            }

            fn main() {}",
        &[
            "Type alias `Missing` is not defined",
            "Variable `x` is not defined",
            "Grammar error: all match arms must use the same enum; expected 'Color', found 'Bad'",
        ],
    );
}

#[test]
fn errors_mentioning_broken_types_are_not_reported() {
    assert_errors(
        "type Alias = Missing;
            fn f(a: (Alias, u32)) {}
            fn g() { f(1) }
            fn main() { let x: Option<Alias> = 5; }",
        &["Type alias `Missing` is not defined"],
    );
}

/// Aliases like `type A1 = (A0, A0);` up to `A{depth}`, whose resolved types share their parts.
fn shared_aliases(name: &str, leaf: &str, depth: usize) -> String {
    let mut source = format!("type {name}0 = {leaf};\n");
    for i in 1..=depth {
        source += &format!("type {name}{i} = ({name}{0}, {name}{0});\n", i - 1);
    }
    source
}

#[test]
fn shared_types_are_fast() {
    let source = shared_aliases("A", "u8", 64)
        + &shared_aliases("B", "Missing", 64)
        + &shared_aliases("C", "u8", 64)
        + "enum E { V(Unknown) }\n"
        + &shared_aliases("G", "E", 64)
        + &shared_aliases("H", "E", 64)
        + "fn cast(a: A64) -> B64 { <A64>::into(a) }
            fn enum_cast(g: G64) -> H64 { <G64>::into(g) }

            fn main() {
                let b: B64 = param::X;
                let a: A64 = param::X;
                let c: C64 = param::X;
            }";

    assert_errors(
        &source,
        &[
            "Type alias `Missing` is not defined",
            "Type alias `Unknown` is not defined",
        ],
    );
}

#[test]
fn builtins_accept_broken_types() {
    assert_errors(
        "type Alias = Missing;
            fn cast() -> u32 { <Alias>::into(x) }
            fn add(element: Alias, acc: u32) -> u32 { acc }
            fn fold(array: [Alias; 2]) -> u32 { array_fold::<add, 2>(array, 0) }
            fn step(acc: u32, context: (), counter: Alias) -> Either<u32, u32> { Right(acc) }
            fn looped() -> Either<u32, u32> { for_while::<step>(0, ()) }
            fn hash(tuple: (Alias,)) -> u256 { raw_hash::<(Alias,)>(tuple) }

            fn main() { let z: u32 = y; }",
        &[
            "Type alias `Missing` is not defined",
            "Variable `x` is not defined",
            "Variable `y` is not defined",
        ],
    );
}

#[test]
fn broken_statement_does_not_stop_the_block() {
    assert_errors(
        "fn f() -> u32 {
                let a: u32 = x;
                let b: u32 = {
                    let c: u32 = y;
                    z
                };
                w
            }
            fn main() {}",
        &[
            "Variable `x` is not defined",
            "Variable `y` is not defined",
            "Variable `z` is not defined",
            "Variable `w` is not defined",
        ],
    );
}

#[test]
fn broken_let_still_defines_its_variables() {
    assert_errors(
        "fn main() {
                let a: u32 = x;
                let b: Missing = 1;
                let (c, d): u32 = 5;
                let e: (u32, Missing) = (y, 2);
                let uses: (u32, u32, u32, u32) = (a, b, c, d);
                let wrong: bool = a;
            }",
        &[
            "Variable `x` is not defined",
            "Type alias `Missing` is not defined",
            "Expected expression of type `u32`; found something else",
            "Type alias `Missing` is not defined",
            "Variable `y` is not defined",
            "Expected expression of type `bool`, found type `u32`",
        ],
    );
}

#[test]
fn failed_imports_and_duplicates_recover_without_cascading() {
    for &(source, expected) in &[
        (
            "mod m { pub fn f() -> u32 { 1 } fn s() -> u32 { 1 } type H = u32; }
             use crate::m::{f, Missing, s, H}; use crate::nowhere::{g as k, Bad};
             mod n { use crate::k as j; pub fn call() { j(); } }
             fn h() -> u32 { x }
             fn main() {
                 let a: u32 = f(); let _: (Missing, H) = (1, s()); k();
                 let _: u32 = array_fold::<k, 2>([1, 2], 0);
                 let _: Either<u32, u32> = for_while::<k>(0, ());
                 let _: u32 = <Bad>::into(1); let _: bool = is_none::<Bad>(None);
                 let _: bool = a;
             }",
            &[
                "Item `Missing` could not be found",
                "Item `s` is private",
                "Item `H` is private",
                "Module `nowhere` not found",
                "Variable `x` is not defined",
                "Expected expression of type `bool`, found type `u32`",
            ][..],
        ),
        (
            "fn g() -> u8 { false } fn f() -> u32 { 1 } fn f() -> u32 { 2 }
             fn main() { let a: u32 = f(); let _: bool = a; }",
            &[
                "Expected expression of type `u8`, found type `bool`",
                "Function `f` was defined multiple times",
                "Expected expression of type `bool`, found type `u32`",
            ],
        ),
        (
            "mod m {} type m = u8; fn main() { let _: m = 1; m(); }",
            &[
                "Item `m` was defined multiple times",
                "Function `m` was called but not defined",
            ],
        ),
        (
            "mod m { type x = u8; fn y() {} } mod outer { mod secret { type z = u8; } }
             use crate::m::{x, y}; use crate::outer::secret::z;
             fn main() { x(); let _: y = 1; z(); }",
            &[
                "Item `x` is private",
                "Item `y` is private",
                "Module `secret` is private",
                "Function `x` was called but not defined",
                "Type alias `y` is not defined",
                "Function `z` was called but not defined",
            ],
        ),
        (
            "mod m { fn s() {} type T = u8; } use crate::m::{s, T};
             use crate::s as x; use crate::T as y;
             fn main() { x(); let _: x = 1; let _: y = 1; y(); }",
            &[
                "Item `s` is private",
                "Item `T` is private",
                "Type alias `x` is not defined",
                "Function `y` was called but not defined",
            ],
        ),
        // An import bound in one namespace can still have failed in the other.
        (
            "mod a { pub fn x() {} pub use crate::missing::x; }
             use crate::a::x; fn main() { x(); let _: x = 1; }",
            &["Module `missing` not found"],
        ),
        (
            "mod a { pub type x = u8; pub use crate::missing::x; }
             use crate::a::x; fn main() { let _: x = 1; x(); }",
            &["Module `missing` not found"],
        ),
        (
            "mod other { fn x() {} } mod api { pub type x = u8; pub use crate::other::x; }
             use crate::api::x; fn main() { let _: x = 0; x(); }",
            &["Item `x` is private"],
        ),
        (
            "mod other { type x = u8; } mod api { pub fn x() {} pub use crate::other::x; }
             use crate::api::x; fn main() { x(); let _: x = 0; }",
            &["Item `x` is private"],
        ),
        // A failed private import explains only uses that can see its name.
        (
            "mod a { pub type x = u8; use crate::gone::x; }
             use crate::a::x; fn main() { x(); }",
            &[
                "Module `gone` not found",
                "Function `x` was called but not defined",
            ],
        ),
        (
            "mod a { pub type x = u8; use crate::gone::x;
                 mod b { use crate::a::x; fn f() { x(); } }
                 mod c { pub use crate::a::x; fn f() { x(); } } }
             fn main() {}",
            &[
                "Module `gone` not found",
                "Function `x` was called but not defined",
            ],
        ),
        // A name denied in one namespace can still have failed in the other.
        (
            "mod a { type x = u8; pub use crate::gone::x; }
             use crate::a::x; fn main() { x(); }",
            &["Module `gone` not found", "Item `x` is private"],
        ),
        (
            "mod a { fn x() {} pub use crate::gone::x; }
             use crate::a::x; fn main() { let _: x = 0; }",
            &["Module `gone` not found", "Item `x` is private"],
        ),
        (
            "mod outer { mod a { pub type x = u8; pub use crate::gone::x; } }
             use crate::outer::a::x; fn main() { x(); }",
            &["Module `gone` not found", "Module `a` is private"],
        ),
        (
            "mod a { type x = u8; } use crate::a::x; fn main() { x(); }",
            &[
                "Item `x` is private",
                "Function `x` was called but not defined",
            ],
        ),
    ] {
        assert_errors(source, expected);
    }
}

#[test]
fn privacy_denied_imports_recover_locally_without_leaking() {
    for &(source, expected) in &[
        (
            "mod m {
                 type Secret = u16; fn secret() -> u16 { 1 }
                 mod inner { pub type Word = u8; }
                 pub mod child { pub use crate::m::Secret; fn c() { let s: Secret = 1; let _: bool = s; } }
             }
             use crate::m::{Secret, secret}; use crate::m::inner::Word;
             fn main() { let s: Secret = secret(); let w: Word = 2; let _: bool = s; let _: bool = w; }",
            &[
                "Item `Secret` is private and cannot be re-exported with `pub use`",
                "Expected expression of type `bool`, found type `u16`",
                "Item `Secret` is private",
                "Item `secret` is private",
                "Module `inner` is private",
                "Expected expression of type `bool`, found type `u16`",
                "Expected expression of type `bool`, found type `u8`",
            ][..],
        ),
        (
            "mod m { type Secret = u16; mod inner { pub fn f() {} } }
             mod n { pub use crate::m::Secret; use crate::m::inner as i; fn c() { let s: Secret = 1; let _: bool = s; } }
             mod o { pub use crate::n::Secret; use crate::n::i::f; }
             use crate::o::Secret; fn main() { let s: Secret = 1; let _: bool = s; }",
            &[
                "Item `Secret` is private",
                "Item `inner` is private",
                "Expected expression of type `bool`, found type `u16`",
                "Module `i` not found",
            ],
        ),
        (
            "mod a { fn x() {} pub type x = u8; } use crate::a::x; fn main() { x(); }",
            &["Function `x` was called but not defined"],
        ),
    ] {
        assert_errors(source, expected);
    }

    // Order-independent isolation between denied imports, and denied type vs denied module.
    for &(a, b, main, expected) in &[
        (
            "mod m { type S = u16; } mod outer { mod n { pub use crate::m::S; } }",
            "use crate::outer::n::S;",
            "fn main() { let s: S = 1; let _: bool = s; }",
            &["Item `S` is private", "Module `n` is private"][..],
        ),
        (
            "mod a { mod x {} } mod b { type x = u16; } use crate::a::x;",
            "use crate::b::x;",
            "fn main() { let v: x = 1; let _: bool = v; }",
            &[
                "Expected expression of type `bool`, found type `u16`",
                "Item `x` is private",
                "Item `x` is private",
            ],
        ),
    ] {
        for source in [format!("{a}\n{b}\n{main}"), format!("{b}\n{a}\n{main}")] {
            let mut errors = analysis_errors(&source);
            errors.sort();
            assert_eq!(errors, expected, "{source}");
        }
    }
}

#[test]
fn module_file_not_loaded_silences_downstream_uses() {
    let not_loaded = |name| {
        format!(
            "Module `{name}` is declared as a file (`mod {name};`), but this program is compiled \
             from a single source string. Write the module inline with `mod {name} {{ ... }}`, \
             or compile the file with `simc`"
        )
    };
    assert_errors(
        "mod math; use crate::math::add; use crate::math::inner::{sub, Word};
         fn main() { let _: Word = add(); sub(); let _: bool = 1; }",
        &[
            &not_loaded("math"),
            "Expected expression of type `bool`; found something else",
        ],
    );
    // Partially bound re-exports still suppress the unbound namespace from an unloaded module.
    assert_errors(
        "mod lost; mod api { pub type x = u8; pub use super::lost::x; }
         use self::api::x; fn main() { let _: x = 0; x(); }",
        &[&not_loaded("lost")],
    );
    assert_errors(
        "mod lost; mod api { pub fn x() {} pub use super::lost::x; }
         use self::api::x; fn main() { x(); let _: x = 0; }",
        &[&not_loaded("lost")],
    );
}
