use std::sync::Arc;

use crate::parse::{self, ParseFromStr};
use crate::str::Identifier;
use crate::types::{EnumInfo, EnumVariantInfo, ResolvedType, TypeConstructible};

#[test]
fn standalone_values() {
    let analyze = |source: &str, ty: &ResolvedType| {
        let parsed = parse::Expression::parse_from_str(source).unwrap();
        crate::ast::Expression::analyze_const(&parsed, ty).map_err(String::from)
    };

    let red = EnumVariantInfo::new(Identifier::from_str_unchecked("Red"), Arc::from([]));
    let color = ResolvedType::enumeration(EnumInfo::new(Arc::from("Color"), Arc::from([red])));
    analyze("Color::Red", &color).unwrap();
    analyze("Some({ Color::Red })", &ResolvedType::option(color.clone())).unwrap();
    for name in ["Other", "m::Color"] {
        let expected = format!("Grammar error: `{name}` does not name enum `Color`");
        let error = analyze(&format!("{name}::Red"), &color).unwrap_err();
        assert_eq!(error, expected);
    }

    let block = "{ let x: u32 = 0; let _: bool = { let x: bool = true; x }; jet::is_zero_32(x) }";
    analyze(block, &ResolvedType::boolean()).unwrap();

    let pair = ResolvedType::tuple([ResolvedType::u8(), ResolvedType::boolean()]);
    let witness = "Witness expressions are not allowed outside the `main` function";
    let conflict = "Expected expression of type `u8`, found type `bool`";
    for (source, expected) in [
        ("(witness::W, x)", witness),
        ("(x, f())", "Variable `x` is not defined"),
        ("(f(), x)", "Function `f` was called but not defined"),
        ("(param::X, param::X)", conflict),
    ] {
        assert_eq!(analyze(source, &pair).unwrap_err(), expected, "{source}");
    }
}
