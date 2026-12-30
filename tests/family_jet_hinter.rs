use simplicityhl::ast::{BitcoinJetHinter, FamilyJetHinter, JetHinter};
use simplicityhl::simplicity::jet::{Bitcoin, Core, Jet};
use simplicityhl::{Arguments, CompiledProgram, TemplateAst, UnstableFeature, UnstableFeatures};

fn aliased_bitcoin(name: &str) -> Option<Bitcoin> {
    match name {
        "get_output_value" => Some(Bitcoin::OutputValue),
        name => Bitcoin::parse(name).ok(),
    }
}

#[test]
fn application_alias_compiles_to_the_native_bitcoin_leaf() {
    let adapter = FamilyJetHinter::new(aliased_bitcoin).unwrap();
    let code = "fn main() { assert!(jet::eq_64(unwrap(jet::get_output_value(0)), 330)); }";
    let compiled =
        CompiledProgram::new(code, Arguments::default(), false, adapter.clone_box()).unwrap();
    let builtin = CompiledProgram::new(
        code.replace("get_output_value", "output_value"),
        Arguments::default(),
        false,
        Box::new(BitcoinJetHinter::new()),
    )
    .unwrap();
    assert_eq!(compiled.commit().cmr(), builtin.commit().cmr());
    assert!(adapter.conjure(&Core::Add64).is_none());
    assert_eq!(
        adapter.conjure(&Bitcoin::Add64).unwrap().cmr(),
        Bitcoin::Add64.cmr()
    );
    assert!(adapter.parse_jet("unknown_jet").is_none());
}

#[test]
fn missing_or_replaced_intrinsics_are_reported() {
    assert!(FamilyJetHinter::<Core>::new(|_| None).is_none());
    assert!(FamilyJetHinter::new(|_| Some(Core::Eq32)).is_none());
    // SHA context operations have the same names in Core and Bitcoin. A family
    // can expose a subset, while retaining ordinary calls and assertions.
    let check = |adapter: FamilyJetHinter<Core>| {
        TemplateAst::new_with_unstable(
            "fn main() { assert!(jet::eq_256(raw_hash::<(u8,)>((1,)), 0)); }",
            &UnstableFeatures::new([UnstableFeature::RawHash]),
            Box::new(adapter),
        )
    };
    assert!(check(FamilyJetHinter::new(|name| Core::parse(name).ok()).unwrap()).is_ok());
    let partial = FamilyJetHinter::new(|name| match name {
        "sha_256_ctx_8_add_1" => Some(Core::Sha256Ctx8Add2),
        _ => Core::parse(name).ok(),
    })
    .unwrap();
    assert!(partial.construct_sha_256_ctx_8_add_1().is_none());
    assert!(check(partial).is_err());
}
