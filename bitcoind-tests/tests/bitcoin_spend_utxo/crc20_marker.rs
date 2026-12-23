use super::*;
use simplicityhl::num::NonZeroPow2Usize;
use simplicityhl::resolution::DependencyMapBuilder;
use simplicityhl::simplicity::bitcoin::script::PushBytesBuf;
use simplicityhl::source::{CanonPath, CanonSourceFile};
use simplicityhl::str::Identifier;
use simplicityhl::types::TypeConstructible;
use simplicityhl::{ResolvedType, TemplateAst, UnstableFeature, UnstableFeatures};
use std::path::Path;

fn compile(args: Arguments) -> Leaf {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/crc20");
    let file = dir.join("main.simf");
    let root = CanonPath::canonicalize(&dir).unwrap();
    let mut builder = DependencyMapBuilder::new();
    builder.add_dependency(
        root.clone(),
        "crc20".into(),
        CanonPath::canonicalize(&dir.join("modules")).unwrap(),
    );
    let deps = builder.build(root).unwrap();
    let source = CanonSourceFile::new(
        CanonPath::canonicalize(&file).unwrap(),
        std::fs::read_to_string(file).unwrap().into(),
    );
    let features = UnstableFeatures::new([UnstableFeature::Imports, UnstableFeature::Enums]);
    let template =
        TemplateAst::new_with_dep(source, &deps, &features, Box::new(BitcoinJetHinter::new()))
            .unwrap();
    Leaf::from_program(template.instantiate(args, false).unwrap())
}

fn script(json: &str) -> ScriptBuf {
    ScriptBuf::new_op_return(PushBytesBuf::try_from(json.as_bytes().to_vec()).unwrap())
}

fn bytes(text: &str, bound: usize) -> Option<SimValue> {
    (text.len() < bound).then(|| {
        SimValue::list(
            text.bytes().map(SimValue::u8),
            ResolvedType::u8(),
            NonZeroPow2Usize::new(bound).unwrap(),
        )
    })
}

fn scaled(text: &str, places: u32) -> Option<u64> {
    let (whole, fraction) = text.split_once('.').unwrap_or((text, ""));
    let padding = places.checked_sub(fraction.len().try_into().ok()?)?;
    let tail = if fraction.is_empty() {
        0
    } else {
        fraction.parse::<u64>().ok()?
    };
    whole
        .parse::<u64>()
        .ok()?
        .checked_mul(10_u64.pow(places))?
        .checked_add(tail.checked_mul(10_u64.pow(padding))?)
}

fn basis_points(text: &str) -> Option<u16> {
    scaled(text, 2)?.try_into().ok()
}

// A wallet or observer can discover the branch from ordinary JSON. Its parser is
// untrusted: the compiled module authenticates the exact bytes in the spending tx.
fn candidate(json: &str, ty: &ResolvedType) -> Option<SimValue> {
    let obj: Value = elementsd::bitcoincore_rpc::jsonrpc::serde_json::from_str(json).ok()?;
    let field = |key: &str| obj.get(key)?.as_str();
    if field("p")? != "crc-20" {
        return None;
    }
    let tick = || bytes(field("tick")?, 128);
    let digits = |key: &str| bytes(field(key)?, 32);
    let pair = |key: &str| {
        let (x, y) = field(key)?.split_once(',')?;
        Some((bytes(x, 128)?, bytes(y, 128)?))
    };
    let (variant, args) = match field("op")? {
        "deploy" => match field("type")? {
            "bonding" => ("DeployBonding", vec![tick()?, digits("max")?]),
            "cdp" => ("DeployCdp", vec![tick()?]),
            _ => return None,
        },
        "mint" => ("Mint", vec![tick()?]),
        "transfer" => ("Transfer", vec![tick()?, digits("amt")?]),
        "open" => ("Open", vec![tick()?]),
        "close" => ("Close", vec![tick()?]),
        "swap" => match (field("init"), field("exe")) {
            (Some(_), None) => {
                let (x, y) = pair("init")?;
                let (a, b) = field("amt")?.split_once(',')?;
                (
                    "SwapInit",
                    vec![
                        x,
                        y,
                        bytes(a, 32)?,
                        bytes(b, 32)?,
                        digits("lock")?,
                        SimValue::from(field("join") == Some("full")),
                        match field("slip") {
                            Some(slip) => SimValue::some(SimValue::u16(basis_points(slip)?)),
                            None => SimValue::none(ResolvedType::u16()),
                        },
                    ],
                )
            }
            (None, Some(_)) => {
                let (x, y) = pair("exe")?;
                (
                    "SwapExe",
                    vec![
                        x,
                        y,
                        digits("amt")?,
                        SimValue::u16(basis_points(field("slip")?)?),
                        match field("ask") {
                            Some(ask) => SimValue::some(SimValue::u64(scaled(ask, 8)?)),
                            None => SimValue::none(ResolvedType::u64()),
                        },
                    ],
                )
            }
            _ => return None,
        },
        "dao" if field("vote")? == "swap.lp_fee" => {
            let (up, stake) = match (field("up"), field("down")) {
                (Some(n), None) => (true, n),
                (None, Some(n)) => (false, n),
                _ => return None,
            };
            ("Vote", vec![SimValue::from(up), bytes(stake, 32)?])
        }
        _ => return None,
    };
    SimValue::enum_variant(ty, &Identifier::from_str_unchecked(variant), args)
}

pub(super) fn exercise(rpc: &Client, wallet: &Address) {
    let secp = secp256k1::Secp256k1::new();
    let owner = secp256k1::Keypair::from_seckey_slice(&secp, &[3; 32]).unwrap();
    let args = Arguments::from_map(HashMap::from([
        (
            TemplateProgramWitness::parameter_from_str("MAX_AMOUNT"),
            SimValue::u64(u64::MAX - 1),
        ),
        (
            TemplateProgramWitness::parameter_from_str("OWNER"),
            SimValue::u256(U256::from_byte_array(
                owner.x_only_public_key().0.serialize(),
            )),
        ),
    ]));
    let leaf = compile(args);
    let funding = leaf.fund(rpc, wallet);
    let prevout = TxOut {
        value: LOCKED,
        script_pubkey: leaf.address.script_pubkey(),
    };
    let operation = TemplateProgramWitness::witness_from_str("OPERATION");
    let ty = leaf.program.witness_types().get(&operation).unwrap();
    let prepare = |output: ScriptBuf, sats: u64, intent: &str, payload_size: usize| {
        let mut tx = funding.tx().clone();
        tx.output.insert(
            0,
            TxOut {
                value: Amount::from_sat(sats),
                script_pubkey: output,
            },
        );
        let env = BitcoinEnv::new(
            tx,
            std::slice::from_ref(&prevout),
            0,
            leaf.program.commit().cmr(),
            leaf.control_block.clone(),
        );
        let digest = secp256k1::Message::from_digest(env.c_tx_env().sighash_all().to_byte_array());
        let sig = secp.sign_schnorr_no_aux_rand(&digest, &owner);
        let witnesses = WitnessValues::from_map(HashMap::from([
            (operation.clone(), candidate(intent, ty).unwrap()),
            (
                TemplateProgramWitness::witness_from_str("PAYLOAD_SIZE"),
                SimValue::u16(payload_size.try_into().unwrap()),
            ),
            (
                TemplateProgramWitness::witness_from_str("SIGNATURE"),
                SimValue::byte_array(sig.serialize()),
            ),
        ]));
        (env, witnesses)
    };
    const SWAP: &str = r#"{"p":"crc-20","op":"swap","exe":"axbt,leaf","amt":"200","slip":"2"}"#;
    const INIT: &str = r#"{"p":"crc-20","op":"swap","init":"leaf,axbt","amt":"7,11","lock":"10"}"#;
    const DEPLOY: &str =
        r#"{"p":"crc-20","op":"deploy","tick":"LEAF","max":"1000000000","type":"bonding"}"#;
    const CDP: &str = r#"{"p":"crc-20","op":"deploy","tick":"axbt","type":"cdp"}"#;
    const MINT: &str = r#"{"p":"crc-20","op":"mint","tick":"LEAF"}"#;
    const TRANSFER: &str = r#"{"p":"crc-20","op":"transfer","tick":"LEAF","amt":"10"}"#;
    const OPEN: &str = r#"{"p":"crc-20","op":"open","tick":"axbt"}"#;
    const CLOSE: &str = r#"{"p":"crc-20","op":"close","tick":"axbt"}"#;
    const UP: &str = r#"{"p":"crc-20","op":"dao","vote":"swap.lp_fee","up":"100000000000"}"#;
    const DOWN: &str = r#"{"p":"crc-20","op":"dao","vote":"swap.lp_fee","down":"100000000000"}"#;

    // Check each spend with the pinned node. Candidate blocks reuse the same
    // funded prevout, and avoid conflating data-carrier relay policy with validity.
    let check_block = |intent: &str| {
        let (env, wit) = prepare(script(intent), 0, intent, intent.len());
        let spend = leaf.spend(&env, wit);
        let candidate: Value = rpc
            .call(
                "generateblock",
                &[
                    json!(wallet.to_string()),
                    json!([consensus::encode::serialize_hex(&spend)]),
                    json!(false),
                ],
            )
            .unwrap();
        assert!(candidate["hash"].is_string(), "{intent}");
    };
    for intent in [
        SWAP, INIT, DEPLOY, CDP, MINT, TRANSFER, OPEN, CLOSE, UP, DOWN,
    ] {
        check_block(intent);
    }
    for digits in ["1", "10000000000", "100000000000", "18446744073709551614"] {
        check_block(&SWAP.replace("200", digits));
    }
    for slip in ["0.1", "0.11", "5.5", "10.01", "99"] {
        check_block(&SWAP.replace(r#""slip":"2""#, &format!(r#""slip":"{slip}""#)));
    }

    for ask in [
        "0.00000001",
        "0.00101",
        "1",
        "123.00405",
        "184467440737.09551615",
    ] {
        check_block(&SWAP.replace('}', &format!(r#","ask":"{ask}"}}"#)));
    }
    check_block(
        &SWAP
            .replace("axbt,leaf", "leaf,axbt")
            .replace('}', r#","ask":"2"}"#),
    );
    for tail in [
        r#","join":"full"}"#,
        r#","slip":"0"}"#,
        r#","join":"full","slip":"5.25"}"#,
    ] {
        check_block(&INIT.replace('}', tail));
    }
    // Both sides of the little-endian OP_PUSHDATA2 boundary, using valid
    // long tickers and amounts. Relay of these candidate blocks is unnecessary.
    for size in [255, 256] {
        let n = "10000000000000000000";
        let intent = INIT
            .replace("leaf", &"a".repeat(64))
            .replace("axbt", &"b".repeat(64))
            .replace("7,11", &format!("{n},{n}"))
            .replace(r#""10""#, &format!(r#""{n}""#))
            .replace('}', r#","join":"full","slip":"0"}"#);
        let intent = intent.replacen(&"a".repeat(64), &"a".repeat(64 + size - intent.len()), 1);
        assert_eq!(intent.len(), size);
        check_block(&intent);
    }

    // Always sign the mutated tx. The reason for rejection must be the marker.
    let reject = |output, sats, intent: &str, size| {
        let (env, wit) = prepare(output, sats, intent, size);
        assert!(
            leaf.program.satisfy_and_prune(wit, &env).is_err(),
            "{intent}"
        );
    };
    for payload in [
        SWAP.replace("crc-20", "crc-21"),
        SWAP.replace("swap", "wrap"),
        SWAP.replace("exe", "init"),
        SWAP.replace("axbt,leaf", "leaf,axbt"),
        SWAP.replace("200", "201"),
        SWAP.replace(r#""2""#, r#""3""#),
        SWAP.replace(r#""200""#, "200"),
        SWAP.replace(r#""amt":"200""#, r#""amt":"9","amt":"200""#),
        SWAP.replace('}', r#","extra":"1"}"#),
        SWAP.replace(',', ", "),
        SWAP.replace(r#""p":"crc-20","op":"swap""#, r#""op":"swap","p":"crc-20""#),
    ] {
        reject(script(&payload), 0, SWAP, SWAP.len());
    }
    for (intent, wrong) in [(OPEN, CLOSE), (UP, DOWN), (DEPLOY, CDP), (INIT, SWAP)] {
        reject(script(wrong), 0, intent, intent.len());
    }
    for digits in [
        "",
        "0",
        "01",
        "2a0",
        "18446744073709551615",
        "18446744073709551616",
    ] {
        let bad = SWAP.replace("200", digits);
        reject(script(&bad), 0, &bad, bad.len());
    }
    for bad in [
        SWAP.replace("axbt,leaf", "axbt,axbt"),
        SWAP.replace("axbt", "AXBT"),
        SWAP.replace(r#""2""#, r#""5.50""#),
        SWAP.replace(r#""2""#, r#""0.09""#),
        SWAP.replace(r#""2""#, r#""99.01""#),
        SWAP.replace("axbt,leaf", "axbt,other")
            .replace('}', r#","ask":"1"}"#),
        SWAP.replace('}', r#","ask":"0"}"#),
        SWAP.replace('}', r#","ask":"1.0"}"#),
        INIT.replace('}', r#","join":"partial"}"#),
        INIT.replace('}', r#","slip":"99.01"}"#),
        MINT.replace("LEAF", "L!AF"),
        MINT.replace("LEAF", &"x".repeat(65)),
        INIT.replace(r#""10""#, r#""0""#),
        DEPLOY.replace("1000000000", "184467440738"),
    ] {
        reject(script(&bad), 0, &bad, bad.len());
    }
    for bad in [
        SWAP.replace("crc-20", "crc-21"),
        SWAP.replace("swap", "unknown"),
        UP.replace(r#""up":"100000000000""#, r#""up":"1","down":"2""#),
    ] {
        assert!(candidate(&bad, ty).is_none());
    }
    reject(script(SWAP), 1, SWAP, SWAP.len());
    let mut nonminimal = script(SWAP).into_bytes();
    nonminimal.insert(1, 0x4c);
    reject(ScriptBuf::from_bytes(nonminimal), 0, SWAP, SWAP.len());
    let mut wrong_length = script(SWAP).into_bytes();
    wrong_length[1] -= 1;
    reject(ScriptBuf::from_bytes(wrong_length), 0, SWAP, SWAP.len() - 1);
    let (env, wit) = prepare(script(SWAP), 0, SWAP, SWAP.len());
    confirm(rpc, &leaf.spend(&env, wit), wallet);
}
