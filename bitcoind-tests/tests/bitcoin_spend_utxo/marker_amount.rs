use super::*;
use simplicityhl::num::NonZeroPow2Usize;
use simplicityhl::simplicity::bitcoin::script::PushBytesBuf;
use simplicityhl::types::TypeConstructible;
use simplicityhl::ResolvedType;

fn marker(digits: &str) -> ScriptBuf {
    let json =
        format!(r#"{{"p":"crc-20","op":"swap","exe":"axbt,leaf","amt":"{digits}","slip":"2"}}"#);
    ScriptBuf::new_op_return(PushBytesBuf::try_from(json.into_bytes()).unwrap())
}

pub(super) fn exercise(rpc: &Client, wallet: &Address) {
    let secp = secp256k1::Secp256k1::new();
    let owner = secp256k1::Keypair::from_seckey_slice(&secp, &[3; 32]).unwrap();
    let limit = u64::MAX - 1;
    let args = Arguments::from_map(HashMap::from([
        (
            TemplateProgramWitness::parameter_from_str("MAX_AMOUNT"),
            SimValue::u64(limit),
        ),
        (
            TemplateProgramWitness::parameter_from_str("OWNER"),
            SimValue::u256(U256::from_byte_array(
                owner.x_only_public_key().0.serialize(),
            )),
        ),
    ]));
    let leaf = Leaf::new(include_str!("../../examples/marker_amount.simf"), args);
    let funding = leaf.fund(rpc, wallet);
    let prevout = TxOut {
        value: LOCKED,
        script_pubkey: leaf.address.script_pubkey(),
    };

    let environment = |script: ScriptBuf, sats: u64| {
        let mut tx = funding.tx().clone();
        tx.output.insert(
            0,
            TxOut {
                value: Amount::from_sat(sats),
                script_pubkey: script,
            },
        );
        BitcoinEnv::new(
            tx,
            std::slice::from_ref(&prevout),
            0,
            leaf.program.commit().cmr(),
            leaf.control_block.clone(),
        )
    };
    let witness = |env: &BitcoinEnv<Transaction>, digits: &str, len: u8| {
        let digest = secp256k1::Message::from_digest(env.c_tx_env().sighash_all().to_byte_array());
        let sig = secp.sign_schnorr_no_aux_rand(&digest, &owner);
        WitnessValues::from_map(HashMap::from([
            (
                TemplateProgramWitness::witness_from_str("DIGITS"),
                SimValue::list(
                    digits.bytes().map(SimValue::u8),
                    ResolvedType::u8(),
                    NonZeroPow2Usize::new(32).unwrap(),
                ),
            ),
            (
                TemplateProgramWitness::witness_from_str("LENGTH"),
                SimValue::u8(len),
            ),
            (
                TemplateProgramWitness::witness_from_str("SIGNATURE"),
                SimValue::byte_array(sig.serialize()),
            ),
        ]))
    };

    // The marker switches to OP_PUSHDATA1 between eleven and twelve digits.
    for digits in [
        "1",
        "200",
        "10000000000",
        "100000000000",
        "18446744073709551614",
    ] {
        let env = environment(marker(digits), 0);
        let spend = leaf.spend(&env, witness(&env, digits, digits.len() as u8));
        // A 20-digit marker may exceed the node's data-carrier relay policy.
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
        assert!(candidate["hash"].is_string(), "{digits}");
    }
    let mut nonminimal = marker("200").into_bytes();
    nonminimal.insert(1, 0x4c);
    // Re-sign each mutated transaction so signature failure cannot mask a marker error.
    for (script, sats, digits, len) in [
        (marker("201"), 0, "200", 3),
        (marker("200"), 0, "200", 2),
        (marker("200"), 1, "200", 3),
        (ScriptBuf::from_bytes(nonminimal), 0, "200", 3),
        (marker(""), 0, "", 0),
        (marker("0"), 0, "0", 1),
        (marker("01"), 0, "01", 2),
        (marker("2a0"), 0, "2a0", 3),
        (
            marker("18446744073709551615"),
            0,
            "18446744073709551615",
            20,
        ),
        (
            marker("18446744073709551616"),
            0,
            "18446744073709551616",
            20,
        ),
    ] {
        let env = environment(script, sats);
        assert!(
            leaf.program
                .satisfy_and_prune(witness(&env, digits, len), &env)
                .is_err(),
            "{digits}"
        );
    }
    let env = environment(marker("200"), 0);
    confirm(rpc, &leaf.spend(&env, witness(&env, "200", 3)), wallet);
}
