use super::*;
use simplicityhl::num::NonZeroPow2Usize;
use simplicityhl::simplicity::bitcoin::{
    hashes::{sha256, Hash},
    Sequence, Txid,
};
use simplicityhl::types::TypeConstructible;
use simplicityhl::ResolvedType;

fn word(bytes: [u8; 32]) -> SimValue {
    SimValue::u256(U256::from_byte_array(bytes))
}

fn leaf(owner: &secp256k1::Keypair, sibling: &TxOut) -> Leaf {
    let args = Arguments::from_map(HashMap::from([
        (
            TemplateProgramWitness::parameter_from_str("SATS"),
            SimValue::u64(sibling.value.to_sat()),
        ),
        (
            TemplateProgramWitness::parameter_from_str("SCRIPT_HASH"),
            word(sha256::Hash::hash(sibling.script_pubkey.as_bytes()).to_byte_array()),
        ),
        (
            TemplateProgramWitness::parameter_from_str("OWNER"),
            word(owner.x_only_public_key().0.serialize()),
        ),
    ]));
    Leaf::new(include_str!("../../examples/parent_output.simf"), args)
}

fn parent(outpoint: OutPoint, sibling: TxOut, address: &Address) -> Transaction {
    Transaction {
        version: transaction::Version::TWO,
        lock_time: absolute::LockTime::ZERO,
        input: vec![TxIn {
            previous_output: outpoint,
            sequence: Sequence::MAX,
            ..Default::default()
        }],
        output: vec![
            sibling,
            TxOut {
                value: LOCKED,
                script_pubkey: address.script_pubkey(),
            },
        ],
    }
}

fn child_env(
    parent: &Transaction,
    vout: u32,
    leaf: &Leaf,
    wallet: &Address,
) -> BitcoinEnv<Transaction> {
    let tx = Transaction {
        version: transaction::Version::TWO,
        lock_time: absolute::LockTime::ZERO,
        input: vec![TxIn {
            previous_output: OutPoint::new(parent.compute_txid(), vout),
            ..Default::default()
        }],
        output: vec![TxOut {
            value: RETURNED,
            script_pubkey: wallet.script_pubkey(),
        }],
    };
    BitcoinEnv::new(
        tx,
        std::slice::from_ref(&parent.output[vout as usize]),
        0,
        leaf.program.commit().cmr(),
        leaf.control_block.clone(),
    )
}

fn proof(
    parent: &Transaction,
    env: &BitcoinEnv<Transaction>,
    owner: &secp256k1::Keypair,
) -> WitnessValues {
    let funding = parent.input[0].previous_output;
    let script = parent.output[0].script_pubkey.as_bytes();
    let key = parent.output[1].script_pubkey.as_bytes()[2..]
        .try_into()
        .unwrap();
    let msg = secp256k1::Message::from_digest(env.c_tx_env().sighash_all().to_byte_array());
    let sig = secp256k1::Secp256k1::new().sign_schnorr_no_aux_rand(&msg, owner);
    WitnessValues::from_map(HashMap::from([
        (
            TemplateProgramWitness::witness_from_str("FUNDING_TXID"),
            word(funding.txid.to_byte_array()),
        ),
        (
            TemplateProgramWitness::witness_from_str("FUNDING_VOUT"),
            SimValue::u32(funding.vout),
        ),
        (
            TemplateProgramWitness::witness_from_str("SIBLING_SCRIPT"),
            SimValue::list(
                script.iter().copied().map(SimValue::u8),
                ResolvedType::u8(),
                NonZeroPow2Usize::new(512).unwrap(),
            ),
        ),
        (
            TemplateProgramWitness::witness_from_str("OUTPUT_KEY"),
            word(key),
        ),
        (
            TemplateProgramWitness::witness_from_str("SIGNATURE"),
            SimValue::byte_array(sig.serialize()),
        ),
    ]))
}

pub(super) fn exercise(rpc: &Client, wallet: &Address) {
    let owner =
        secp256k1::Keypair::from_seckey_slice(&secp256k1::Secp256k1::new(), &[3; 32]).unwrap();
    let outpoint = OutPoint::new(
        Txid::from_byte_array(core::array::from_fn(|i| i as u8)),
        0x0102_0304,
    );
    // Compare the contract's serialization to rust-bitcoin's txid at CompactSize boundaries.
    for size in [0, 1, 252, 253, 511] {
        let sibling = TxOut {
            value: Amount::from_sat(0x0102_0304),
            script_pubkey: ScriptBuf::from_bytes(vec![0x51; size]),
        };
        let leaf = leaf(&owner, &sibling);
        let tx = parent(outpoint, sibling, &leaf.address);
        let env = child_env(&tx, 1, &leaf, wallet);
        assert!(
            leaf.program
                .satisfy_and_prune(proof(&tx, &env, &owner), &env)
                .is_ok(),
            "size {size}"
        );
    }

    // Give both outputs the same value so the vout check alone distinguishes the inputs.
    let equal_sats = TxOut {
        value: LOCKED,
        script_pubkey: ScriptBuf::new_op_return(b"state"),
    };
    let same_value_leaf = leaf(&owner, &equal_sats);
    let same_value_parent = parent(outpoint, equal_sats, &same_value_leaf.address);
    let wrong_index = child_env(&same_value_parent, 0, &same_value_leaf, wallet);
    assert!(same_value_leaf
        .program
        .satisfy_and_prune(
            proof(&same_value_parent, &wrong_index, &owner),
            &wrong_index
        )
        .is_err());

    let sibling = TxOut {
        value: Amount::ZERO,
        script_pubkey: ScriptBuf::new_op_return(b"state 42"),
    };
    let leaf = leaf(&owner, &sibling);
    let funding_id = rpc
        .send_to_address(
            wallet,
            Amount::from_sat(102_000),
            None,
            None,
            None,
            None,
            None,
            None,
        )
        .unwrap();
    rpc.generate_to_address(1, wallet).unwrap();
    let funding = rpc
        .get_transaction(&funding_id, None)
        .unwrap()
        .transaction()
        .unwrap();
    let index = funding
        .output
        .iter()
        .position(|o| {
            o.script_pubkey == wallet.script_pubkey() && o.value == Amount::from_sat(102_000)
        })
        .unwrap();
    let tx = parent(
        OutPoint::new(funding_id, index as u32),
        sibling,
        &leaf.address,
    );
    let signed = rpc
        .sign_raw_transaction_with_wallet(&tx, None, None)
        .unwrap();
    assert!(signed.complete);
    let signed = signed.transaction().unwrap();
    assert!(signed.input[0].script_sig.is_empty());
    assert!(!signed.input[0].witness.is_empty());
    assert_eq!(signed.compute_txid(), tx.compute_txid());
    confirm(rpc, &signed, wallet);
    let env = child_env(&signed, 1, &leaf, wallet);
    let reject_proof = |claimed: &Transaction| {
        assert!(leaf
            .program
            .satisfy_and_prune(proof(claimed, &env, &owner), &env)
            .is_err());
    };
    let mut wrong_funding = signed.clone();
    wrong_funding.input[0].previous_output.vout ^= 1;
    reject_proof(&wrong_funding);
    let mut wrong_script = signed.clone();
    wrong_script.output[0].script_pubkey = ScriptBuf::new_op_return(b"state 43");
    reject_proof(&wrong_script);
    let mut wrong_key = signed.clone();
    wrong_key.output[1].script_pubkey = ScriptBuf::from_bytes(vec![0; 34]);
    reject_proof(&wrong_key);

    let mut different_value = signed.clone();
    different_value.output[0].value = Amount::ONE_SAT;
    let other_env = child_env(&different_value, 1, &leaf, wallet);
    assert!(leaf
        .program
        .satisfy_and_prune(proof(&different_value, &other_env, &owner), &other_env)
        .is_err());
    confirm(rpc, &leaf.spend(&env, proof(&signed, &env, &owner)), wallet);
}
