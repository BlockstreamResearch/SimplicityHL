use super::*;
use simplicityhl::simplicity::bitcoin::{
    hashes::{sha256, Hash},
    Txid,
};
use std::collections::HashSet;

const COLLATERAL: Amount = Amount::from_sat(335_208);
const TICKET: Amount = Amount::from_sat(3_000);

// Each row contains an AXBT Alpha wallet's vault output and quoted debt at COLLATERAL.
// The contract commits to the term and vault script; the claimed debt is a witness.
pub(super) fn spend_all_tiers(rpc: &Client, wallet: &Address) {
    let source = include_str!("../../examples/axbt_alpha_quote.simf");
    let mut leaves = Vec::new();
    let mut amounts = elementsd::bitcoincore_rpc::jsonrpc::serde_json::Map::new();
    let funding_amount = COLLATERAL + TICKET + TICKET + Amount::from_sat(2_000);
    for (i, row) in include_str!("alpha_tiers.csv").lines().skip(1).enumerate() {
        let fields: Vec<_> = row.split(',').collect();
        let days: u64 = fields[0].parse().unwrap();
        assert_eq!(days, i as u64 + 1);
        let vault = ScriptBuf::from_hex(fields[1]).unwrap();
        let debt: u64 = fields[2].parse().unwrap();
        let hash = sha256::Hash::hash(vault.as_bytes()).to_byte_array();
        let args = Arguments::from_map(HashMap::from([
            (
                TemplateProgramWitness::parameter_from_str("DAYS"),
                SimValue::u64(days),
            ),
            (
                TemplateProgramWitness::parameter_from_str("VAULT_SCRIPT_HASH"),
                SimValue::u256(U256::from_byte_array(hash)),
            ),
        ]));
        let leaf = Leaf::new(source, args);
        amounts.insert(leaf.address.to_string(), json!(funding_amount.to_btc()));
        leaves.push((days, leaf, vault, debt));
    }
    assert_eq!(leaves.len(), 100);
    assert_eq!(amounts.len(), leaves.len());
    let funding_id: Txid = rpc
        .call("sendmany", &[json!(""), Value::Object(amounts)])
        .unwrap();
    rpc.generate_to_address(1, wallet).unwrap();
    let funding = rpc
        .get_transaction(&funding_id, None)
        .unwrap()
        .transaction()
        .unwrap();
    let marker = ScriptBuf::new_op_return(br#"{"p":"crc-20","op":"open","tick":"axbt"}"#);
    let mut spends = HashSet::new();
    for (days, leaf, vault, debt) in leaves {
        let index = funding
            .output
            .iter()
            .position(|o| o.script_pubkey == leaf.address.script_pubkey())
            .unwrap();
        let tx = Transaction {
            version: transaction::Version::TWO,
            lock_time: absolute::LockTime::ZERO,
            input: vec![TxIn {
                previous_output: OutPoint::new(funding_id, index as u32),
                ..Default::default()
            }],
            output: vec![
                TxOut {
                    value: COLLATERAL,
                    script_pubkey: vault,
                },
                TxOut {
                    value: TICKET,
                    script_pubkey: wallet.script_pubkey(),
                },
                TxOut {
                    value: TICKET,
                    script_pubkey: wallet.script_pubkey(),
                },
                TxOut {
                    value: Amount::ZERO,
                    script_pubkey: marker.clone(),
                },
            ],
        };
        let env = BitcoinEnv::new(
            tx,
            &funding.output[index..=index],
            0,
            leaf.program.commit().cmr(),
            leaf.control_block.clone(),
        );
        let witness = WitnessValues::from_map(HashMap::from([(
            TemplateProgramWitness::witness_from_str("DEBT_ATOMS"),
            SimValue::u64(debt),
        )]));
        let spend = leaf.spend(&env, witness);
        if days == 21 {
            assert_eq!(debt, 283_880);
            for wrong in [debt - 1, debt + 1] {
                let mut bad = spend.clone();
                let mut stack = bad.input[0].witness.to_vec();
                assert_eq!(stack[0], debt.to_be_bytes());
                stack[0] = wrong.to_be_bytes().to_vec();
                bad.input[0].witness = Witness::from_slice(&stack);
                rejected(rpc, &bad);
            }
            let mut bad = spend.clone();
            bad.output[0].script_pubkey = wallet.script_pubkey();
            rejected(rpc, &bad);
            let mut bad = spend.clone();
            bad.output[3].script_pubkey = ScriptBuf::new_op_return(b"close");
            rejected(rpc, &bad);
            for sats in [335_206, 49_999] {
                let mut bad = spend.clone();
                bad.output[0].value = Amount::from_sat(sats);
                rejected(rpc, &bad);
            }
        }
        assert!(spends.insert(rpc.send_raw_transaction(&spend).unwrap()));
    }
    let block = rpc.generate_to_address(1, wallet).unwrap()[0];
    let confirmed: HashSet<_> = rpc
        .get_block(&block)
        .unwrap()
        .txdata
        .into_iter()
        .skip(1)
        .map(|tx| tx.compute_txid())
        .collect();
    assert_eq!(confirmed, spends);
}

fn rejected(rpc: &Client, tx: &Transaction) {
    let result = rpc.test_mempool_accept(&[tx]).unwrap().remove(0);
    assert!(!result.allowed);
    let reason = result.reject_reason.unwrap();
    assert!(reason.contains("Assertion failed inside jet"), "{reason}");
}
