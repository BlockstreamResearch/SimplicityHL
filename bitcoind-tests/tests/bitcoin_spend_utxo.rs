//! Pinned node: Bitcoin Inquisition `v29.2-inq-simplicity`
//! (https://github.com/delta1/bitcoin/releases/tag/v29.2-inq-simplicity).

use std::collections::HashMap;
use std::str::FromStr;

use elementsd::bitcoincore_rpc::jsonrpc::serde_json::{json, Value};
use elementsd::bitcoincore_rpc::{Client, RpcApi};
use elementsd::bitcoind::{self, BitcoinD};
use simplicityhl::ast::BitcoinJetHinter;
use simplicityhl::num::U256;
use simplicityhl::simplicity::bitcoin::{
    absolute, block, consensus, secp256k1, taproot, transaction, Address, Amount, Block, Network,
    OutPoint, ScriptBuf, Transaction, TxIn, TxOut, Witness,
};
use simplicityhl::simplicity::jet::BitcoinEnv;
use simplicityhl::simplicity::Cost;
use simplicityhl::value::ValueConstructible;
use simplicityhl::{
    Arguments, CompiledProgram, TemplateProgramWitness, Value as SimValue, WitnessNameToValueMap,
    WitnessValues,
};

/// The tapleaf version of Simplicity programs on the pinned node.
const SIMPLICITY_LEAF_VERSION: u8 = 0xbe;
const UNSPENDABLE_INTERNAL_KEY: &str =
    "50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0";

const LOCKED: Amount = Amount::from_sat(100_000);
const RETURNED: Amount = Amount::from_sat(99_000);

fn simplicity_deployment(rpc: &Client) -> Value {
    rpc.call::<Value>("getdeploymentinfo", &[]).unwrap()["deployments"]["simplicity"].clone()
}

/// Activate the node's Simplicity deployment: after the first period it accepts
/// one block signalling activation, and it is active two periods later.
fn activate_simplicity(rpc: &Client, address: &Address) {
    rpc.generate_to_address(144, address).unwrap();
    let deployment = simplicity_deployment(rpc);
    assert_eq!(deployment["heretical"]["status"], "started");

    let signal = deployment["heretical"]["signal_activate"].as_str().unwrap();
    let version = i32::from_str_radix(signal.trim_start_matches("0x"), 16).unwrap();

    let template: Value = rpc
        .call(
            "generateblock",
            &[json!(address.to_string()), json!([]), json!(false)],
        )
        .unwrap();
    let mut block: Block =
        consensus::encode::deserialize_hex(template["hex"].as_str().unwrap()).unwrap();

    block.header.version = block::Version::from_consensus(version);
    while block.header.validate_pow(block.header.target()).is_err() {
        block.header.nonce += 1;
    }
    rpc.submit_block(&block).unwrap();

    rpc.generate_to_address(288, address).unwrap();
    assert_eq!(simplicity_deployment(rpc)["active"], true);
}

/// Return the length of the shortest all-zero item that, added to the bottom
/// of `stack`, gives the input enough budget for `cost`, or `None` if it already has enough.
///
/// TapSimplicity pads with this item instead of an annex, and rejects padding
/// that is longer than needed.
/// An annex is at least one byte (its 0x50 tag), but this item may be empty.
fn padding_size(cost: Cost, stack: &[Vec<u8>]) -> Option<usize> {
    if cost.is_budget_valid(stack) {
        return None;
    }
    let mut padded = vec![vec![]];
    padded.extend_from_slice(stack);
    if cost.is_budget_valid(&padded) {
        return Some(0);
    }
    // Any other item adds as many bytes as an annex of the same length.
    cost.get_annex_padding_size(stack)
}

/// A Simplicity program in a single-leaf taproot output.
struct Leaf {
    program: CompiledProgram,
    script: ScriptBuf,
    control_block: taproot::ControlBlock,
    address: Address,
}

impl Leaf {
    fn new(source: &str, arguments: Arguments) -> Self {
        let program =
            CompiledProgram::new(source, arguments, false, Box::new(BitcoinJetHinter::new()))
                .unwrap();
        Self::from_program(program)
    }

    fn from_program(program: CompiledProgram) -> Self {
        // The tapleaf script is the program's CMR.
        let script = ScriptBuf::from_bytes(program.commit().cmr().as_ref().to_vec());
        let leaf_version = taproot::LeafVersion::from_consensus(SIMPLICITY_LEAF_VERSION).unwrap();
        let internal_key = secp256k1::XOnlyPublicKey::from_str(UNSPENDABLE_INTERNAL_KEY).unwrap();
        let info = taproot::TaprootBuilder::new()
            .add_leaf_with_ver(0, script.clone(), leaf_version)
            .unwrap()
            .finalize(&secp256k1::Secp256k1::new(), internal_key)
            .unwrap();
        let control_block = info.control_block(&(script.clone(), leaf_version)).unwrap();
        let address = Address::p2tr_tweaked(info.output_key(), Network::Regtest);

        Self {
            program,
            script,
            control_block,
            address,
        }
    }

    /// Fund the leaf and return the environment of a transaction that spends it to `to`.
    fn fund(&self, rpc: &Client, to: &Address) -> BitcoinEnv<Transaction> {
        let txid = rpc
            .send_to_address(&self.address, LOCKED, None, None, None, None, None, None)
            .unwrap();
        rpc.generate_to_address(1, to).unwrap();
        let funding = rpc
            .get_transaction(&txid, None)
            .unwrap()
            .transaction()
            .unwrap();
        let vout = funding
            .output
            .iter()
            .position(|out| out.script_pubkey == self.address.script_pubkey())
            .unwrap();

        let tx = Transaction {
            version: transaction::Version::TWO,
            lock_time: absolute::LockTime::ZERO,
            input: vec![TxIn {
                previous_output: OutPoint::new(txid, vout as u32),
                ..Default::default()
            }],
            output: vec![TxOut {
                value: RETURNED,
                script_pubkey: to.script_pubkey(),
            }],
        };
        BitcoinEnv::new(
            tx,
            &[funding.output[vout].clone()],
            0,
            self.program.commit().cmr(),
            self.control_block.clone(),
        )
    }

    /// Satisfy the program in `env` and return the spending transaction, padded if needed.
    fn spend(&self, env: &BitcoinEnv<Transaction>, witness: WitnessValues) -> Transaction {
        let satisfied = self.program.satisfy_and_prune(witness, env).unwrap();
        let (program_bytes, witness_bytes) = satisfied.redeem().to_vec_with_witness();
        let mut stack = vec![
            witness_bytes,
            program_bytes,
            self.script.to_bytes(),
            self.control_block.serialize(),
        ];
        if let Some(len) = padding_size(satisfied.redeem().bounds().cost, &stack) {
            stack.insert(0, vec![0; len]);
        }

        let mut tx = env.tx().clone();
        tx.input[0].witness = Witness::from_slice(&stack);
        tx
    }
}

/// Broadcast `tx` and check that it confirms.
/// The node runs the Simplicity program; a rejection reports its reason.
fn confirm(rpc: &Client, tx: &Transaction, to: &Address) {
    let txid = rpc.send_raw_transaction(tx).unwrap();
    rpc.generate_to_address(1, to).unwrap();
    let confirmations = rpc.get_transaction(&txid, None).unwrap().info.confirmations;
    assert_eq!(confirmations, 1);
}

fn spend_p2pk(rpc: &Client, wallet: &Address) {
    let secp = secp256k1::Secp256k1::new();
    let key = secp256k1::Keypair::from_seckey_slice(&secp, &[1; 32]).unwrap();
    let arguments = Arguments::from_map(HashMap::from([(
        TemplateProgramWitness::parameter_from_str("ALICE_PUBLIC_KEY"),
        SimValue::u256(U256::from_byte_array(key.x_only_public_key().0.serialize())),
    )]));
    let leaf = Leaf::new(include_str!("../examples/p2pk.simf"), arguments);
    let env = leaf.fund(rpc, wallet);

    let sighash = env.c_tx_env().sighash_all().to_byte_array();
    let signature = secp.sign_schnorr_no_aux_rand(&secp256k1::Message::from_digest(sighash), &key);
    let witness = WitnessValues::from_map(HashMap::from([(
        TemplateProgramWitness::witness_from_str("ALICE_SIGNATURE"),
        SimValue::byte_array(signature.serialize()),
    )]));
    confirm(rpc, &leaf.spend(&env, witness), wallet);
}

/// `hash_loop` costs more than its witness stack pays for, so it needs padding.
fn spend_hash_loop(rpc: &Client, wallet: &Address) {
    let leaf = Leaf::new(
        include_str!("../examples/hash_loop.simf"),
        Arguments::default(),
    );
    let env = leaf.fund(rpc, wallet);

    let tx = leaf.spend(&env, WitnessValues::default());
    assert_eq!(tx.input[0].witness.len(), 5, "hash_loop needs padding");
    confirm(rpc, &tx, wallet);
}

/// Activating Simplicity mines over 400 blocks, so all spends share one node.
#[test]
fn bitcoin_spend_utxo() {
    let mut conf = bitcoind::Conf::default();
    conf.args.push("-vbparams=simplicity:0:9223372036854775807");
    // Without this, the wallet syncs to disk on every block, and mining a few hundred
    // blocks can outlast the RPC client's 15 s timeout.
    conf.args.push("-unsafesqlitesync");
    let exe = bitcoind::exe_path().expect("set BITCOIND_EXE to a Simplicity-enabled bitcoind");
    let daemon = BitcoinD::with_conf(exe, &conf).unwrap();
    let rpc = daemon.create_wallet("wallet").unwrap();
    let wallet = rpc
        .get_new_address(None, None)
        .unwrap()
        .require_network(Network::Regtest)
        .unwrap();

    activate_simplicity(&rpc, &wallet);

    spend_p2pk(&rpc, &wallet);
    marker_amount::exercise(&rpc, &wallet);
    crc20_marker::exercise(&rpc, &wallet);
    spend_hash_loop(&rpc, &wallet);
}

#[path = "bitcoin_spend_utxo/marker_amount.rs"]
mod marker_amount;

#[path = "bitcoin_spend_utxo/crc20_marker.rs"]
mod crc20_marker;

/// A cost one weight unit over the budget needs an empty padding item, where an annex
/// would need its tag byte.
#[test]
fn padding_size_of_one_weight_unit() {
    let stack = vec![vec![0; 64], vec![0; 100], vec![0; 32], vec![0; 33]];
    // 1 item count byte, 4 length bytes, the items, and 50 weight units of offset.
    let budget = 1 + 4 + 64 + 100 + 32 + 33 + 50;

    assert_eq!(
        padding_size(Cost::from_milliweight(budget * 1000), &stack),
        None
    );

    let cost = Cost::from_milliweight((budget + 1) * 1000);
    assert_eq!(padding_size(cost, &stack), Some(0));
    assert_eq!(cost.get_annex_padding_size(&stack), Some(1));

    let cost = Cost::from_milliweight((budget + 2) * 1000);
    assert_eq!(padding_size(cost, &stack), Some(1));
}
