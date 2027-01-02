# Authenticating a readable operation in a Bitcoin output

This Bitcoin-target example authorizes a spend carrying one of the CRC20 marker shapes below. The wallet can read the JSON at output zero, select a typed `Operation` and supply its fields. A spending input commits to the compiled program. A marker on its own can be published by anyone.

The program reconstructs the complete output script from the typed witness. The protocol name, operation, field names, field order, delimiters and quotes come from the compiled modules. The modules check variable values and encode them into the same SHA-256 context. The envelope checks the minimal Bitcoin push, its actual length, the exact output script hash and a zero-satoshi output value. The owner's Schnorr signature authorizes the transaction with `sig_all_hash`.

## Wire forms

Each row starts with `{"p":"crc-20","op":`, followed by the quoted operation and the fields in the listed order. Every JSON value on the wire is a string. Square brackets in the table mark optional fields.

| Operation | Fields after `op` | Typed checks |
| --- | --- | --- |
| `deploy` | `tick, max, type="bonding"` | Positive whole-unit supply that fits in u64 after conversion to 10⁸ atoms per unit |
| `deploy` | `tick, type="cdp"` | CDP discriminator and ticker |
| `mint` | `tick` | Ticker |
| `transfer` | `tick, amt` | Positive atoms within the signer’s configured limit |
| `open`, `close` | `tick` | Distinct operations with the same field shape |
| `swap` | `init, amt, lock, [join], [slip]` | Ordered pair of distinct lowercase tickers, two positive input amounts, positive lock, optional full join, optional 0–99% slippage |
| `swap` | `exe, amt, slip, [ask]` | Ordered pair, positive input, 0.1–99% slippage. An optional positive directional price uses eight-place fixed point and requires LEAF/AXBT in either direction |
| `dao` | `vote="swap.lp_fee", up` or `vote="swap.lp_fee", down` | Exactly one direction and a positive stake within the signer’s limit |

The marker package preserves ticker case for token and CDP operations. Pair tickers are lowercase. Tickers occupy 1–64 ASCII bytes drawn from letters, digits, hyphen and underscore. The amount limit applies to each input in a swap, transfers and votes. The witness represents slippage in integer basis points, so 550 encodes as `"5.5"`. Vote direction, full join and quoted price are typed choices. Their wire fields appear only in the corresponding branch.

### A swap at the byte level

```json
{"p":"crc-20","op":"swap","exe":"axbt,leaf","amt":"200","slip":"2"}
```

This payload occupies 67 UTF-8 bytes. The script starts with `6a 43` (OP_RETURN and a direct push of 67 bytes). Offsets below are zero-based, end-exclusive, relative to the payload, and include the value's quotes.

| Field | Key bytes | Value bytes | Meaning |
| --- | --- | --- | --- |
| `p` | 1..4 | 5..13 | CRC20 protocol |
| `op` | 14..18 | 19..25 | Swap operation |
| `exe` | 26..31 | 32..43 | Sell AXBT for LEAF |
| `amt` | 44..49 | 50..55 | 200 input atoms |
| `slip` | 56..62 | 63..66 | 200 basis points |

The full script hashes to `d4238cba4df993978e21d933161a54e8fdeb95bee541c6240aa89a71451953ed`. These offsets illustrate this payload. Values can change length. The verifier derives field boundaries while encoding the operation and checks the length from the SHA-256 compression count and buffered bytes.

## Extending the example

1. Define the canonical wire bytes and their domain. Specify units, bounds, optional fields, ticker case and the positions of any additional outputs the operation requires.
2. Write a SimplicityHL handler that takes the envelope's SHA-256 context and the typed fields, appends the operation and its fields, and returns the context before the closing quote and brace. Reuse the ticker and decimal validators in `modules/fields.simf`. An operation with a different final JSON value type would require an explicit change to the envelope.
3. Import the handler in `main.simf`, add its typed enum variant and route it in the exhaustive match. A separately maintained package can supply the handler through another `--dep name=path` mapping. The resolver links the selected implementations at compile time. Adding an operation changes the program commitment for newly created outputs.
4. Extend the candidate builder in `bitcoind-tests/tests/bitcoin_spend_utxo/crc20_marker.rs`. Add a canonical transaction, a witness for a different operation and single-field mutations signed by the same owner. The bytes accepted by the contract remain authoritative even when a wallet's JSON parser accepts other spellings.

The modules demonstrate wire authentication. A full application also checks competing markers in other outputs, input ownership and destination rules, collateral admission, balances, pool settlement and the voting period as applicable. The basic mint and bonding deploy rows cover the field sets shown. Further profiles, including a mint lock schedule and additional launch parameters, need explicit handlers. A nonmatching marker cannot satisfy this example.

## Reproduce

From the repository root with simc 0.10.0:

```sh
dir=bitcoind-tests/examples/crc20
simc --target bitcoin -Z imports -Z enums --dep "crc20=$dir/modules" \
  --args "$dir/example.args" --json "$dir/main.simf"
```

For the published example arguments, the program CMR is `b0ee5f0369d7e50bb99dfae18fd1ebd29e3f845b2933b866c528dfb6f5e855a0`. It commits to the program and the instantiated parameters. The script hash above commits to a particular transaction output.

To run the signed transaction vectors, set `BITCOIND_EXE` to the Simplicity-enabled Bitcoin Inquisition daemon pinned in the test and run:

```sh
cargo test --locked -p bitcoind-tests --test bitcoin_spend_utxo
```

The test validates candidate blocks for all routes and confirms a signed swap on its isolated regtest chain. It checks invalid witnesses against the interpreter using signatures for the mutated transactions.
