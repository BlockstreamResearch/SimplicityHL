# Daemon integration tests

Run from the repository root using the shared workspace lockfile. Compile without a daemon:

```sh
cargo test --locked -p bitcoind-tests --test spend_utxo --no-run
```

To run, set `ELEMENTSD_EXE` to a Simplicity-enabled Elements daemon or enter `nix develop .#elements` ([daemon pin](elementsd-simplicity.nix)):

```sh
just check_integration
```

The daemon target is opt-in (`--test spend_utxo`), even with `--all-features`. CI only compiles it on Linux, macOS and Windows. Explicit runs use isolated regtest.

The Bitcoin integration test uses Bitcoin Inquisition `v29.2-inq-simplicity`.
It includes an AXBT Alpha quote example that checks the collateral output, open
marker and rounded debt using Bitcoin jets. The test funds one leaf per term
and mines all 100 spends in one block. The CSV contains the vault scripts and
reference debts produced by the Alpha wallet for 335,208 sats of collateral.
The two ticket outputs in this example pay the regtest wallet. Full vault
admission and token accounting are handled by the application.

```sh
BITCOIND_EXE=/path/to/bitcoind cargo test --locked -p bitcoind-tests --test bitcoin_spend_utxo
```
