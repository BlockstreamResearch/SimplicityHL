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

The [Bitcoin marker example](examples/crc20/README.md) shows how a typed witness authenticates a complete JSON operation in a transaction output using imported source modules compiled into a single program.
