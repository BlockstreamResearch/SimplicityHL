# Conditional compilation

Compiling the same source for different blockchain targets.

| ID    | Name                             | Owner | Status       |
|-------|----------------------------------|-------|--------------|
| CFG-1 | Compilation for separate targets | —     | Completed    |
| CFG-2 | Bitcoin support                  | —     | Completed    |
| CFG-3 | `cfg` flags                      | TBD   | Needs design |

## CFG-1: Compilation for separate targets

- [#438](https://github.com/BlockstreamResearch/SimplicityHL/pull/438) added `simc --target <elements|core>`, defaulting to `elements` (closes [#224](https://github.com/BlockstreamResearch/SimplicityHL/issues/224)).
- [#440](https://github.com/BlockstreamResearch/SimplicityHL/pull/440) removed `external-jets`. Library callers implement `ast::JetHinter` instead.

Target selection lives outside `.simf` files, using `--target`, `ast::JetHinter`, or project config such as Simplex `[project] target`.

## CFG-2: Bitcoin support

- [#437](https://github.com/BlockstreamResearch/SimplicityHL/pull/437) added `jet::bitcoin` in 0.9.0.
- [#436](https://github.com/BlockstreamResearch/SimplicityHL/pull/436) added `simc --target bitcoin`, `ast::BitcoinJetHinter`, `CompiledProgram::satisfy_and_prune`, and a Bitcoin Inquisition regtest test in 0.10.0.

The target is part of program identity. The same source can yield different CMRs across targets, even with identical program bytes.

Follow-ups are [#455](https://github.com/BlockstreamResearch/SimplicityHL/issues/455) for per-target regression binaries and [#459](https://github.com/BlockstreamResearch/SimplicityHL/issues/459) for Bitcoin jet docs and `codegen`.

## CFG-3: `cfg` flags

Needs design ([t/88](https://community.simplicity-lang.org/t/88)).
