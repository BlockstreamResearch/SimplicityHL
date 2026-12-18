# Intermediate representations

Compiler output, the object format, and how parameters and witnesses get into a program.

| ID   | Name                     | Owner       | Status       |
|------|--------------------------|-------------|--------------|
| IR-1 | Parameters and witnesses | @LesterEvSe | Proposed     |
| IR-2 | Object file format       | @LesterEvSe | Proposed     |

## IR-1: Parameters and witnesses

`simc` compiles a program without its parameter values, and rust-simplicity fills them in later.

```text
simc:              source         → body with slots
rust-simplicity:   body + values  → program, CMR
```

### Design

#### Slots

`simc` compiles `main` to a body of type `1 → 1`, which has a slot in place of each use of a parameter.
A slot is a `fail` node: a Simplicity node that always fails and carries 64 bytes of data.
The data is the SHA-512 of the parameter as the source spells it, so it tells which parameter the slot belongs to.

In this program the timeout is a parameter:

```rust
fn main() {
    jet::check_lock_height(param::TIMEOUT);
}
```

The call compiles to the jet with a slot as its input:

```text
comp (fail sha512("param::TIMEOUT")) jet_check_lock_height
```

Then rust-simplicity replaces every slot, the whole `fail` node, with `comp unit (scribe value)`, where `value` is the
value of its parameter, and infers the types again.
With `TIMEOUT = 1000` the call becomes:

```text
comp (comp unit (scribe 1000)) jet_check_lock_height
```

#### CMR

The CMR depends on the parameter values, so a program has a different CMR for each set of values.
For the same values, filling the slots in rust-simplicity gives the same CMR as `TemplateAst::instantiate` in
SimplicityHL.

Both are compiled without debug symbols, because they change the CMR.

#### Details

- Parameter names are global to the program, so IR-1 does not depend on MOD-1.
- Witnesses stay in `main`, so each witness name is one witness node.
- A constant in the source, such as `1000`, is compiled into the body and has no slot.

## IR-2: Object file format

`simc --object` writes the body of IR-1 and the types of its parameters and witnesses as an object.
A linker in rust-simplicity fills in the parameter values.

### Design

#### Object

The heir can spend after a timeout:

```rust
fn main() {
    jet::check_lock_height(param::TIMEOUT);
    let msg: u256 = jet::sig_all_hash();
    jet::bip_0340_verify((param::HEIR_KEY, msg), witness::HEIR_SIG);
}
```

The object of this program:

```json
{
  "sof_version": 0,
  "jet_set": { "name": "elements" },
  "body": "<base64>",
  "body_cmr": "<hex>",
  "source_language": "simplicityhl",
  "params": [
    { "name": "HEIR_KEY", "type": "2^256", "source_type": "Pubkey" },
    { "name": "TIMEOUT",  "type": "2^32",  "source_type": "Height" }
  ],
  "witnesses": [
    { "name": "HEIR_SIG", "type": "2^512", "source_type": "Signature" }
  ],
  "provenance": {
    "compiler": "simc",
    "compiler_version": "0.10.0",
    "sources": [{ "path": "last_will.simf", "sha256": "<hex>" }]
  }
}
```

[sof-object.schema.json](sof-object.schema.json) describes the JSON form.

A change to how a linker reads an object bumps `sof_version`.

`jet_set.name` is `bitcoin` or `elements`, the jet set the body is decoded with.

`body` is the Simplicity bit encoding of the body without witness data, in base64.
`body_cmr` is the CMR of the body with its slots unfilled, so it is the same for every instance.

`params` are sorted by name.
`witnesses` lists the witness nodes of the body in non-sharing post order, the order in which a linker fills them.

Types are in canonical text form: `1`, `2`, `2^N`, `A+B`, `A*B`, `A?` and parentheses.
`source_language` and `source_type` are optional, for tools that know the source language.
Linkers ignore them.
`simc` writes `source_type` only when every type name in it is built in, such as `Pubkey` or `Either<Signature, u256>`.
A type alias is written as the type it stands for, and a type with an enum gets no `source_type`.

#### Provenance

`provenance` records what the object was compiled from: the compiler, its exact version, and the SHA-256 of each
source file.
The entry file comes first, then the files it loads, sorted by path.
Paths are relative to the directory of the entry file.
An optional `repository` gives a URL and a commit to fetch the sources from.
Linkers ignore `provenance`.

#### Linking

The linker fills the slots as in IR-1 and gets a `1 → 1` program, which has no input and no output.
A parameter with no value is an error.
A witness with no value is an error too, unless it is in a branch that isn't taken.

### Scope

**In scope:** the JSON form, `provenance`, `simc --object`, and the linker in rust-simplicity.  
**Out of scope:** `signatures` for PSBT and PSET signers with the `#[sig]` attribute, the binary form, a hash of the jet
table, descriptors, and `source_type` for enums and user-defined types, which needs type identity (MOD-2, TYPE-2).
