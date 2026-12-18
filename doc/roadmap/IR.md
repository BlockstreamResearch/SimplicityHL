# Intermediate representations

Compiler output, the object format, and how parameters and witnesses get into a program.

| ID   | Name                     | Owner       | Status       |
|------|--------------------------|-------------|--------------|
| IR-1 | Parameters and witnesses | @LesterEvSe | Proposed     |
| IR-2 | Object file format       | @LesterEvSe | Proposed     |

## IR-1: Parameters and witnesses

`simc` compiles a program to a body that takes the parameter values as its input, and rust-simplicity puts the values
in front of it.

```text
simc:              source         → body f : P → 1
rust-simplicity:   f + values     → program, CMR
```

### Design

#### Body

`P` is the product of the parameter types, sorted by parameter name.
`simc` compiles `main` to a body `f` of type `P → 1`, in which `param::X` selects `X` from the input, as a function body selects its arguments.

In this program `P` is `(DEADLINE, TIMEOUT)`:

```rust
fn main() {
    jet::check_lock_height(param::TIMEOUT);
    jet::check_lock_time(param::DEADLINE);
}
```

Its body, where `;` is `comp`, `&` is `pair`, `O` is `take`, `I` is `drop` and `H` is `iden`:

```text
((IH; jet_check_lock_height) & (((OH; jet_check_lock_time) & unit); IH)); IH
```

`OH` selects `DEADLINE` and `IH` selects `TIMEOUT`.

rust-simplicity puts the values in front of the body as `comp (scribe p) f`, where `scribe p` is the constant tuple of
the values, sorted by name.
With `DEADLINE = 1700000000` (`0x6553f100`) and `TIMEOUT = 1000` (`0x000003e8`):

```text
const 0x6553f100000003e8; ((IH; jet_check_lock_height) & (((OH; jet_check_lock_time) & unit); IH)); IH
```

#### CMR

The CMR of the program is the CMR of `comp` over `scribe p` and `f`.
`CMR(f)` is the same for every instance, so a linker computes the CMR of an instance from `CMR(f)` and the values,
without the body.
`TemplateAst::instantiate` builds the same `comp (scribe p) f`, so it gives the same CMR as rust-simplicity.
This changes the CMR of every program with parameters.
The body is compiled without debug symbols, because debug symbols change the CMR.

#### Details

- Parameter names are global to the program, so IR-1 does not depend on MOD-1.
  Two uses can still read a parameter in different units, for example seconds in `main` and milliseconds in a module.
  Both are `u32` today, so the compiler can't tell them apart.
  With nominal types from TYPE-2, `Seconds` and `Millis` are different types, and using one parameter as both is a type
  error.
- A function that uses a parameter, directly or through a call, takes `P` as an extra input.
- A program without parameters has `P = 1`, and linking returns its body unchanged.
- Witnesses stay in `main`, so each witness name is one witness node.
- A constant in the source, such as `1000`, is compiled into the body and is not part of `P`.

### Scope

**Out of scope:** a syntax for parameters as arguments of `main`; programs keep `param::X`.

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

`body` is the body `f : P → 1` of IR-1 in Simplicity's bit encoding without witness data, in base64.
Its nodes come in post order, children first, and identical nodes are encoded once,
as rust-simplicity requires when it decodes a body.
`body_cmr` is `CMR(f)`, the same for every instance.

`params` are sorted by name, in the order of `P`.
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

The linker builds `comp (scribe p) f` as in IR-1 and gets a `1 → 1` program, which has no input and no output.
A parameter with no value is an error.
A witness with no value is an error too, unless it is in a branch that isn't taken.

### Scope

**In scope:** the JSON form, `provenance`, `simc --object`, and the linker in rust-simplicity.  
**Out of scope:** `signatures` for PSBT and PSET signers with the `#[sig]` attribute, the binary form, a hash of the jet
table, descriptors, and `source_type` for enums and user-defined types, which needs type identity (MOD-2, TYPE-2).
