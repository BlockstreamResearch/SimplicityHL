# Intermediate representations

Compiler output, the object format, and how parameters and witnesses get into a program.

| ID   | Name                     | Owner       | Status       |
|------|--------------------------|-------------|--------------|
| IR-1 | Parameters and witnesses | @LesterEvSe | Proposed     |
| IR-2 | Canonical CMR            | TBD         | Needs design |
| IR-3 | Object file format       | TBD         | Needs design |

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
