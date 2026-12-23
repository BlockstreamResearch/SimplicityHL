# Intermediate representations

Compiler output, the object format, and how parameters and witnesses get into a program.

| ID   | Name                     | Owner       | Status       |
|------|--------------------------|-------------|--------------|
| IR-1 | Parameters and witnesses | @LesterEvSe | Proposed     |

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
