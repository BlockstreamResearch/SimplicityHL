# Architecture Notes

## The effect of imports and flattening on the CMR

Imports and the flattening phase have **no impact** on the CMR. The underlying order of calculation is strictly determined by the `main` function.

For example, consider the following code:

```rust
fn a() -> u32 { 5 }
fn b() -> u32 { 6 }

fn main() {
    let a: u32 = a();
    let b: u32 = b();
    let (_, c): (bool, u32) = jet::add_32(a, b);
    assert!(jet::eq_32(c, 11));
}
```

It does not matter whether `fn a()` or `fn b()` is declared first; the driver can reorder these declarations as it sees fit without affecting the CMR.

The flattening phase behaves in the exact same way. It gives the program back as it is written, so it does not alter the execution order inside `main`. The CMR will change if and only if we explicitly modify the execution order (e.g., swapping the evaluation of `let a` and `let b`) within the `main` function itself.

Below are two scenarios where resolution errors corrupt the CMR:

1. Incorrect Aliasing or Function Substitution
If the resolution phase maps an alias to the wrong function, the compiler silently substitutes one implementation for another. Since the program logic has changed, the resulting CMR will be entirely different.

2. Entry Point Fallback (main hijacking)
The CMR is rooted at the main function of the entry file. If the compiler does not enforce this, it may pick up a main from a module instead. This completely changes the execution graph.

*Note: The scenarios listed above reflect bugs discovered during current testing. The list is ***not exhaustive*** and may be expanded as further testing uncovers additional edge cases.*

## Crate and Module Paths

The `crate` keyword starts an absolute path at the root module of the program, the file passed to `simc`. A `use` path must start with `crate`.

```rust
// Import the `add` function from the module `math`
use crate::math::add;
```

`use` never reads a file. It only looks names up in the modules of the program.

### Omitted Keywords

The `super` keyword for relative parent-module imports has not yet been implemented. All local imports should use absolute paths starting from the `crate` root.

## Namespace Separation in SimplicityHL

SimplicityHL uses distinct namespaces for types and values. This allows the same identifier to refer to different things depending on where it appears in the code — the compiler determines the correct interpretation from syntactic context, with no risk of collision.

``` Rust
fn foo() -> bool { false }
type foo = bool;

fn main() {
    let x: foo = false; // type namespace  - type alias
    assert!(foo());     // value namespace - function
}
```

## The "main" identifier in aliases

In SimplicityHL, the string "main" is reserved exclusively for the program's entry point function.
While a `TypeAlias` is technically allowed to use this name, we explicitly forbid aliasing imports
to "main" using the `as` keyword. This avoids complicating the compiler's resolution logic and
prevents accidental shadowing of the entry point.
