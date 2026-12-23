# Module system

Rust-2018-style modules, external crates, and content-based identity.

| ID    | Name              | Owner   | Status       |
|-------|-------------------|---------|--------------|
| MOD-1 | Internal modules  | @KyrylR | Proposed     |
| MOD-2 | External crates   | @KyrylR | Proposed     |
| MOD-3 | External crates 2 | TBD     | Needs design |

## MOD-1: Internal modules

`mod x;` loads `x.simf` or `x/mod.simf`.
`use` only brings names into scope.

### Design

#### Syntax

- `mod x;` declares module `x` and loads its items from a file.
- `mod x { ... }` declares it inline.
- Both may be `pub`.
- `mod x;` means exactly `mod x { <items of the file> }` at the same place. Flattening does that replacement and nothing
  else.

#### File layout

There is one layout rule.
Every module owns a directory for the files of its child modules:

- the crate root file `main.simf` owns the directory it is in;
- the module file `D/x.simf` owns `D/x/`;
- the module file `D/x/mod.simf` owns `D/x/`, the directory it is in;
- the inline module `mod y { ... }` inside a module that owns `D` owns `D/y/`.

So `mod math;` in `main.simf` loads `math.simf` or `math/mod.simf`, `mod ops;` in either of them loads `math/ops.simf`
or `math/ops/mod.simf`, and `mod z;` inside an inline `mod n { }` of the root loads `n/z.simf` or `n/z/mod.simf`.

Both forms are allowed for every module, with or without child modules.
Exactly one of `D/x.simf` and `D/x/mod.simf` must exist.
If both do, `mod x;` is an error, as in Rust (E0761).

Every component of the path below the crate root's directory must match exactly.
Each directory and the file name (`x.simf` or `mod.simf`), checked against the listing of the parent directory.
So `mod Utils;` does not load `utils.simf` or `utils/mod.simf`, on a case-insensitive file system either.
A candidate that fails the check is missing.
With `Utils.simf` and `utils/mod.simf`, `mod utils;` loads the latter.
A directory is checked only when a file below it is loaded, so an inline module without file children needs none.

Module names are identifiers, so the character set is already restricted and there is no `-`/`_` conversion.

Each file is loaded at most once.
This rejects `mod main;` in `main.simf` and two declarations that reach one file through symbolic links.

`use` never reads a file of the crate.
`use` only looks names up in the module tree that `mod` declarations built.

A file is part of the crate only if a `mod` declares it.
An undeclared `x.simf` or `x/mod.simf` is never opened.
Suggesting the `mod x;` to add when a `use crate::x::...` fails is left to DIAG.

#### The crate directory

The crate root in MOD-1 is defined by passing the file that is passed to `simc` for the compilation. `simc foo.simf`
makes `foo.simf` the root of the crate, whatever it's named.
The directory of the crate root file anchors the module tree, and module files must stay inside it.

A manifest that names the crate root is a question for MOD-2 or a build tool, because only crates with several roots
need one.

#### Paths

`crate::a::b` starts at the crate root.

`self::a` starts at the current module.

`super::a` starts at the parent module.
`super::super::a` goes up twice.
`super` cannot go above the crate root.

Any other first segment is an error.
Naming another crate is MOD-2.

`self`, `super`, `crate`, `use`, `mod`, `pub` are reserved keywords. There are no glob imports and no qualified paths in
expressions.

#### Visibility

Items and modules are private unless marked `pub`.

A private item or module is visible in the module that declares it and in every module below it, as in Rust.

A `use` may keep or narrow the visibility of what it imports, never widen it.
`pub use` of a private item or module is rejected at the `use`, as in Rust (E0364, E0365).
Otherwise a descendant could publish its ancestor's private items to the whole crate.

A public item of a private module may be re-exported with `pub use` (the facade pattern).

Privacy is checked against the module that holds a binding, by identity, so it does not matter through which alias a
module is reached.
In

```rust
mod a {
    fn secret() {}

    mod child {
        use crate::a as p;
        use self::p::secret;
    }
}
```

`child` sees `secret`.

#### Order and cycles

A `mod`, a `use` or any other item is position independent.
The position does not impact what an import resolves to, what a function body or a type sees, whether the program
compiles, and its CMR.

Cyclic `use` is allowed.
Modules may import from each other in both directions, which is handled by the multi-pass resolver.
Imports that can only be resolved through each other are reject, same as in Rust.

See import cycles examples in the table below

| Program                                                                                    | Result                                                                                                       |
|--------------------------------------------------------------------------------------------|--------------------------------------------------------------------------------------------------------------|
| `mod a { use crate::b::g; pub fn f() … } mod b { use crate::a::f; pub fn g() … }`          | Compiles. The two modules import from each other, but every name's chain ends at a `fn`.                     |
| `mod a { pub use crate::b::f; } mod b { pub use crate::a::f; }`                            | `ImportCycle`: `crate::b::f -> crate::a::f -> crate::b::f`                                                   |
| The same with three modules, a → b → c → a                                                 | `ImportCycle`                                                                                                |
| `mod a { pub use crate::b::f; } mod b { pub fn f() … }`, then `use crate::a::f;`           | Compiles. The chain reaches a real definition, so there's no cycle.                                          |
| `use crate::q as p; use crate::p as q;` (module aliases)                                   | `ImportCycle`: `crate::q -> crate::p -> crate::q`                                                            |
| `mod a { pub use crate::b::m; } mod b { pub use crate::a::m; }` plus `use crate::a::m::f;` | `ImportCycle`, reported once. The path through `m` isn't reported again.                                     |
| `use crate::f;` at the crate root, with no `f`                                             | "Item `f` could not be found". Strictly, this is a cycle of length 1, but "not found" is the useful message. |

Names are resolved in three passes:

1. Collect

Every module gets an identity, and every function, type alias and enum a definition.
The names that items declare are bound in their module, one binding per name in each of the two namespaces.
Types and modules share one, as in Rust, and functions have the other.

2. Resolve imports

Each `use` looks its names up by module identity, in the complete set of names of the module it names, including what
that module imports itself.
While a name it needs is not bound yet, it waits for it.
This runs until no import binds anything new, so it computes the least fixed point, which does not depend on the order
of the steps.
A name gets its binding in a namespace once, and a step runs again only when a name it waits for gets bound, at most
twice per name, so the pass takes time linear in the number of imports and path segments.

3. Order and analyze the definitions

For each function, type alias, enum and `main`, collect the names it uses, in its signature, its body or its type, and
look them up in the tables.
Order the definitions so that each comes after the ones it uses.
The strongly connected components of this graph, found by an iterative search that visits the definitions in source
order.
So analysis never stops inside one definition to analyze another, and deep chains does not need a deep recursion.
A program whose definitions all come before their uses keeps its source order.
A component that uses itself is a recursion, reported where a definition uses one that is not analyzed yet, which
happens once for a simple cycle.

A module is referred to by its identity.

A module binds a name at most once in each namespace, whether by items or imports, and there is no shadowing between
them.

There are two namespaces.
Types (type aliases and enums) and modules share one.
So a function may share its name with a type or with a module:

```rust
mod m {}
fn m() {}

type t = u8;
fn t() {}
```

A module and a type of the same name in one module are an error, whichever comes first, 
and whether items or imports bind them:

```rust
mod m {}
type m = u8; // Item `m` was defined multiple times
```

The second binding in source order is reported.
If both bindings are of the same kind, it gets the error of that kind.
If one is a module and the other a type, it is `RedefinedItem`.
See the table below.

| Second binding in source order                                        | Error                                                                  | Should be the same on master?          |
|-----------------------------------------------------------------------|------------------------------------------------------------------------|----------------------------------------|
| `fn f() {}` after `fn f() {}`                                         | `FunctionRedefined` ("Function `f` was defined multiple times")        | yes                                    |
| `type T = u16;` after `type T = u8;`                                  | `RedefinedAlias`                                                       | yes                                    |
| `fn f() {}` after `use crate::a::f;`                                  | `FunctionRedefined`, at the `fn`                                       | yes                                    |
| `use crate::a::f;` after `fn f() {}`                                  | `RedefinedItem` ("Item `f` was defined multiple times"), at the `use`  | yes                                    |
| `use crate::b::f;` after `use crate::a::f;`                           | `RedefinedItem`, at the second `use`                                   | yes                                    |
| `mod x {}` after `mod x {}`                                           | `ModuleRedefined`                                                      | no (such behaviour is more consistent) |
| `type m = u8;` after `mod m {}`                                       | `RedefinedItem` ("Item `m` was defined multiple times"), at the `type` | no (master compiles it)                |
| `mod m {}` after `type m = u8;` or `enum m`                           | `RedefinedItem`, at the `mod`                                          | no (master compiles it)                |
| `use` of a type after `mod m {}`, or of a module after `type m = u8;` | `RedefinedItem`, at the `use`                                          | no                                     |
| `fn m() {}` next to `mod m {}` or `type m = u8;`                      | none, they are in different namespaces                                 | yes                                    |

A local item never hides an import of the same name, and an import never hides a local item.
Both are errors.
Rust does the same for explicit imports (E0255). This applies to names at module level only.

Everywhere else, MOD-1 makes item order irrelevant.
During error reporting it still needs a fixed rule for which duplicate to report, and it reports the second one in
source order.
For functions, type aliases and imports, that's the same place master reports.

For modules it isn't.
Master reports `ModuleRedefined` at the start of the file (snippet below, line 1), while the branch reports it at the
second `mod x {}` (snippet below, line 2).

```rust
mod x {}
mod x {}
```

On master an item sees only the definitions above it, so every program that master compiles has its definitions before
their uses.
Such a program keeps its source order in pass 3, so it compiles to the same program, debug symbols included.

Existing programs see four changes:

- programs rejected only because of the order of their items now compile;
- a function that calls itself is reported as `RecursiveFunction` instead of as an undefined function;
- `self` and `super` are keywords, so they can no longer name a function, type, variable or module;
- a `use` no longer loads a file, and `--dep` is removed.

Item order does not reach the CMR (see `doc/architecture.md`).
With `--debug`, debug symbols are numbered in the order in which analysis reaches the calls, so a reordered program can
get a different debug CMR, as moving a function already could on master.
A flattened program keeps the source order, so it gets the same debug CMR as the multi-file one.

In summary, we have the following:

| Program                                                                                                                  | MOD-1                           |
|--------------------------------------------------------------------------------------------------------------------------|---------------------------------|
| Any order of `mod`, `use` and other items, with an acyclic module graph                                                  | accepted, same CMR in any order |
| A function above the `use` it needs, or above the function it calls                                                      | accepted                        |
| A `use` through an alias that a later `use` makes, also when another import binds the same name as a function            | accepted in every order         |
| Two modules import from each other (`mod a { use crate::b::g; pub fn f() {} } mod b { use crate::a::f; pub fn g() {} }`) | accepted                        |
| Re-exports that only resolve through each other (`mod a { pub use crate::b::f; } mod b { pub use crate::a::f; }`)        | rejected, `ImportCycle`         |
| Functions of two modules that call each other                                                                            | rejected, `RecursiveFunction`   |

Resolving by identity needs no order of modules, so MOD-1 does not sort them. Crate blocks are MOD-2.

#### Diagnostics

All of the above are collected without stopping at the first one.
A module whose file is missing, ambiguous, outside the crate directory or loaded already stays in the tree without
items, so paths into it are not reported again.

Each import cycle is reported once, as one strongly connected component of the imports that stayed unresolved.
An import that could only import itself, such as `use crate::typo;` at the crate root, is reported as not found.

Analysis goes on after a failed import or a broken item, and reports the errors of the items that do not depend on them.

Examples of error for common situations:

| Situation                                                                       | Error                                                                  | Reported at                        |
|---------------------------------------------------------------------------------|------------------------------------------------------------------------|------------------------------------|
| `mod x;` and neither `x.simf` nor `x/mod.simf`                                  | `ModuleFileNotFound`: names both expected paths                        | the `mod x;` declaration           |
| `mod x;` and both `x.simf` and `x/mod.simf`                                     | `ModuleFileAmbiguous`: names both files                                | the `mod x;` declaration           |
| A name bound twice in one namespace of a module, by items or imports in any mix | `FunctionRedefined`/`RedefinedAlias`/`ModuleRedefined`/`RedefinedItem` | the second binding in source order |
| A `use` path through a name that is a type, not a module                        | `NotAModule` ("`m` is a type, not a module")                           | the `use`                          |
| A file reached twice, including `mod main;`                                     | `ModuleFileLoadedTwice`                                                | the second declaration             |
| A module file that resolves outside the crate directory                         | `ModuleFileOutsideCrate`                                               | the declaration                    |
| Imports that can only be resolved through each other                            | `ImportCycle`                                                          | a `use` in the cycle               |
| A function that calls itself, directly or through others                        | `RecursiveFunction`, once for a simple cycle                           | the call that closes the cycle     |
| A type alias or enum defined in terms of itself                                 | `RecursiveAlias`, once for a simple cycle                              | the type that closes the cycle     |
| `pub use` of a private item or module                                           | `PrivateItemReexported`                                                | the `use`                          |
| `super` above the crate root                                                    | `SuperAboveCrateRoot`                                                  | the `use`                          |
| A `use` path that starts with another name                                      | `MissingCrateKeyword`                                                  | the `use`                          |
| `mod x;` compiled from a single string (`TemplateAst::new`)                     | `ModuleFileNotLoaded`: suggests `mod x { ... }`                        | the declaration                    |
| An enum in a module file                                                        | `Grammar`: enums only at the top level of the root file                | the enum                           |

Note regarding enums: it is responsibility of MOD-2 and TYPE-2 to make enums "work".

#### Dependencies

MOD-1 removes the file-based dependencies. 
The `--dep` and `--project-root` flags, and the `unit_N` modules that were generated for dependency files.
A program is one crate until MOD-2 brings dependencies back as crates with root files of their own.

#### Flattening

The items of the root file stay at the top level of the flattened program, with each `mod x;` replaced by `mod x { ... }`.
Name resolution does not change the flattened program, which keeps the source order.
So `fn main` stays at the root, and enums of the root file survive flattening (issue #380).

Flattening is idempotent: `flatten(flatten(p)) == flatten(p)`.

The flattened program compiles to the same CMR as the multi-file one.

### Scope

In scope:
`mod x;`, the file layout, `crate::`/`self::`/`super::`, the visibility rule, position-independent name resolution with
cyclic `use`, cycle, recursion and file diagnostics, recovery from broken and private imports, flattening, removing the
file-based `--dep` dependencies, and removing the `-Z imports` gate.

Out of scope:
crates and `CrateId` (MOD-2), compatibility (MOD-3), enums outside the root file and nominal type identity (TYPE-2),
glob imports, qualified paths in expressions, `pub(crate)`.

## MOD-2: External crates

A dependency is a crate with its own root file, MOD-1 module tree, and named dependencies.
The caller passes the root files and dependency mappings (`--dep`) to the compiler as an acyclic graph.
Manifests and package resolution belong to the build tool.
Two crates are considered the same by their content-based `CrateId`.

### Design

#### Crates

A crate consists of three parts:

- one explicit root file;
- the module tree built from it by `mod` declarations under all MOD-1 rules;
- its own dependency map, binding local names (`<dep>` in `use <dep>::...;`) to the root files of other crates.

Root filenames have no special meaning in `simc`.
Manifests, version selection, lockfiles, and default root filenames belong to the build tool (e.g., `smplx`).

Crate roles come from invocation:

- the compiled root is the **entry crate** by default, or a **library crate** under `--crate-type lib`;
- every dependency root is a **library crate**.

Each crate root has no parent.
`crate::` always refers to the crate's own root, `super::` cannot leave the crate, and private items are invisible
outside the crate.

Within one compilation, each canonical source file (including across symlinks and hard links) may belong to at most one
loaded crate.
Two roots may share a directory as long as their declared module files are disjoint.

#### Syntax and visibility

`use <dep>::<path>;` imports public items or modules from the dependency named `<dep>` in the current crate:

```rust
use math::add;
use math::ops::{sub, mul as times};
pub use math::ops;
```

A `use` path starting with `crate::`, `self::`, or `super::` stays inside the current crate.
Any other first segment names a dependency of the current crate, never a local module.
So a local `mod math;` and a dependency named `math` do not share a namespace.
`use math::add;` uses the dependency, while `use crate::math::add;` and `use self::math::add;` use the local module.

Dependency names are crate-wide, chosen independently by each importing crate, and not transitive.
Importing from `wallet` never exposes `wallet`'s own dependencies unless `wallet` re-exports them with `pub use`.

Only `pub` items reachable through `pub` modules cross crate boundaries.
As in MOD-1, a crate may `pub use` a `pub` item from a private module without exposing that private module.
Re-exports keep the identity of the original declaring crate and module. (`pub` keeps its MOD-1 meaning
here. [Issue #461](https://github.com/BlockstreamResearch/SimplicityHL/issues/461) may refine visibility later.)

Bare crate imports (`use math;`, `use math as m;`, `pub use math;`) remain parse errors for now.
A facade crate can still re-export submodules or group root items (`pub use math::ops;`,
`pub mod math { pub use math::{add, ops}; }`).

#### Compiler flags and crate graph

`--dep [FROM:]NAME=ROOT` tells the compiler that crate `FROM` can import crate `ROOT` under the name `NAME`.
Multiple `--dep` flags may be given in any order.

- `FROM` and `ROOT` are explicit root **file** paths, resolved relative to the working directory and canonicalized.
  Passing a directory, a dependency name, or a non-root submodule file is an error.
- Omitting `FROM:` attaches the dependency to the checked root crate.
- `NAME` must be a valid SimplicityHL identifier, not a keyword (`crate`, `self`, `super`, `use`, `mod`, `pub`, etc.)
  and not a lexer-special path prefix (`jet`, `witness`, `param`), with no `-`/`_` conversion.
- One canonical root file cannot map the same `NAME` twice.
  A duplicate `(FROM, NAME)` is an error even when `ROOT` matches.
- One crate may map two different names to the same `ROOT`. Both names refer to the same crate.
- Self-dependencies, dependency cycles, and edges targeting the entry crate in a binary build are errors.

Because each crate has its own dependency names, two libraries can both use `math` for different crates without
conflict:

```bash
simc main.simf \
  --dep wallet=libs/wallet/root.simf \
  --dep vault=libs/vault/root.simf \
  --dep libs/wallet/root.simf:math=libs/math_v1/root.simf \
  --dep libs/vault/root.simf:math=libs/math_v2/root.simf
```

`simc --crate-type lib ROOT` checks a library crate standalone under the library rules below.
It reports diagnostics and exit status without emitting a program or CMR, and rejects executable-only flags (`--args`,
`--wit`, `--debug`, `--abi`).

The Rust library API accepts the same crate graph and library check as the CLI.
Callers can provide source files from disk or from memory.
In-memory builds never fall back to reading disk.

#### Loading and checking

Registration, selection, and checking are three distinct steps:

1. Validate the graph.
   Check `--dep` syntax, dependency names, file existence (rejecting directories), known `FROM` roots,
   duplicates, cycles, and entry back-edges up front.
2. Select crates on mention (one rule for entry and libraries).
   Expand every declared `mod` of the checked root, then load a dependency iff a `use` or `pub use`
   anywhere in a loaded crate names it, repeating until closed.
   Check `simc` version directives on every loaded file.
   Unused valid `--dep` entries are not parsed and do not affect `CrateId`.
3. Check every loaded crate whole.
   Every loaded crate is parsed, name-resolved, and type-checked in full, matching Rust and MOD-1.
   Broken types, bad signatures, recursion, and unknown or disabled jets fail even in unused library functions.
   Target-specific library code (such as Elements-only `op_return` in `simplicityhl-std`) lives in its own
   crate root until `CFG-3`. Because unselected crates are not loaded, a program that does not `use` the Elements-only
   crate still compiles on Bitcoin and Core.

Flag order, `use` order, directory relocation, and how a crate names its dependencies do not affect acceptance or the
ordinary CMR.

#### Library restrictions

The following constructs are forbidden everywhere in library crates (both imported dependencies and `--crate-type lib`),
including in unused functions:

| Construct   | Reason                                                                                                      |
|-------------|-------------------------------------------------------------------------------------------------------------|
| `fn main`   | One compilation has one executable entry point.                                                             |
| `param::`   | Global parameter names stay owned by the entry crate (aligned with IR-1's whole-program parameter product). |
| `witness::` | Witnesses are restricted to entry `fn main`. Libraries must not hide global witness inputs.                 |
| `enum`      | Cross-crate enum identity waits for nominal typing (`TYPE-2`).                                              |

Libraries receive parameters as ordinary function arguments.

#### Crate identity (`CrateId`)

`CrateId` is a private, compiler-internal equality key computed bottom-up after loading.
Nothing resolves or discovers crates by `CrateId`, it never appears in argument or witness files, and its exact
encoding may change between compiler versions.

Two loaded crates have the same `CrateId` iff:

1. their module trees match after each `mod x;` is replaced by `mod x { ... }`, ignoring comments, whitespace/layout,
   and `simc` version directives while preserving source order; and
2. for every dependency name referenced by their `use` items, both crates map that name to the same `CrateId`.

Filesystem paths, root filenames, what other crates call this crate, and unused `--dep` entries are excluded.
Every loaded copy still has its layout and `simc` directives validated, and distinct physical files keep their own
source spans for deterministic diagnostics.

What this enables:

- Supplies the crate part of `TYPE-2` nominal keys `(CrateId, declaring module path, declared name)`.
- Deduplicates diamond dependencies even when imported under different names or from copied paths, without a registry.

Limitations and future changes:

- Identical-source merging.
  Two unrelated libraries with identical normalized source and dependencies compute the same `CrateId`
  and would unify under `TYPE-2` (for example, separate `seconds` and `millis` crates each defining `Time(u32)`).
- No upgrade compatibility (`MOD-3`).
  Any code edit, item reorder, or dependency bump changes `CrateId` and every crate above it.
  Cross-version compatibility belongs to `MOD-3` (with Canonical CMR, `IR-2`).
- Not for `TYPE-4` or compiled objects.
  `TYPE-4` value hashes need explicit user-chosen domain tags that survive upgrades.
  Compiled crates and wallet provenance belong to the object format (`IR-3`).

#### Flattening and CMR

MOD-1 flattening stays single-crate only, leaving `use <dep>::...;` in place.
MOD-2 does NOT add crate blocks or multi-crate flattening.
Multi-crate builds are reproduced by supplying the source graph (or compiled objects once the object format lands).

Moving a module into a dependency crate, relocating crate directories, or reordering `--dep` flags does not change the
ordinary CMR.
Debug output may still vary across copies or layouts.
Analysis traversal starts from the entry crate.

#### Diagnostics

Per `DIAG-1` (`doc/roadmap/DIAG.md`), MOD-2 errors use structured per-phase error enums with named fields and no
`String` errors in the public API.
Recovery continues where possible without cascading missing-member errors after a failed dependency load.

| Situation                                                     | Error                                                                             | Reported at                   |
|---------------------------------------------------------------|-----------------------------------------------------------------------------------|-------------------------------|
| Malformed `--dep`, directory `ROOT`/`FROM`, or invalid `NAME` | Driver dependency configuration error (naming offending flag/path)                | the flag                      |
| Unknown `FROM`, duplicate `(FROM, NAME)`, or entry back-edge  | Driver graph error (stating `FROM` must be a known root file)                     | the flag                      |
| Self-dependency or crate dependency cycle                     | Driver cycle error naming the chain of roots and dependency names                 | the flag                      |
| A source file declared by two different crates                | Driver shared-file error naming both roots (distinct from `MOD-1`)                | the `mod` declaration         |
| `use` starting with an unknown dependency name                | Unknown external crate ((_Stretch_) suggesting `crate::` / `self::` when helpful) | the `use`                     |
| Private item or module accessed across a crate boundary       | Visibility error naming the declaring crate/module                                | the `use`                     |
| `fn main`, `param::`, `witness::`, or `enum` in a library     | Library restriction error                                                         | the declaration or expression |

### Scope

In scope:
crate roots, per-crate MOD-1 trees and dependency mappings, `use <dep>::...;` and cross-crate `pub` / `pub use`,
`--dep [FROM:]NAME=ROOT` without a `-Z` gate, `--crate-type lib` and matching library API, unified load-on-mention and
whole-crate checking, library restrictions, private `CrateId` equivalence, and `DIAG-1`-compliant structured errors.

Out of scope:
bare crate imports (`use dep;`, `pub use dep;`), crate blocks and multi-crate flattening, manifests/lockfiles and
package discovery (`smplx`), library enums and nominal typing (`TYPE-2`), crate compatibility (`MOD-3`), compiled crates
and object provenance (`IR-3`), `pub(crate)`/`pub(super)` and visibility levels ([#461](https://github.com/BlockstreamResearch/SimplicityHL/issues/461)),
`cfg` flags (`CFG-3`), library parameter/witness syntax, glob imports, qualified paths in expressions.
