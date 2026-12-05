# monoid-scan

A scan over an abstract operation, as the algebraic example of the question whether a mathematical type, its executable representation and the target-language type can be kept apart. The mathematical statement is proven once for every lawful operation; the experiment then follows the operation and its law to two targets: a generic Rust API in which the law is part of the type-level interface, and WGSL, where each instance becomes its own concrete function. It tests the hypotheses H5 to H8 of `docs/type-realization-plan.md`, which were written before the experiment. The proofs use Lean core, evidentc, `experiments/block-scan` and `experiments/prefix-xor` only (no mathlib). That plan describes three more experiments for the other examples of the question; they are separate experiments and are not part of this one.

```rust
pub trait Monoid { type T: Copy; const IDENTITY: Self::T; fn op(a: Self::T, b: Self::T) -> Self::T; }
pub trait LawfulMonoid: Monoid + sealed::Sealed {}
pub fn scan_seq<M: Monoid>(s: M::T, xs: &[M::T]) -> (Vec<M::T>, M::T)
pub fn scan_blocked<M: LawfulMonoid>(s: M::T, xs: &[M::T], block: usize) -> (Vec<M::T>, M::T)
```

```wgsl
fn scan4_xor(s: u32, x0: u32, x1: u32, x2: u32, x3: u32) -> array<u32, 4>
fn scan4_wrapping_add(s: u32, x0: u32, x1: u32, x2: u32, x3: u32) -> array<u32, 4>
fn scan4_wrapping_sub(s: u32, x0: u32, x1: u32, x2: u32, x3: u32) -> array<u32, 4>
```

## Design

**The mathematical layer** (`MonoidScan.Scan`, which imports nothing). `scan op s xs` is the sequential scan: from the incoming state `s`, each element is combined into the state on the right, and the result is the state after each element and the outgoing state. `scanBlocked op e s bs` is the same computation on a list of blocks, arranged so that blocks do not wait for each other: the summary of a block is its fold from `e`; the incoming state of a block is the incoming state of the block before it combined with that block's summary; each block is scanned from its incoming state. The transformation from the first to the second is the law-dependent optimization.

**Instances** (`MonoidScan.Instances`). Lawful: xor on 32-bit words with 0, addition modulo 2^32 with 0, and the summary of a block of quoted text of `experiments/block-scan` (`BlockScan.combine` on `Bool` with `false`), through the instances of Lean core's `Std.Associative` and `Std.LawfulIdentity`. Not lawful, the controls: subtraction modulo 2^32 with 0, and binary32 addition on bit patterns (`Evidentc.Binary32.add`) with +0.

**The executable layer** (`MonoidScan.Kernel`). The IR of the evidentc library has two value types and no parameters, so an operation cannot be a parameter of a program. `scanProgram` is a Lean function from an `Instance` to a program: an `Instance` is an operation on 32-bit words, an IR expression for it, and the proof that the expression evaluates to the operation. Each application is an ordinary program, the scan of a block of four words. The control writes `a - b` with the IR's wrapping `sub` (until the IR had it, as `a + ~b + 1`). A `LawfulInstance` adds proofs of associativity and of the right identity. The law is a separate piece of evidence, not a field that every instance has.

**The targets.** The existing lowerings turn each program into one Rust function and one WGSL function. The generic Rust (`generic/monoid_generic.rs`) is written by hand: the Rust AST of the evidentc library has no generic parameters, traits or associated items, so generic text cannot be printed from it, and no lowering theorem is about it. It is compared with the Lean model on test vectors. Its law-aware part is generated: `lake exe generate lawful-impls` prints the implementations of `LawfulMonoid`, one for each element of `MonoidScan.lawfulInstances`, and `check.sh` builds the crate from the hand-written file followed by that output.

What each boundary does with the information:

| | Mathematical layer | Executable layer | Rust, generic (by hand) | Rust and WGSL, emitted |
| --- | --- | --- | --- | --- |
| Carrier | any type | `BitVec 32` | preserved as the associated type `T` | specialized: `u32` |
| Operation | a parameter | a parameter of the Lean function `scanProgram`; concrete in each program | preserved as the type parameter `M: Monoid` | specialized: one function for each instance |
| Identity | a parameter | a field of the instance; not in the program | preserved as the associated constant `IDENTITY` | erased: the caller passes it as the state word |
| Law | hypotheses of the theorem | proofs in `LawfulInstance` | checked by name only: the trait `LawfulMonoid`, implemented for the instances that have the proofs. rustc checks that the implementation exists, not the law | erased |
| Length | any list of blocks | fixed: four words | preserved (`&[T]`, and `[T; N]` with a const parameter) | fixed: four words |
| A function with an operation parameter | — | unavailable in the IR | available | unavailable in WGSL |

## Hypotheses

**H5: a law-dependent transformation is proven once for every lawful instance and fails on a non-lawful one. Supported.** `scanBlocked_eq_scan` is one theorem for every type and every operation, from two hypotheses: associativity and a right identity. It needs less than the monoid laws: the left identity is not used. It is instantiated for xor, for addition and for the summary of `experiments/block-scan`. Both controls of the plan have a counterexample decided by the kernel, with the values of both sides: subtraction (`sub32_seq`, `sub32_blocked`) and binary32 addition (`f32add_blocked_ne_seq`). The compiled Rust control returns the values of the subtraction theorems. The binary32 control is about the model only; no binary32 scan is compiled.

**H6: a Rust trait bound does not establish a law; a law-aware API needs a second mechanism. Supported, with limits.** rustc 1.97.1 accepts an implementation of `Monoid` whose operation is subtraction, inside and outside the crate of the trait, and a blocked scan bounded by `Monoid` alone then returns other states than the sequential scan (`controls/plain_bound.rs`). The second mechanism is a sealed trait: `LawfulMonoid` has a supertrait in a private module. A call of `scan_blocked` with the subtraction type is rejected (E0277), an implementation of `LawfulMonoid` from another crate is rejected (E0277), and so is an implementation of the sealed supertrait through its path (E0603). The generator prints implementations for `MonoidScan.lawfulInstances` only, whose type requires the two proofs, and refuses `wrapping_sub`; no `LawfulInstance` has the operation of subtraction (`sub_not_lawful`). The limits: that no safe code outside the crate can get around the seal is not proven (three attempts are rejected); the trait names a law that was proven for the Lean operation, and that the Rust `op` of the same name is that operation is tested, not proven; and the bound protects the function of the crate, not the algorithm, which anyone can write again with the plain bound.

**H7: polymorphism can be kept through the computational representation and resolved at lowering. Partly.** Supported: the schema `scanProgram` is written over the existing IR without changing it; `scanProgram_eval` is one theorem for every instance; the lowering theorems give one Rust and one WGSL function for each instance (`scanRust_eval`, `scanWgsl_eval`); naga validates the three WGSL functions and rejects a function with a type parameter and one with a parameter of a function type. Not supported as stated: the operation is a parameter of a Lean function that produces programs, not of the computational representation. Every IR program is concrete, so the parameter is resolved before lowering starts, not at lowering. That the emitted Rust function is the monomorphized generic function is tested (on the vectors, on pseudo-random blocks, and as equal opcode sequences in optimized LLVM IR; operands are not compared), not proven. Whether WESL can keep the operation open until link time is not evaluated: no WESL linker is run here.

**H8: generic Rust code has the same static operation count as the specialized code; no cost ordering is assumed beyond that. Partly.** The two counts that the plan compares are the static count of the emitted function (`cost.json`, `Evidentc.Cost`) and the operations of the monomorphized generic function (optimized LLVM IR, `count_ops.py`). They are equal for xor (4 xor), for addition (4 additions) and for subtraction (4 subtractions). Before the IR had a subtraction, the emitted source of the control had 8 additions and 4 xor in place of 4 subtractions; that difference came from the operations of the IR, not from genericity. Compiled by the same rustc at the same optimization level, the emitted function has 4 subtractions, and for each of the three instances the generic and the emitted function have the same opcodes in the same order. This is one compiler (rustc 1.97.1), one optimization level (3) and one target (x86_64 Linux). Times were measured once by hand (`measure.py`, `records/timing.json`: compilation of the generic and of the emitted Rust, and run time of 2^26 blocks through each, ten repetitions, with the least, median and greatest time). The record is an observation on a shared machine, not a tested claim; in it the ranges of the generic and of the emitted variant overlap for every instance, so it shows no ordering. `check.sh` has no time threshold.

## Theorems

| Theorem | Statement |
| --- | --- |
| `scanBlocked_eq_scan` (from `op_summary`, `op_foldl`, `scan_append`, `scan_snd`) | for every type, every associative `op` and every `e` with `op a e = a`, every incoming state and every list of blocks, of any lengths: the blocked form equals the sequential scan of the concatenated blocks |
| `scanBlocked_eq_scan_of_lawful` | the same for every instance of `Std.Associative` and `Std.LawfulIdentity` |
| `scan_snd`, `length_scan`, `scan_append` | the outgoing state is `List.foldl`; one state for each element; the scan of two lists in a row (no law needed) |
| `xor32_blocked`, `add32_blocked`, `combine_blocked` | the instances: xor, addition modulo 2^32, and `BlockScan.combine` |
| `blockScan_out` | the outgoing state of `BlockScan.scanBlocks` on a list of blocks is the outgoing state of `scan BlockScan.combine` over their summaries |
| `lawful_on_control` | on the state 100 and the blocks `[1, 2, 3, 4]`, `[5, 6, 7, 8]`, both forms return the same states for xor and for addition, with the values |
| `sub32_zero`, `sub32_not_assoc`, `sub32_no_associative` | subtraction has the right identity 0; `(1 - 1) - 1` is 2^32 - 1 and `1 - (1 - 1)` is 1; no instance of `Std.Associative` exists for it |
| `sub32_seq`, `sub32_blocked`, `sub32_blocked_ne_seq` | on the same input, the sequential scan of subtraction returns 99 97 94 90 85 79 72 64 and the outgoing state 64, the blocked form 99 97 94 90 105 99 92 84 and 136 |
| `f32add_not_assoc`, `f32add_blocked_ne_seq`, `f32add_zero_not_right_id` | binary32: `(2^24 + 1) + 1` is 2^24 and `2^24 + (1 + 1)` is 2^24 + 2; the blocked form of the block `[1, 1]` from 2^24 ends in 2^24 + 2, the sequential scan in 2^24; `-0 + +0` is `+0` |
| `scanProgram_eval`, `scanProgram_summary` | for every instance, the program returns the four states of `scan` on every five words, and its last word from `e` is the summary of the block |
| `xor_checked`, `add_checked`, `sub_checked` | the three programs pass `Evidentc.Ir.ArrayProgram.checked` |
| `program_blocked` | for every lawful instance: the program on a first block from `s`, on that block from `e` (last word `m`), and on a second block from `op s m`, returns the states of the sequential scan of the eight words |
| `lawfulInstances_names` | the names of the lawful instances are `xor` and `wrapping_add` |
| `sub_not_lawful`, `sub_program_control` | no lawful instance has the operation of subtraction; for its program on the control input, the second call from the combined state returns 105 99 92 84 where the chained call returns 85 79 72 64 |
| `scanRust_eval`, `scanWgsl_eval`, `scanProgram_toRust?`, `scanProgram_toWgsl?`, `scanWgsl_noConstArith` | for every instance whose program is checked, the checked lowerings succeed and the Rust and WGSL ASTs return the four states of `scan` (from `Evidentc.Ir.ArrayProgram.toRust_eval`, `toWgsl_eval`); no `+` of the WGSL function is a const-expression |

`Axioms.lean` lists 46 theorems: these, the four of `experiments/block-scan` that the instances rest on, and the lowering theorems of the evidentc library. Each depends on `propext`, `Classical.choice` and `Quot.sound` at most. The concrete statements are decided by the kernel (`decide`, and `decide +kernel` for binary32); none trusts `Lean.ofReduceBool`.

## Negative controls

- **The law in Lean.** `negative/SubLawful.lean` uses the law-dependent theorem for subtraction and must fail to elaborate with one error, a missing instance of `Std.Associative MonoidScan.sub32`; the same file with `xor32` must elaborate.
- **The plain bound.** `controls/plain_bound.rs` must compile without warnings and print the values of `sub32_seq`, `sub32_blocked` and `lawful_on_control`.
- **The restricted API.** The three files of `negative/*.rs` must each fail with exactly one error, of the code named above, at the line and column of the rejected item; the rejected call must compile with `WrappingAdd` in place of `WrappingSub` and return the states of the sequential scan.
- **The generator.** `generate lawful-impl wrapping_sub` must exit with 1 and print no implementation.
- **WGSL.** naga must reject `negative/generic_fn.wgsl` and `negative/fn_param.wgsl` with the parse errors and at the lines and columns recorded in `check.sh`.
- **The vectors.** Three added lines with one wrong value each must each fail `check_vectors.py` with exactly one mismatch at the added line: a wrong sequential state for xor, the sequential values in place of the blocked ones for subtraction (what the vector would be if the control inherited the law), and a wrong blocked outgoing state for addition.
- **Mutants.** Eight mutated copies must each make `vectors_cpu.rs` fail on the report lines of what was mutated and on no other: three of one emitted function each, and in the generic file the operation of `Xor`, of `WrappingAdd` and of `WrappingSub`, the constant `IDENTITY` of `Xor`, and the incoming state of a block in `scan_blocked`. A mutant that no test here detects: `scan_blocked` with the arguments of the operation exchanged where the incoming state and a summary are combined. Both lawful instances are commutative, so the tests cannot tell; `scanBlocked_eq_scan` covers operations that are not commutative, but it is about the model, not about the Rust function.
- **The instruction count.** The LLVM IR of the emitted functions without one xor instruction must be reported as different for `scan4_xor` only.
- **Tested claims.** The manifest with a wrong count of vectors must fail `tested-claims.py verify`.

## Claims

The claims, each with its status, evidence and scope, are in the manifest (`lake exe generate manifest`). In short:

- **Proven** (theorems above): the blocked form equals the sequential scan for every associative operation with a right identity; the instances; the two controls; the program of every instance; the law as separate evidence; the lowering of every checked instance to the Rust and WGSL ASTs.
- **Assumed:** that the semantics of the Rust and WGSL ASTs agree with rustc and with WGSL on the emitted subset, and that the printers print text that parses back to the same AST; that WGSL has no user-defined generic functions and no function values (from the grammar of the specification).
- **Tested** (by `check.sh`, with the tool versions and counts in the manifest): the emitted Rust compiles and the emitted WESL validates; the Lean vectors equal a Python implementation; the emitted and the generic Rust equal the vectors and each other; the mutants; the plain bound accepts a non-lawful implementation; the restricted API rejects three attempts; the generator marks only lawful instances; naga rejects two generic forms; the instruction counts.
- **Unknown:** that the generic Rust computes the model on every input; that the seal cannot be bypassed by safe code; whether WESL can keep the operation open until link time; the time measurements; the values on a GPU.

## Not proven

- **The generic Rust.** It is written by hand and compared with the model on finitely many inputs. Nothing proves that `scan_seq`, `scan_array` and `scan_blocked` compute the model, that the Rust operations are the Lean operations, or that monomorphization gives the emitted functions. The Rust AST of the evidentc library would need generic parameters, traits, and associated types and constants before any of this could be stated; that is a finding of the experiment, not something it changes.
- **The link from a law proof to a Rust type is a name.** The generator prints `impl LawfulMonoid` for the elements of `MonoidScan.lawfulInstances`, so every generated implementation comes from a pair of proofs, but it chooses the Rust type by the name of the instance alone (`lawfulInstances_names`: `xor` and `wrapping_add`, printed as `Xor` and `WrappingAdd`). The bodies of `op` and `IDENTITY` of those types are written by hand in `generic/monoid_generic.rs`. That they are the operation and the identity of the instance of that name is tested, by the vectors and by the mutants of the two operations and of one identity, not proven. A hand-written type named `Xor` with another operation would get the implementation.
- **The seal.** That rustc rejects every implementation of `LawfulMonoid` outside the crate is not proven; three attempts are tested. Code in the crate can add an implementation.
- **The home-made model.** `scan` and `scanBlocked` are defined here. `scan_snd` ties the outgoing state to `List.foldl` of Lean core; the states are not tied to an existing definition, because Lean core at this version has no `List.scanl`.
- **The blocked form is one arrangement.** The incoming state of a block is the left fold of the summaries before it, starting from the incoming state. Other arrangements (a balanced tree of summaries, as in `BlockScan.Tree.reduce_eq` for xor on `Bool`) are not treated for an abstract operation. No theorem says that associativity is necessary: the controls show two operations for which this arrangement fails, not that every non-associative operation fails.
- **Only a right identity is assumed**, and the theorem says nothing when `e` is not one. For binary32, `+0` is not a right identity on bit patterns (`f32add_zero_not_right_id`), so that control fails both hypotheses.
- **Binary32 is a control of the model only.** No floating-point scan is emitted, compiled or run; NaN, infinities and rounding in generated code are out of scope.
- **Fixed size.** The emitted functions scan four words. A program for a block of another length, a loop over blocks, and the pass that combines the summaries are not emitted; `program_blocked` states the law on two calls. `scan_blocked` of the generic Rust panics for a block size of 0, which its type does not exclude.
- **No parallel execution.** The blocked form is written so that blocks are independent; nothing here runs blocks in parallel, on threads or on a GPU. The emitted WGSL is validated by naga, not run.
- **WESL.** No WESL linker is run, so linking and conditional translation are not evaluated.
- **Cost.** The instruction counts are of one compiler, one optimization level and one target, for functions of four words called on their own. They say nothing about unoptimized builds, other call sites or other targets. The times are one run by hand.
- **Target semantics and printers**, as in every experiment that emits code: assumed, with the lists in `Evidentc/Target/Rust.lean` and `Evidentc/Target/Wgsl.lean`.

## Searched before writing

- **mathlib.** `Monoid` (with `mul_assoc`, `one_mul`, `mul_one`) is the structure the theorem is about. The package depends on Lean core only, as the experiments it builds on do, so the laws are taken as hypotheses and through Lean core's `Std.Associative` and `Std.LawfulIdentity`, which a `Monoid` provides.
- **Lean core.** The toolchain's `Init` and `Std` sources have no `List.scanl` at v4.19.0 (searched for `scanl`); `List.foldl` is used for the summary and for `scan_snd`. The instances of `Std.Associative` and `Std.LawfulIdentity` for `BitVec` xor and addition exist in `Init/Data/BitVec/Lemmas.lean` for the operator sections; the instances here restate them for the named functions `xor32` and `add32` with the same lemmas.
- **This repository.** `experiments/block-scan` has the monoid of block summaries (`combine`, with its instances), a sequential scan of blocks (`scanBlocks`) and its parallel form for that one monoid (`scanBlocks_eq`, `Tree.reduce_eq`). It is reused as an instance (`combine_blocked`) and connected to the abstract scan (`blockScan_out`); its tree form is not generalized here. `experiments/prefix-xor` and `experiments/block-scan` each define a function named `scan` for their own bit-level loops; these are different notions. `experiments/dimensioned-quantities` declares `Std.Associative` for its rational numbers, which have no program here. No other experiment and nothing in `Evidentc` or `std` defines a sealed trait or a generic Rust API (searched for `Sealed`, `scanl`, `Monoid` and `Associative`).

## Running

`bash experiments/monoid-scan/check.sh` runs every check above and fails on the first that does not hold. It needs Lean (`lean-toolchain`), rustc 1.97.1 and naga-cli 30.0.2 (`ci.json`); with another rustc the tested claims fail, because they name the version.

- `lake exe generate rust`, `wesl`: the emitted functions. `lake exe generate lawful-impls`: the generated implementations of `LawfulMonoid`. `lake exe generate vectors`: 28 fields per line, the instance, the state and eight words, then the sequential scan and the blocked form on two blocks of four. `lake exe generate manifest`, `cost`: the claims and the static cost.
- `python3 measure.py records/timing.json`, after `check.sh` (which leaves the generated files in `out/`) and by hand: the time measurements.

The result is registered for placement assessment as the unit `monoid-scan/package` in `governance/units.json`. Registration proposes nothing: no admission to a shared library is implied.
