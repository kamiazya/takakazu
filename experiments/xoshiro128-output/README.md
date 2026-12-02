# xoshiro128-output

Generate the output functions of the xoshiro128++ and xoshiro128** generators from a Lean model, as Rust and WESL functions:

```rust
pub fn xoshiro128pp_output(s0: u32, s3: u32) -> u32 // rotl(s0 + s3, 7) + s0
pub fn xoshiro128ss_output(s1: u32) -> u32          // rotl(s1 * 5, 7) * 9
```

xoshiro128++ and xoshiro128** (Blackman and Vigna, "Scrambled linear pseudorandom number generators", ACM Transactions on Mathematical Software 47(4), 2021) have a state of four `u32` words `s[0..3]` with the same linear update; each output is a function of the state before the update. `s0`, `s1` and `s3` are the words `s[0]`, `s[1]` and `s[3]`. The model is these two output functions, not the state update, which is the experiment `xoshiro128-state`. The `+` and `*` wrap (modulo `2^32`), and `rotl(x, k) = (x << k) | (x >> (32 - k))`.

## Straight-line IR

Both functions are straight-line programs of the IR of the shared evidentc library (`Evidentc.Ir`, in `Evidentc/Ir.lean`, with its lowerings in `Evidentc/Ir/`), and use its wrapping `+` and `*` and its rotation by a constant. The lowerings print them as follows (from `generate rust` and `generate wesl`):

```rust
pub fn xoshiro128pp_output(s0: u32, s3: u32) -> u32 {
    s0.wrapping_add(s3).rotate_left(7u32).wrapping_add(s0)
}
```

```wgsl
fn xoshiro128pp_output(s0: u32, s3: u32) -> u32 {
    return (((s0 + s3) << 7u) ^ ((s0 + s3) >> 25u)) + s0;
}
```

In Rust, `+` and `*` become `wrapping_add` and `wrapping_mul`, because plain `+` and `*` panic on overflow in a debug build, and the rotation becomes `rotate_left`. WGSL has no rotation operator, so the rotation by `k` becomes `(a << k) ^ (a >> (32 - k))`; `Evidentc.Ir.rotateLeft_eq_xor` proves that this equals the rotation for `k < 32`, once for every program. `u32` `+` and `*` in WGSL wrap (§ 8.8 Arithmetic Expressions and § 6.2.3 Integer Types of the WGSL specification, W3C Candidate Recommendation Draft, 28 November 2026). `Ir.Program.checked` requires the left operand of every `+`, `*`, shift and rotation to read a variable, so none of them is a WGSL const-expression (§ 8.1.1) or a Rust method call on an integer literal of unknown type. The lowering theorems hold for every checked program and every list of arguments (`Evidentc.Ir.Program.toRust_eval`, `Evidentc.Ir.Program.toWgsl_eval`), and `Evidentc.Ir.Program.toWgsl_noConstArith` proves that in the WGSL AST of every checked program each `+` and `*` has an operand that reads a variable, so no const-expression can overflow.

## Reference and equivalence

The reference (`Xoshiro128Output/Model.lean`) is the output line of the authors' C code, transcribed by hand: `plusPlus s0 s3 = rotl (s0 + s3) 7 + s0` and `starStar s1 = rotl (s1 * 5) 7 * 9`, with `rotl x k = (x <<< k) ||| (x >>> (32 - k))` on `BitVec 32`. `reference_vectors` checks four known values by evaluation in the kernel (`decide`): `0x281` and `0x2d00` on the state `{1, 2, 3, 4}`, and `0x5f3260c7` and `0xe032c2e3` on the words `0x9e3779b9` and `0x7f4a7c15`, where the sum and the product wrap.

`plusPlusProgram_eval` and `starStarProgram_eval` prove that the IR programs return the reference on every input, through `rotateLeft_eq_rotl` (from `BitVec.rotateLeft_def` of Lean core). `plusPlusRust_eval`, `plusPlusWgsl_eval`, `starStarRust_eval` and `starStarWgsl_eval` (`Xoshiro128Output/Kernel.lean`) compose them with the lowering theorems. No proof uses `bv_decide`, so none trusts the compiler through `Lean.ofReduceBool`.

Not proven: that the AST semantics agree with rustc and with WGSL implementations on this subset (taken from the Rust reference, the documentation of the `u32` methods of the Rust standard library, and the WGSL specification), that the printers print text that parses back to the same AST, and that the reference is the authors' generator (it is transcribed by hand; `check_vectors.py` checks it against a Python transcription of the same lines, which would share a misreading of them).

## Checks

`bash experiments/xoshiro128-output/check.sh` builds the proofs, prints their axioms (and fails if one uses `Lean.ofReduceBool`), generates `out/xoshiro128_output.rs`, `out/xoshiro128_output.wesl` and `out/vectors.txt` (8 known values and edge cases and 1000 xorshift32-spread pairs; a row `a b` gives `plusPlus a b` and `starStar a`), compiles the Rust with rustc and validates the WESL with naga through `scripts/check-generated.sh` (the WESL also with a shift by 32 that must be rejected; the Rust has no shift), checks the known values and the Lean reference vectors against the Python implementation in `check_vectors.py`, and runs the compiled Rust functions on the known values and the reference vectors. The WESL functions are validated, not run, here; the crate runs them on lavapipe (`experiments/gpu-conformance`). Finally it runs `generate-crate.sh out/crate`, compiles the resulting `src/lib.rs` with rustc and runs its unit test, and checks that `scripts/required-bump` refuses the output with exit code 2, because its manifest has no layer fingerprints.

## Crate

`bash experiments/xoshiro128-output/generate-crate.sh DIR` writes `src/lib.rs` (`generate rust`, then a unit test of the known values), `xoshiro128_output.wgsl` (`generate wesl`) and `manifest.json` (`generate manifest`, the claims) into `DIR`. `experiments/evident-kernels/generate-crate.sh` runs it and moves these files into `crates/evident-kernels/` (`random::xoshiro128_output`); `experiments/evident-kernels/check.sh` fails when the committed crate differs from that output.
