# chip-word

Generate the xorshift32 chip word and the state after 32 steps from a Lean model, as Rust and WESL functions:

```rust
pub fn xorshift32_chip_word(seed: u32) -> u32
pub fn xorshift32_state32(seed: u32) -> u32
```

From `seed`, the xorshift32 step (shifts 13, 17, 5) is applied 32 times. Bit `31 - k` of the chip word is the most significant bit of the `(k + 1)`-th state, for `k < 32`. `xorshift32_state32` returns the state after the 32 steps, the seed of the next chip word. For example, seed `0xd5976a94` gives the chip word `0x5b8ee2c9` and the state `0xb66351fb`, whose chip word is `0x41648457`.

## Reference

The reference (`ChipWord/Model.lean`) is defined from `IntegerPrng.step`, the xorshift32 step of the integer-prng experiment, which this experiment requires as a Lake package:

```
chips seed   = Σ_{k<32} msb(step^(k+1) seed) << (31 - k)
state32 seed = step^32 seed
```

`chips_vectors` checks the three values above by evaluation in the kernel (`decide`).

## Programs and equivalence

Both functions are programs in the IR of the evidentc library (`Evidentc.Ir`, see `Evidentc/Ir.lean`) with a loop of 32 iterations (`Ir.Stmt.loop`): its body is the three xorshift operations of `IntegerPrng.xorshift32` on a variable `x`, and, for the chip word, `w = (w << 1) ^ (x >> 31)` after them. The body does not read the loop's counter, which is named `_k` so that rustc does not warn about an unused variable. The programs are lowered to the Rust and WGSL ASTs by the checked lowerings of the library, which are proven for every checked program, loops included (`Evidentc.Ir.Program.toRust_eval`, `Evidentc.Ir.Program.toWgsl_eval`). From `generate rust` (doc comments left out):

```rust
pub fn xorshift32_state32(seed: u32) -> u32 {
    let mut x = seed;
    for _k in 0..32u32 {
        x = x ^ (x << 13u32);
        x = x ^ (x >> 17u32);
        x = x ^ (x << 5u32);
    }
    x
}
```

and from `generate wesl`:

```wgsl
fn xorshift32_state32(seed: u32) -> u32 {
    var x = seed;
    for (var _k = 0u; _k < 32u; _k++) {
        x = x ^ (x << 13u);
        x = x ^ (x >> 17u);
        x = x ^ (x << 5u);
    }
    return x;
}
```

The loop has a literal count and no `break`, so in WGSL it keeps control flow uniform (§ 15.2 Uniformity of the WGSL specification; the argument is in `Evidentc/Target/Wgsl.lean`, and is not checked by a tool: the claim `wgsl_uniform_control_flow` is assumed).

```lean
theorem chipWordRust_eval (seed : BitVec 32) : chipWordRust.eval [seed] = some (chips seed)
theorem state32Rust_eval (seed : BitVec 32) : state32Rust.eval [seed] = some (state32 seed)
```

and the same for WGSL (`ChipWord/Kernel.lean`). Each loop is first replaced by its body written out 32 times (`chipWordProgram_unrolled`, `state32Program_unrolled`, from `Evidentc.Ir.execStmts_loop_unroll` and `Evidentc.Ir.unroll_of_not_reads`: a loop of assignments that does not read its counter runs as its body repeated), and the repeated body is proven by induction (`stepLoop`, `chipLoop`), as when the body was repeated by hand in the program. The last step of the chip word, that the shift-and-xor accumulation equals the sum above (`wAcc_eq_chips`), uses `bv_decide` with the 32 states as atoms, so `chipWordProgram_eval`, `chipWordRust_eval` and `chipWordWgsl_eval` trust the Lean compiler through `Lean.ofReduceBool`. The state theorems and the lowering theorems do not.

Not proven: that the AST semantics agree with rustc and with WGSL implementations on this subset (taken from the Rust reference and the WGSL specification), and that the printers print text that parses back to the same AST.

## Checks

`bash experiments/chip-word/check.sh` builds the proofs, prints their axioms (and fails if a theorem other than the chip-word equivalence uses `Lean.ofReduceBool`), generates `out/chip_word.rs`, `out/chip_word.wesl` and `out/vectors.txt`, compiles the Rust with rustc and validates the WESL with naga through `scripts/check-generated.sh` (with a shift by 32 that must be rejected), checks the known vectors and the Lean reference vectors against a direct Python implementation (`check_vectors.py`), and runs the compiled Rust functions on the known vectors and on the reference vectors. The WESL functions are validated, not run. Finally it runs `generate-crate.sh out/crate`, compiles the resulting `src/lib.rs` with rustc and runs its unit test, and checks that `scripts/required-bump` refuses the output with exit code 2, because its manifest has no layer fingerprints.

## Crate

`bash experiments/chip-word/generate-crate.sh DIR` writes `src/lib.rs` (`generate rust`, then a unit test of the known vectors), `xorshift32_chip_word.wgsl` (`generate wesl`) and `manifest.json` (`generate manifest`, the claims) into `DIR`. `experiments/evident-kernels/generate-crate.sh` runs it and moves these files into `crates/evident-kernels/` (`random::chip_word`); `experiments/evident-kernels/check.sh` fails when the committed crate differs from that output.
