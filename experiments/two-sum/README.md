# two-sum

Error-free transformations of binary32 arithmetic: for a sum `s = fl(a + b)` or a product `p = fl(a · b)`, a few more floating point operations recover the rounding error `e`, so that `a + b = s + e` or `a · b = p + e` holds exactly, as rationals. They are the building blocks of compensated summation and of floating point expansions. This experiment proves them on the bit-level binary32 model of the shared library (`Evidentc.Binary32`, round-to-nearest-even with gradual underflow), shows on concrete pairs that each hypothesis is needed, generates Rust and WESL for the transformations that the shared IR can express, and tests the generated code on the CPU and on a CPU Vulkan driver.

| Transformation | Operations | Hypotheses (besides finite `a`, `b`) | Status on the model | Code |
|---|---|---|---|---|
| FastTwoSum (Dekker 1971): `s = a + b`, `z = s − a`, `e = b − z` | 3 (1 `+`, 2 `−`) | `s` finite, `\|b\| ≤ \|a\|` | proven, `TwoSum.fastTwoSum_exact` | `fast_two_sum_err` |
| TwoSum (Møller 1965, Knuth): `a' = s − b`, `b' = s − a'`, `e = (a − a') + (b − b')` | 6 (2 `+`, 4 `−`) | `s` and `a'` finite | proven, `TwoSum.twoSum_exact` | `two_sum_err` |
| TwoProd with a fused multiply-add: `p = a · b`, `e = fma(a, b, −p)` | 2 (1 `*`, 1 fma) | `p` finite, `ulpExp\|a\| + ulpExp\|b\| ≥ 149` | proven, `TwoSum.twoProd_exact` | none: the IR has no fma |
| TwoProd without fma (Dekker 1971, Veltkamp's splitting with `4097 = 2^12 + 1`) | 17 (7 `*`, 3 `+`, 7 `−`) | none proven | tested on a domain | `dekker_two_prod_err` |

No transformation is exact unconditionally. Each emitted function returns `e` only; the rounded result is the caller's `a + b` or `a * b`.

## The model and the grid

Every finite binary32 value is an integer number of units of `2^-149` (`Binary32.units`, with a sign in `Binary32.signedUnits`), so an exact sum is an integer and `Binary32.add` rounds an integer. `TwoSum/Round.lean` states that rounding on integers with an unbounded exponent: the spacing at `n` units is `2^ulpExp n`, with `ulpExp n = log₂ n − 23`, at least `0` (the subnormals and the smallest binade share the spacing `1`, which is gradual underflow); `Rep n` says that `n` is a multiple of its spacing (the binary32 grid without its upper end); `rn` rounds to nearest, ties to even. The lemmas that the transformations need are about this grid:

- `rn_near`: no grid value is closer to `z` than `rn z`; `two_mul_err`: the error is at most half a spacing.
- `err_rep`: the error `A + B − rn(A + B)` of a rounded sum of grid values is a grid value, no larger than either operand.
- `fast_rep`: for grid values with `|B| ≤ |A|`, `rn(A + B) − A` is a grid value no larger than `A` (FastTwoSum's middle step is exact).
- `small_rep`: a sum no larger than either operand is a grid value (Sterbenz's lemma in the form used here).
- `prod_err_rep`: the error of a rounded product `A · B / 2^149` is a grid value when `E A + E B ≥ 149`.

`TwoSum/Bridge.lean` connects the grid to the bits: a finite result of `Binary32.add` or `Binary32.sub` is `rn` of the exact sum (`add_rn`, `sub_rn`), an exact sum on the grid and below the largest finite value gives a finite result equal to it (`add_exact`, `sub_exact`), and every finite value is on the grid (`finite_rep`). The upper end of the range enters only there: a result is finite or it is not, and the theorems take the finiteness of the rounded operations as hypotheses.

`TwoSum.twoSum_exact` covers both orders of the operands: when `|a| < |b|`, `a' = s − b` is exact by `fast_rep`, so `b' = b` and `δa` is the error; when `|b| ≤ |a|` and the sum is no larger than `b`, the sum is exact (`small_rep`) and `e = 0`; otherwise `|b| ≤ |s|`, `b' = s − a'` is exact by `fast_rep` on `s + (−b)`, `δb` is the error of `s − b` (`err_rep`), and `δa = a − a'` is exact by `fast_rep` on `a + (−err)`. The sum `δa + δb` is then the error of `a + b`, a grid value, so the last addition is exact.

TwoProd with a fused multiply-add needs a fused multiply-add on the model, which the shared library does not have: `TwoSum.fma` is IEEE 754 fusedMultiplyAdd with round-to-nearest-even on bit patterns (special values of § 7.2, zero signs of § 6.3), defined in this experiment only. For normal operands with unbiased exponents `ea`, `eb`, the hypothesis `ulpExp|a| + ulpExp|b| ≥ 149` is `ea + eb ≥ −103 = emin + p − 1`: the exact product is then a multiple of the spacing of its own error, and the error is not below the smallest subnormal.

## What breaks the relation

Each hypothesis, and each property of the arithmetic that the proofs rest on, is dropped on one concrete pair, and the kernel decides (`decide +kernel`) that the relation then fails while the remaining hypotheses hold (`TwoSum/Controls.lean`, and the last three in `TwoSum/TwoProd.lean`):

| Theorem | Dropped | Pair | Effect |
|---|---|---|---|
| `overflow_breaks` | finite `s` | `MAX + MAX` | `s = ∞`, `e` not finite |
| `spurious_overflow` | finite `a'` | `a = MAX`, `b = −3·2^103` | `s = MAX − 2^104` is finite, `a' = s − b` is the tie `(2^24 − 1/2)·2^104`, which rounds to the even `2^128`; TwoSum's `e` is a NaN, FastTwoSum's is exact |
| `fast_needs_order` | `\|b\| ≤ \|a\|` | `(2^-25, 1)` | FastTwoSum gives `e = 0`, the error is `2^-25`; TwoSum is exact |
| `rtz_breaks` | round to nearest | `(1, −2^-60)` toward zero | the error `2^-24 − 2^-60` needs 37 bits; both fail |
| `ftz_breaks` | gradual underflow | `(2^-126, −(2^-126 − 2^-149))` with subnormal results flushed | the sum `2^-149` is flushed to `0`; both fail |
| `reassoc_fast_breaks`, `reassoc_two_breaks` | no reassociation | `(1, 2^-25)`, `(2^-25, 1)` | after `(a + b) − a ↦ b`, `e = 0`; TwoSum with `(a + b) − b ↦ a` is FastTwoSum without its precondition |
| `needs_exponent` | the exponent condition | `a = b = (1 + 2^-23)·2^-70` | the product error is below `2^-149`; fma returns `0` |
| `unfused_breaks` | a fused multiply-add | `a = b = 1 + 2^-23` | `a * b − p` computed with two roundings is `0`; the error is `2^-46` |
| `prod_overflow_breaks` | finite `p` | `2^64 · 2^64` | `e` not finite |

The finiteness of `a'` is a hypothesis of `twoSum_exact` because it does not follow from that of `s`; FastTwoSum has no such intermediate. Dekker's TwoProd fails near the top of the range: for `a = 0x5F7FF843`, `b = 0xDF7FFB5C`, `p` is finite and `ah · bh` overflows (`TwoSum.dekker_examples`).

## Three kinds of evidence

- **Model proofs** (Lean, no `Lean.ofReduceBool`): the theorems above, about `Evidentc.Binary32.rne` and `TwoSum.fma`. `fastProgram_exact` and `twoProgram_exact` apply them to the IR programs' values.
- **Lowering proofs**: `fastRust_evalF32`, `twoRust_evalF32`, `dekkerRust_evalF32` and their WGSL counterparts prove that the Rust and WGSL ASTs that the checked lowerings of the evidentc library produce return the IR program's value over every binary32 interface, each `+`, `−`, `*` one operation in the order written. That Rust's `f32` operations are those of `Binary32.rne` (IEEE 754 binary32, round-to-nearest-even, no reassociation or contraction by the compiler) is assumed (`rust_f32_is_ieee_binary32`); for WGSL it is not assumed (`wgsl_f32_is_ieee_binary32`, unknown): WGSL lets each operation round up or down, lets subnormals be flushed, and allows reassociation and fusion (§ 15.7.2, § 15.7.4, § 15.7.5), each of which breaks the relation on a known pair.
- **Device tests**: on the CPU (`vectors_cpu.rs`, x86_64 Linux), the compiled functions and Rust's `a + b`, `a * b` and `f32::mul_add` have the model's bits on every pair of `generate vectors`, and on 2^24 pseudo-random pairs they meet the exact relations, checked in 640-bit integer arithmetic, on every pair with the theorems' hypotheses; the controls `fast_two_sum_err` with `|a| < |b|` and the unfused `a * b − p` fail on most pairs, so the check can fail, and the second shows that rustc did not contract `a * b − p`. Dekker's TwoProd is tested there on a domain (finite `a`, `b`, `p`, the exponent condition, `|a|, |b| < 2^115`, `|p| < 2^126`), not proven. On Mesa lavapipe (`experiments/gpu-conformance/run-two-sum.sh`, run by hand) the WGSL sum error terms do not meet the relation: on most pairs with the hypotheses they return `0` where the CPU returns a nonzero rounding error (every failing pair is one of these), which is what the rewrite `(a + b) − a ↦ b` gives, while `a + b` itself has the CPU's bits; Dekker's error term has the CPU's bits on every pair. The claim `gpu_sum_relation_lavapipe` is therefore refuted, with the record of the run. Where the rewrite happens is not confirmed: a likely cause is the inexact algebraic rule `(('~fadd', ('fneg', a), ('fadd', a, b)), b)` of Mesa's NIR optimizer (`src/compiler/nir/nir_opt_algebraic.py` in Mesa 25.2.8), which may apply because naga 30.0.2 writes the SPIR-V additions and subtractions in order without the `NoContraction` decoration. WGSL allows the rewrite (§ 15.7.5), so the result is a property of this driver, not a defect of it.

The manifest (`lake exe generate manifest`) lists these claims with their status; `scripts/tested-claims.py` checks that the tested ones state what the checks observed.

## Operation counts

`cost.json` is the static count of the emitted functions (`Evidentc.Cost`), checked against the generator by `check.sh`: `fast_two_sum_err` 1 `f32.add` and 2 `f32.sub`; `two_sum_err` 2 and 4; `dekker_two_prod_err` 3 `f32.add`, 7 `f32.sub` and 7 `f32.mul`, in Rust and in WGSL. Each count includes the sum or product that the caller also computes. It says nothing about what a compiler or driver makes of the code.

## The functions

From `generate rust`:

```rust
pub fn fast_two_sum_err(a: f32, b: f32) -> f32 {
    let s: f32 = (a) + (b);
    let z: f32 = (s) - (a);
    (b) - (z)
}
pub fn two_sum_err(a: f32, b: f32) -> f32 {
    let s: f32 = (a) + (b);
    let ap: f32 = (s) - (b);
    let bp: f32 = (s) - (ap);
    let da: f32 = (a) - (ap);
    let db: f32 = (b) - (bp);
    (da) + (db)
}
```

## Searched before writing

As AGENTS.md asks, Lean core v4.19.0, Batteries and mathlib v4.19.0 were searched for a floating point grid, rounding error lemmas, Sterbenz's lemma, error-free transformations and a fused multiply-add model: there are none (mathlib's `Mathlib/Data/FP/Basic.lean` has unsafe operations only). `experiments/binary32-real` proves the decoding of rounded bits and the effect of negation over mathlib (`Binary32Real.signed_spec`, `Binary32Real.neg_toNat`); this experiment depends on Lean core and evidentc only, so `TwoSum/Bridge.lean` restates them in Lean core. Flocq (Coq) proves these results for generic formats (the error of a sum, Sterbenz's lemma, the error of a product with the same exponent condition); the names here follow its terms where they fit.

## Reproduce

Requires Lean 4.19.0 (no mathlib), rustc 1.97.1 and naga-cli 30.0.2. `bash check.sh` runs these steps and exits nonzero, naming the failed step, on the first failure. CI runs it on every pull request (the `check (two-sum)` job of `.github/workflows/experiments.yml`).

```sh
lake build                    # the proofs and the negative controls
lake env lean Axioms.lean     # only propext, Classical.choice and Quot.sound
lake exe generate rust > out/two_sum.rs
lake exe generate wesl > out/two_sum.wesl
lake exe generate vectors > out/vectors.txt
lake exe generate manifest > out/manifest.json
python3 check_vectors.py out/vectors.txt
```

The GPU run: `bash ../gpu-conformance/run-two-sum.sh` after `check.sh` (Mesa lavapipe; see `experiments/gpu-conformance/README.md`).
