# adaptive-predicates

Sign predicates on `f32` inputs whose answers are proven: a fast stage in ordinary binary32 arithmetic with a proven error bound decides the sign when the computed value is farther from zero than the bound, and an exact stage runs only when it is not. The outcome distinguishes a positive, negative or zero sign, an input with no real value (`undecided`) and a budget that ran out (`exhausted`).

A geometric or threshold decision often matters more than an accurate value: an orientation test that returns the wrong sign makes a convex hull or a triangulation inconsistent, however small the error was. Evaluating every test exactly is correct but slow; evaluating it in floating point is fast but wrong near degenerate inputs. The adaptive scheme of Shewchuk (1997) pays for precision only where the sign needs it. This experiment proves the soundness of such a scheme for the 2D orientation predicate on the bit-level binary32 model of the shared library, and tests a hand-written Rust prototype against it.

The Lean package `AdaptivePredicates` has its definitions in `AdaptivePredicates/Defs.lean` (Lean core and the shared evidentc library only, so the vector generator compiles without mathlib) and its proofs in `AdaptivePredicates/Proof/` (mathlib and `experiments/binary32-real`, which reads bit patterns as real numbers).

## Design

### Orientation

`orient2d budget a b c` is the sign of the exact real number

```
D = (b.x - a.x) · (c.y - a.y) - (b.y - a.y) · (c.x - a.x)
```

for three points with binary32 coordinates: positive when `a`, `b`, `c` turn counterclockwise, negative when clockwise, zero when they are collinear. It runs at most `budget` stages:

1. **Filter.** `p = (b.x ⊖ a.x) ⊗ (c.y ⊖ a.y)`, `q = (b.y ⊖ a.y) ⊗ (c.x ⊖ a.x)`, `det = p ⊖ q` and the bound `e = (C ⊗ (|p| ⊕ |q|)) ⊕ A`, every operation in binary32 rounded to nearest, ties to even, with `C = 2^-22 + 2^-40` and `A = 2^-147`. If every coordinate has magnitude at most `2^60` and `e < |det|` (an exact comparison), the answer is the sign of `det`. Otherwise the filter is undecided.
2. **Exact.** Every finite binary32 value is an integer number of units of `2^-149` (`Evidentc.Binary32.signedUnits`), so the expression evaluated on those integers is `D · 2^298` exactly. Its sign is the answer, zero included.

| Outcome | When |
|---|---|
| `pos`, `neg` | the filter decided, or the exact stage found a nonzero value |
| `zero` | the exact stage found `D = 0`; the filter never reports zero |
| `undecided` | a coordinate is a NaN or an infinity: `D` has no real value, and no stage runs |
| `exhausted` | the inputs are finite, and the budget is `0`, or `1` with the filter undecided |

`alwaysExact` is the fixed-precision baseline: the exact stage on every finite input.

### The error bound

With every coordinate at most `2^60` in magnitude, no operation of the filter overflows, and

```
|det - D| ≤ (4u + 2^-44) · (|p| + |q|) + 3 · 2^-150,   u = 2^-24.
```

The proof writes each operation in the standard model with underflow (`Binary32Real.Rounded`: `t(1 + δ) + η`, `|δ| ≤ u`, `|η| ≤ 2^-150`). A sum or difference of binary32 values and its rounded result are both integer numbers of units of `2^-149`, so a result below `2^-126` is exact (Hauser 1996), and differences have the purely relative form `t(1 + δ)` (`rel_of_grid`, `sub_grid`). The three relative errors of each product combine to at most `γ = 3u + 3u² + u³` (`three_factor`), and the exact products are bounded by the computed ones (`|P|(1 - γ) ≤ |p| + 2^-150`, `prod_shape`); the remaining terms are linear (`orient_err_real`). The products keep their absolute error `η`, which is where `A` comes from: subnormal products are covered.

The bound itself is computed in binary32 rounded to nearest. Its three roundings lose at most a factor `(1 - u)^3` and `2^-150`, which `C > 4u + 2^-44` and `A = 8 · 2^-150` cover, so the computed `e` is at least the enclosure (`errBound_ge`).

The constant `4u + 2^-44` is this proof's. It is larger than the `(3 + 16ε)ε` that Shewchuk derives for the same expression with a sharper analysis; that constant is not claimed here.

### Threshold

`threshold x t` is the sign of `x - t`. For finite `x`, `t` of magnitude at most `2^60`, one binary32 subtraction decides: its result is `(x - t)(1 + δ)` with `|δ| ≤ u`, so it has the sign of the exact difference and is zero exactly when `x = t`. Otherwise the exact difference of the units decides. A NaN or an infinity gives `undecided`.

### The Rust prototype

`prototype/adaptive_predicates.rs` is written by hand and tested, not generated. The filter is plain `f32` code (Rust does not contract `a * b + c` into a fused multiply-add). The exact stage holds each coordinate in units of `2^-149` as a 576-bit two's complement integer (nine 64-bit limbs; a coordinate is below `2^277` units, a product of two differences below `2^556`), like the ten-word accumulator of `experiments/exact-sum`, and computes the expression with fixed-width subtraction and truncated multiplication. It counts its limb operations, so that the cost of the stages can be measured.

## Theorems

| Theorem | Statement |
|---|---|
| `AdaptivePredicates.exactDet_eq`, `signOf_exactDet` | the exact stage computes `D · 2^298`, and its sign is `pos`, `neg`, `zero` exactly when `D > 0`, `D < 0`, `D = 0` |
| `AdaptivePredicates.rel_of_grid`, `sub_grid`, `add_grid` | a rounded sum or difference of finite values below the overflow threshold is `t(1 + δ)` with `\|δ\| ≤ u`, subnormal results included |
| `AdaptivePredicates.three_factor`, `prod_shape`, `orient_err_real` | the error enclosure over ℝ from the per-operation errors |
| `AdaptivePredicates.fast_facts` | with every coordinate at most `2^60`: `det`, `p`, `q` finite, `\|p\|, \|q\| ≤ 2^125`, and `\|det - D\| ≤ (4u + 2^-44)(\|p\| + \|q\|) + 3 · 2^-150` |
| `AdaptivePredicates.errBound_ge`, `toReal_coefC`, `toReal_absA` | the computed bound `e` is finite and at least that enclosure |
| `AdaptivePredicates.filter_sound`, `filterWith_cases` | the filter alone never returns a wrong sign, and returns only `pos`, `neg` or `undecided` |
| `AdaptivePredicates.orient2d_sound` | for every budget and input, a `pos`, `neg` or `zero` outcome has finite inputs and is the sign of `D` |
| `AdaptivePredicates.orient2d_eq_alwaysExact`, `alwaysExact_decided` | with a budget of at least 2, the outcome is the exact stage's on every input, which decides every finite input |
| `AdaptivePredicates.orient2d_undecided_iff`, `orient2d_exhausted_iff` | when each of `undecided` and `exhausted` is returned (the table above) |
| `AdaptivePredicates.orient2d_escalates_iff`, `orient2d_stages_le` | the exact stage runs exactly when the inputs are finite, the budget is at least 2 and the filter is undecided; at most `budget` stages run |
| `AdaptivePredicates.threshold_sound`, `threshold_decided` | a decided threshold outcome is the sign of `x - t`; `undecided` exactly for a non-finite input; never `exhausted` |
| `AdaptivePredicates.naive_not_sound`, `ctl_bits`, `ctl_exact_pos` | negative control: on the points `(0x3F1A73A8, 0x3F47E78E)`, `(0x41463D5B, 0x404212A1)`, `(0x41701146, 0x4062086C)`, whose `D` is positive, the rounded expression is `-2^-17`, so its sign alone is wrong |
| `AdaptivePredicates.smallBound_not_sound` | negative control: the filter with the coefficient `2^-24` (a quarter of `C`) accepts the wrong sign there |
| `AdaptivePredicates.undecidedAsZero_not_sound` | negative control: reporting `zero` for an undecided filter, instead of running the exact stage, reports equality there |
| `AdaptivePredicates.ctl_model_bits`, `collinear_bits` | the model on the same input: the filter is undecided, two stages give `pos`, one or none `exhausted`; `(1, 1)`, `(2, 2)`, `(3, 3)` give `zero` from the exact stage |

`check.sh` prints the axioms of these theorems: `propext`, `Classical.choice` and `Quot.sound` only. The concrete statements are decided by the kernel (`decide +kernel`), not by `native_decide`.

## Claims

The manifest (`lake exe generate manifest`) lists the claims with their status:

| Claim | Status | Evidence |
|---|---|---|
| `exact_stage` | proven | `exactDet_eq`, `signOf_exactDet`, `alwaysExact_decided` |
| `error_enclosure` | proven | `fast_facts` and the lemmas it uses |
| `computed_bound` | proven | `errBound_ge` |
| `filter_sound` | proven | `filter_sound`, `filterWith_cases` |
| `accepted_decisions_sound` | proven | `orient2d_sound` |
| `complete_with_budget` | proven | `orient2d_eq_alwaysExact`, `alwaysExact_decided` |
| `outcomes_distinguished` | proven | `orient2d_undecided_iff`, `orient2d_exhausted_iff`, `orient2d_escalates_iff`, `orient2d_stages_le` |
| `threshold` | proven | `threshold_sound`, `threshold_decided` |
| `negative_controls` | proven | the controls above |
| `reference_vectors` | tested | the compiled Lean model on inputs on the edges, uniform, nearly collinear, collinear and of any exponent, and on threshold pairs |
| `prototype_matches_reference` | tested | the Rust prototype gives the bits of `det` and `e` and every outcome and number of stages of the vectors |
| `prototype_filter_random` | tested | on pseudo-random nearly collinear inputs generated in Rust, every sign the prototype's filter decided equals its exact stage's |
| `prototype_mutants` | tested | six mutated prototypes each fail the vectors |
| `cost_comparison` | tested | the stages run per family of inputs, and the operations per stage (`cost.json`) |
| `host_arithmetic` | assumed | the host's `f32` arithmetic rounds to nearest without flushing subnormals, and is not contracted to fused multiply-add |
| `prototype_proven` | unknown | no theorem is about the Rust code |
| `not_covered` | unknown | see below |

Each tested claim states its counts, and `check.sh` verifies them against what it observed (`tested-claims.txt`).

## Cost compared with fixed precision

Measured, not proven: `cost.json` is written by `vectors_cpu.rs` from the prototype and compared with the committed copy by `check.sh` (the table below copies its counts by hand and is not itself checked); the counts of stages are also computed by the Lean model and stated in the manifest. With the budget 2:

| Inputs | Count | Filter decided | Escalated to exact | Undecided |
|---|---|---|---|---|
| uniform in `[-1, 1)²` | 3000 | 3000 | 0 | 0 |
| nearly collinear (`c = a + t(b - a)` in `f32`) | 3000 | 330 | 2670 | 0 |
| collinear, integer coordinates | 500 | 0 | 500 | 0 |
| any exponent, and specials | 1000 | 113 | 771 | 116 |
| on the edges | 16 | 2 | 11 | 3 |
| nearly collinear, scaled by `2^k`, generated in Rust | 1048576 | 82927 | 965649 | 0 |

A filter evaluation is 10 `f32` operations (5 subtractions, 3 multiplications, 2 additions) and 2 absolute values. An exact call in the prototype is 45 limb subtractions and 90 limb products on 576-bit integers, whatever the input. The fixed-precision baseline makes one exact call per finite input; the adaptive predicate makes one filter evaluation per input in range and an exact call only for the escalated ones. On uniform inputs it makes no exact call; on collinear inputs every input pays for both stages; inputs out of the filter's range (above `2^60`) go to the exact stage directly.

In the last row the scale `2^k` is drawn from `[-100, 50]` (see the manifest). Because `c` is rounded to `f32`, the exact determinant is usually tiny but not zero, so it often falls below the bound; and for scales far below `2^-60` the products underflow, the absolute term `A` dominates the bound and the filter almost never decides. The row measures these hard inputs, not typical ones.

These are counts of operations on these inputs, not times. They depend on the input distribution (the nearly collinear families are built to be hard for the filter), and say nothing about the speed of the prototype's integer code, of other implementations or of other hardware.

## Not proven

- **Shewchuk's constants and intermediate stages.** His filter bound for this expression is smaller, and his predicate has stages between the filter and the exact result (B and C: the differences and products expanded exactly with error-free transformations, then a corrected estimate with its own bound). They are not modelled or proven here. The exact stage here is integer arithmetic on the units, as in `experiments/exact-sum`; the error-free transformations of `experiments/two-sum` would be the building blocks of such intermediate stages.
- **Tightness.** The bound is sufficient, not tight, and how often the filter decides is measured on the inputs above only.
- **The Rust code.** It is tested against the model, not proven; the `f32` arithmetic of the host is assumed.
- **Other predicates, formats and targets.** Incircle and 3D orientation, other formats, and GPUs: WGSL may flush subnormals to zero (WGSL § 15.7.2), which the proof of the filter does not allow, so a GPU filter would need a different bound. No WGSL prototype is attempted.
- **Running time.** No benchmark is made.

## Related work

- J. R. Shewchuk, "Adaptive Precision Floating-Point Arithmetic and Fast Robust Geometric Predicates", *Discrete & Computational Geometry* 18(3), 1997: floating point expansions, the adaptive orientation and incircle predicates with error bounds per stage. The scheme here follows its first and last stages; its bounds are not reused.
- S. Fortune and C. J. Van Wyk, "Efficient exact arithmetic for computational geometry", SoCG 1993: floating point filters in front of exact integer arithmetic.
- J. R. Hauser, "Handling floating-point exceptions in numeric programs", *ACM TOPLAS* 18(2), 1996: sums and differences in gradual underflow are exact when the result is subnormal.
- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002, § 2.1–2.2 and § 3.1: the standard model with underflow and the accumulation of relative errors (`γ_n`).
- In this repository: `experiments/binary32-real` (the standard model on the bit-level binary32 model), `experiments/exact-sum` (exact accumulation of binary32 values in units of `2^-149`), `experiments/two-sum` (error-free transformations), and `experiments/runtime-interval` (outward-rounded enclosures computed at run time, with a budget that can run out).

## Running

```
bash experiments/adaptive-predicates/check.sh
```

`check.sh` fetches the mathlib build cache, builds the definitions and the generator under a bound of 3 GiB of resident memory and the proofs under 6 GiB (`scripts/lean-mem.py`, as `experiments/runtime-interval`), and needs `rustc` 1.97.1 for the tested claims (`RUSTUP_TOOLCHAIN=1.97.1`).
