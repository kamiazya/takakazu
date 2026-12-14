# runtime-interval

An executable enclosure model: intervals of `f32` values whose endpoints are rounded outward, so that the interval computed for an expression contains its exact real value. Addition, subtraction, multiplication and division are proven to contain the exact result in Lean, division by an interval that contains zero returns an explicit result, and a refinement by bisection either reaches a requested width, with a proof of the width, or reports that its budget ran out.

The model is executable: the generator runs it to produce test vectors, and a hand-written Rust prototype, which emulates outward rounding on the host's round-to-nearest arithmetic, is tested against them. This complements offline interval analysis, which bounds the values of a program once, before it runs: here the bounds are computed at run time, from the actual inputs.

## Design

### Directed rounding

The shared library's binary32 model (`Evidentc.Binary32`) defines every operation for any rounding function of a sign and a nonnegative rational `p / q` in units of `2^-149`, and provides round-to-nearest-even (`Binary32.ofRat`). `RuntimeInterval.down` and `RuntimeInterval.up` are rounding toward `-∞` and `+∞` built from the same pieces: the spacing `2^s` of binary32 values near `p / q`, and the quotient of `p / q` by it, truncated or rounded up. On overflow, rounding toward zero gives the largest finite value and rounding away from zero gives an infinity. `Binary32.addWith down`, `mulWith down` and `divWith down` are then the IEEE 754 operations rounded toward `-∞`.

### Intervals

`Ival.range lo hi` is the set of real numbers `x` with `lo ≤ x ≤ hi`, where `lo = -∞` or `hi = +∞` leaves it unbounded; `Ival.empty` is the empty set. A range with a NaN endpoint, `lo = +∞`, `hi = -∞` or `lo > hi` has no members, and every operation replaces it by `empty` first. Results write zero endpoints as `+0`.

- The lower bound of a result is the least of the lower bounds of its corners (`a + c` for a sum, the four products `a·c`, `a·d`, `b·c`, `b·d` for a product), each rounded toward `-∞`. A corner that IEEE 754 makes a NaN, `0 · ∞`, is `0`: members are real numbers, so a product with the member `0` is `0`. A NaN corner of a quotient (`∞ / ∞`) counts as `-∞`.
- The upper bound is the negation of the lower bound of the negated operation (`x · y = -(x · (-y))`). Since `up(t) = -down(-t)` (`RuntimeInterval.up_eq_neg_down`), rounding the upper corners toward `+∞` gives the same bits at the level of the rounding function; that `addWith`, `mulWith` and `divWith` commute with negation is not proven. The upper bounds are proven sound by the `*_sound` theorems either way, and one rounding function carries every proof.

### Division when the divisor contains zero

`Ival.div X Y` returns a `DivResult`: `empty`, `one i` or `two i j` (the union of two intervals).

| Divisor `Y = [c, d]` | Dividend `X = [a, b]` | Result |
|---|---|---|
| `c > 0` or `d < 0` | any | one interval from the corners |
| `[0, 0]` | any | `empty`: `Y` has no member other than `0` |
| contains `0`, not `[0, 0]` | contains `0` | the whole line |
| `c < 0 ≤ d` or `c ≤ 0 < d` | `a > 0` | `[-∞, a / c]` if `c < 0`, `[a / d, +∞]` if `d > 0`; two pieces if both |
| `c < 0 ≤ d` or `c ≤ 0 < d` | `b < 0` | `[-∞, b / d]` if `d > 0`, `[b / c, +∞]` if `c < 0`; two pieces if both |

The theorem covers every member `y ≠ 0` of `Y`; `x / 0` has no real value and is not enclosed. Because it covers every result, `empty` is returned only when no such `x` and `y` exist. `DivResult.hull` turns a result into one interval (two pieces become the whole line), for use inside an expression.

### Refinement

`refine F lo hi w budget` encloses a function on the box `[lo, hi]` with an inclusion function `F` (an interval function with `x ∈ X → f x ∈ F X`). It keeps a worklist of pieces, each with its enclosure: a piece whose enclosure has width at most `w` (exactly, compared in units of `2^-149`) is done; any other is split at its midpoint into two pieces, each evaluated by `F`. Each examined piece costs one unit of the budget. The outcome is `met` with every piece, or `unmet` with the pieces done and the pieces not yet examined, when the budget is used up (a piece not yet examined may already meet the width). Both outcomes cover the box with sound enclosures; only `met` claims a width.

Two inclusion functions are examples: `quad X = X · (1 - X)` for `x · (1 - x)` (`X` occurs twice, so a wide box overestimates) and `runge X = hull(1 / (1 + X · X))` for `1 / (1 + x²)` (on a box around `0`, `X · X` contains negative numbers, so the divisor contains `0` and the enclosure is a half-line until the box is split).

### Emulating outward rounding on round-to-nearest hardware

Rust, like most languages, gives no control of the rounding direction. `prototype/runtime_interval.rs` computes each operation rounded to nearest and then tests exactly on which side of the exact value the result lies, stepping down by one value (`f32::next_down`) when it lies above:

- a sum: the error term of TwoSum, exact when the rounded sum does not overflow;
- a product: the product of the operands converted to `f64`, which is exact;
- a quotient `q = e / y`: the product `q · y` in `f64`, exact, compared with `e`.

Rounding toward `+∞` is the negation of rounding toward `-∞` of the negated value. These rest on the host's `f32` and `f64` arithmetic rounding to nearest without flushing subnormals (an assumption), and are tested.

WGSL has no control of the rounding direction either, and in addition may flush subnormals to zero (WGSL § 15.7.2) and computes `x / y` within 2.5 ULP (§ 15.7.4), so its rounded results are not correctly rounded and the exact side test above does not apply. Outward rounding there would need a widening of each result by a bound on that operation's error (for example one step down with `nextDown` emulated on the bits, for an operation known to be faithful). This experiment has no WGSL prototype.

## Theorems

The definitions are in `RuntimeInterval/Defs.lean` (Lean core and the shared evidentc library only); the proofs are in `RuntimeInterval/Proof/` and use mathlib and `experiments/binary32-real`, which reads bit patterns as real numbers (`Binary32Real.toReal`).

| Theorem | Statement |
|---|---|
| `RuntimeInterval.down_loOk`, `up_hiOk` | `down` gives `-∞` or a finite value at most the exact one; `up` gives `+∞` or a finite value at least it |
| `RuntimeInterval.magDown_spec`, `magUp_spec`, `units_enc`, `quot_spec` | the magnitudes rounded toward zero and away from zero, their encoding, and the bracketing of the exact value |
| `RuntimeInterval.up_eq_neg_down` | `up` is `down` of the negation, negated |
| `RuntimeInterval.loOk_minLo` | the least of two lower bounds is a lower bound if either is |
| `RuntimeInterval.neg_sound`, `add_sound`, `sub_sound`, `mul_sound` | for every pair of intervals and every real `x ∈ X`, `y ∈ Y`: `-x`, `x + y`, `x - y`, `x · y` are members of the computed interval |
| `RuntimeInterval.loMul_loOk` | for `x ∈ [a, b]`, `y ∈ [c, d]` some corner bounds `x · y` from below, with infinite endpoints and zeros |
| `RuntimeInterval.div_sound`, `memD_hull` | for `y ≠ 0`, `x / y` is a member of `X.div Y` and of its hull |
| `RuntimeInterval.loDiv_pos`, `loDiv_neg`, `memD_divAcross` | the lower bounds of a quotient by a positive and a negative divisor, and the half-lines when the divisor contains `0` |
| `RuntimeInterval.refine_sound` | in both outcomes, every `x` in the box is in a returned piece whose enclosure contains `f x` |
| `RuntimeInterval.refine_met_width` | if the outcome is `met`, every enclosure is empty or finite with `hi - lo ≤ w` as real numbers |
| `RuntimeInterval.refine_unmet_budget` | if the outcome is `unmet`, pieces remain and the whole budget was used |
| `RuntimeInterval.quad_incl`, `runge_incl` | the two examples are inclusion functions |
| `RuntimeInterval.addNearest_not_sound`, `add_outward_bits` | negative control: rounding the endpoints of `[1, 1] + [2^-25, 2^-25]` to nearest gives `[1, 1]`, which does not contain `1 + 2^-25`; the model gives `[1, 1 + 2^-23]` |
| `RuntimeInterval.divNaive_not_sound`, `div_across_bits` | negative control: dividing by the corners of `[-1, 1]` as if it were positive gives `[1, 1] / [-1, 1] = [-1, 1]`, which does not contain `1 / 0.5`; the model gives `[-∞, -1]` and `[1, +∞]` |
| `RuntimeInterval.refineClaim_width_false`, `refine_unmet_bits` | negative control: a refinement that reports `met` once the budget is used up claims a width that one of its pieces does not have; the model reports `unmet` |

`check.sh` prints the axioms of these theorems: `propext`, `Classical.choice` and `Quot.sound` only. The concrete statements of the negative controls are decided by the kernel (`decide +kernel`), not by `native_decide`.

## Claims

The manifest (`lake exe generate manifest`) lists the claims with their status. In short:

- **Proven:** directed rounding bounds the exact value; containment of negation, sum, difference, product and quotient for every pair of intervals, with infinite endpoints, empty and ill-formed intervals; the division policy for a divisor that contains zero; soundness of refinement in both outcomes, its width when met and the used-up budget when unmet; three negative controls.
- **Tested:** the compiled Lean reference on pairs of intervals (edge cases and pseudo-random) and refinements; the Rust prototype against these vectors, bitwise; the prototype's rounding toward `-∞` and `+∞` against the host's `f64` arithmetic on products and on sums that are exact in `f64`; five mutated prototypes that must fail; the outcomes of refinement for the examples. Each tested claim states its counts, and `check.sh` verifies them (`tested-claims.txt`).
- **Assumed:** the host's `f32` and `f64` arithmetic rounds to nearest, ties to even, without flushing subnormals; the prototype's emulation rests on it.
- **Unknown:** a theorem about the Rust code; that `down` and `up` are correctly rounded (nearest in their direction), that results have `lo ≤ hi`, how much an enclosure overestimates, and that any budget suffices for a width; square root and other functions; WGSL and GPUs.

## Searched before writing

mathlib v4.19.0 has `NonemptyInterval` and `Interval` (`Mathlib/Algebra/Order/Interval/Basic.lean`), whose multiplication needs monotone multiplication (`MulLeftMono`), which ℝ does not have, and `Set.Icc` with lemmas such as `Set.Icc_add_Icc_subset`; neither has rounded or infinite endpoints. `EReal` has an order and `0 · ⊤ = 0`, but the proofs need only the order, so endpoints stay bit patterns. `Mathlib/Data/FP/Basic.lean` has unsafe floating point operations only, and `Int.floor` and `Int.ceil` round to integers. Lean core, Batteries, `Evidentc.Binary32` and `Binary32Real` have rounding to nearest only. The proofs reuse `Binary32Real.toReal`, `signed_units`, `toReal_neg` and the core `Nat.log2` lemmas.

## Related work

- **Interval arithmetic** (R. E. Moore, *Interval Analysis*, 1966; R. E. Moore, R. B. Kearfott and M. J. Cloud, *Introduction to Interval Analysis*, SIAM, 2009): outward rounding, inclusion functions, and refinement by subdivision to reduce overestimation.
- **IEEE 1788-2015**, the standard for interval arithmetic: its set-based flavour defines intervals as sets of reals, with empty and unbounded intervals, and division by an interval containing zero through a two-output operation (`mulRevToPair`), as `DivResult.two` here.
- **Emulated directed rounding**: error-free transformations (TwoSum, D. E. Knuth, *The Art of Computer Programming*, vol. 2; products in a wider format) give the exact error of a rounded-to-nearest operation, from which the result rounded in a direction follows; libraries such as kv and the `inari` crate use similar techniques or the hardware rounding modes.

## Scope and limits

- Only `+`, `-`, `·`, `/` on binary32 endpoints. Not covered: square root and other functions, other formats, the tightness of the enclosures, a bound on the work refinement needs.
- The prototype is written by hand and tested, not generated from the model or proven.

## Running

```
bash experiments/runtime-interval/check.sh
```

`check.sh` fetches the mathlib build cache, builds the definitions and the generator under a bound of 3 GiB of resident memory and the proofs under 6 GiB (`scripts/lean-mem.py`, with 64 GiB of virtual memory only as a stop for a runaway allocation; under the former bound of virtual memory, a Lean process that imports mathlib failed to create its threads under 5 GiB where this was measured), and needs `rustc` 1.97.1 for the tested claims (`RUSTUP_TOOLCHAIN=1.97.1`).
