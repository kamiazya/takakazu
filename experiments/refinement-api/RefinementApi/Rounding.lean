import RefinedValues.F32

/-!
# Rounding and a mathematical refinement

`experiments/refined-values` proves that positivity of a real quantity does not give positivity
of its binary32 rounding (`RefinedValues.real_positive_not_rounded`,
`RefinedValues.threshold_examples`), that the rounded product of two positive values can be `+0`
(`RefinedValues.mul_underflows`), and the conditions under which positivity is kept
(`RefinedValues.positive_of_ge_min`, `RefinedValues.positive_mul_iff`). The arithmetic is not
repeated here. This module states what those theorems mean for the type of a rounded result:

* no signature "positive real in, `Positive` binary32 out" is sound for rounding
  (`round_not_preserving`), and none "`Positive` in, `Positive` out" for the binary32 product,
  even on finite operands (`mul_not_preserving`);
* the product can carry the refinement under the proven side condition (`mulPositive`, whose
  representation is the product alone, `mulPositive_val`), or after a run-time check, which
  rejects the underflowing product and accepts `1 * 1` (`mul_check_examples`);
* a conversion to an integer loses it too: the positive value `0.5` converts to the word `0`
  under Rust's `as`, under WGSL's conversion and under the checked conversion of
  `experiments/conversions`, so a result of that conversion cannot be typed as nonzero
  (`positive_converts_to_zero`).

In the other direction a refinement can survive a rounding that changes the value: every nonzero
word converts to a finite `Positive` binary32 value (`RefinedValues.positive_ofU32`), although
`2^24 + 1` is rounded to `2^24` (`Conversions.ofU32_boundaries`).
-/

namespace RefinementApi

open Evidentc.Binary32 RefinedValues

/-- **Rounding has no refined signature from real positivity to rounded positivity.** -/
theorem round_not_preserving : ¬ ∀ p q : Nat, 0 < p → 0 < q → Positive (ofRat false p q) :=
  fun h => threshold_examples.2.1 (h 1 2 (by decide) (by decide))

/-- **The binary32 product has no refined signature from `Positive` to `Positive`**, even on
finite operands: `2^-100 * 2^-100` is `+0`. -/
theorem mul_not_preserving :
    ¬ ∀ x y : BitVec 32, Finite x → Finite y → Positive x → Positive y → Positive (mul x y) :=
  fun h => mul_underflows.2.2.2
    (h _ _ mul_underflows.2.1 mul_underflows.2.1 mul_underflows.1 mul_underflows.1)

/-- The product of two finite positive values, typed as positive under the side condition that
the real product is above `2^-150`. -/
def mulPositive (x y : Refined Positive) (hx : Finite x.val) (hy : Finite y.val)
    (h : 2 ^ 149 < 2 * (units x.val * units y.val)) : Refined Positive :=
  ⟨mul x.val y.val, (positive_mul_iff hx hy x.property.2.2 y.property.2.2).2 h⟩

/-- The representation of the conditional product is the product: the side condition is a
proof, with no run-time check. -/
theorem mulPositive_val (x y : Refined Positive) (hx : Finite x.val) (hy : Finite y.val)
    (h : 2 ^ 149 < 2 * (units x.val * units y.val)) :
    (mulPositive x y hx hy h).val = mul x.val y.val := rfl

/-- The run-time check after the product: it rejects `2^-100 * 2^-100` and returns `1 * 1`. -/
theorem mul_check_examples :
    (Refined.check Positive (mul 0x0D800000 0x0D800000)).map Subtype.val = none ∧
      (Refined.check Positive (mul 0x3F800000 0x3F800000)).map Subtype.val = some 0x3F800000 := by
  decide +kernel

/-- **A conversion to an integer loses positivity**: `0.5` is finite and positive, and converts
to `0` under Rust's `as`, under WGSL's conversion and under the checked conversion. -/
theorem positive_converts_to_zero :
    Positive 0x3F000000 ∧ Finite 0x3F000000 ∧ Conversions.rustAsU32 0x3F000000 = 0 ∧
      Conversions.wgslToU32 0x3F000000 = some 0 ∧
      Conversions.toU32Checked 0x3F000000 = some 0 := by
  decide +kernel

end RefinementApi
