import Binary32Real.Basic

/-!
# The grid of binary32 values: zero, the literal `0.0`, and multiples of the spacing

Facts about the bit model `Evidentc.Binary32` (the bit patterns, read over ℝ by `toReal`) that
the error-bound lemmas of `Binary32Real.Basic` and `Binary32Real.Full` do not give, because
they bound a rounding rather than describe the set of values:

* the literal `0.0` (`ofDecimal 0 0`) is `+0` (`ofDecimal_zero`), finite, of value `0`
  (`isFinite_ofDecimal_zero`, `signedUnits_ofDecimal_zero`, `toReal_ofDecimal_zero`), and no
  value `q` with `0 ≤ toReal q` is below it (`lt_ofDecimal_zero`; a NaN is below nothing);
* the square root of `±0` is that zero itself (`sqrt_of_isZero`), as IEEE 754 § 6.3 requires;
  `sqrt_rel` (in `Binary32Real.Sqrt`) covers only `toReal x > 0`;
* **the lattice**: a value of magnitude at least `2^j · 2^-149` with `j ≥ 23` (that is
  `|toReal x| ≥ 2^k` with `k = j - 149 ≥ -126`) is an integer multiple of `2^(j-23) · 2^-149`
  (`2^(k-23)`), the spacing of the binade `[2^k, 2^(k+1))` (`pow_dvd_units`, in units;
  `toReal_lattice`, over ℝ). No upper bound `|toReal x| < 2^(k+1)` is needed: a value in a
  higher binade is a multiple of a larger power of two. Every value is a multiple of `2^-149`
  (`toReal_mem_lattice`);
* **normality**: a value of magnitude at least `2^-126` has a biased exponent of at least `1`
  (`one_le_expField`), and is normal if finite (`isNormal_of_le`).

These are statements about the bit model only. They say nothing about how a CPU, a GPU or a
compiler computes `f32`: that a target computes `Binary32.rne` is an assumption stated
elsewhere (`Evidentc/Target/Binary32.lean`).

Searched before writing (AGENTS.md): the shared library (`Evident.Numerics.Binary32`) has
`isNormal_parts` (the fields of a normal pattern) and the comparison lemmas `lt_zero_zero` and
`lt_one_or_zero_lt`, but nothing that relates a magnitude to a spacing or to the exponent field;
this package has `abs_toReal`, `units_lt` and `units_ne_zero_of_toReal`. mathlib v4.36.0 has no
binary32 model (see `Binary32Real.Basic`); the divisibility lemmas used are Lean core's
`Nat.pow_dvd_pow`, `Nat.dvd_mul_left_of_dvd` and `Int.natCast_dvd_natCast`.

Overlap with a package that depends on this one: `experiments/exp-f32` has `units_dvd`
(`ExpF32/SinCosBound.lean`, the statement of `pow_dvd_units` with the index shifted by 23),
and `units_normal` and `units_ge_of_abs` (`ExpF32/LogBound.lean`, which cover part of
`one_le_expField` and `isNormal_of_le`). They cannot be reused here because the dependency
runs the other way; the lemmas are stated here so that packages which do not depend on
`exp-f32` can use them.

This file depends on mathlib; the shared library does not.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace Binary32Real

open Evidentc Evidentc.Binary32

/-! ## The literal `0.0` -/

/-- The literal `0.0` is `+0`. Decided by the kernel. -/
theorem ofDecimal_zero : ofDecimal 0 0 = zero false := by decide +kernel

theorem signedUnits_ofDecimal_zero : signedUnits (ofDecimal 0 0) = 0 := by decide +kernel

theorem isFinite_ofDecimal_zero : isFinite (ofDecimal 0 0) = true := by decide +kernel

theorem toReal_ofDecimal_zero : toReal (ofDecimal 0 0) = 0 := by
  unfold toReal
  rw [signedUnits_ofDecimal_zero]
  simp

/-- A value that is not negative over ℝ has a nonnegative signed magnitude. -/
theorem signedUnits_nonneg (q : BitVec 32) (hq : 0 ≤ toReal q) : 0 ≤ signedUnits q := by
  by_contra hc
  have hn : (signedUnits q : ℝ) < 0 := by exact_mod_cast not_le.mp hc
  have : toReal q < 0 := by
    unfold toReal
    exact div_neg_of_neg_of_pos hn (by positivity)
  linarith

/-- **The guard `q < 0.0` is false** for every `q` with `0 ≤ toReal q`, `-0` included. No
finiteness is needed: a NaN compares false with everything (`Binary32.lt`), and an infinity has
a signed magnitude of its own sign. -/
theorem lt_ofDecimal_zero (q : BitVec 32) (hq : 0 ≤ toReal q) : lt q (ofDecimal 0 0) = false := by
  unfold lt
  rw [signedUnits_ofDecimal_zero,
    decide_eq_false (Int.not_lt.mpr (signedUnits_nonneg q hq)), Bool.and_false]

/-! ## The square root of a zero -/

/-- A zero is not a NaN. -/
theorem isNaN_of_isZero {x : BitVec 32} (h : isZero x = true) : isNaN x = false := by
  have hx := x.isLt
  simp only [isZero, beq_iff_eq] at h
  have hE : ¬ expField x = 255 := by unfold expField; omega
  simp [isNaN, hE]

/-- **`√(±0) = ±0`**: the square root of a zero is that zero, sign included. -/
theorem sqrt_of_isZero (x : BitVec 32) (h : isZero x = true) : sqrt x = x := by
  simp only [sqrt, sqrtWith, isNaN_of_isZero h, h, Bool.false_eq_true, ite_false, ite_true]

/-! ## The lattice -/

/-- A value with biased exponent `0` (a subnormal or a zero) has fewer than `2^23` units. -/
theorem units_lt_of_expField_zero (x : BitVec 32) (hE : expField x = 0) : units x < 2 ^ 23 := by
  have hF : fracField x < 2 ^ 23 := Nat.mod_lt _ (by decide)
  unfold units
  rw [ite_eq_left hE]
  exact hF

/-- **The lattice, in units of `2^-149`**: a value of at least `2^j` units, `j ≥ 23`, is a
multiple of `2^(j-23)` units. -/
theorem pow_dvd_units (x : BitVec 32) (j : ℕ) (hj : 23 ≤ j) (h : 2 ^ j ≤ units x) :
    2 ^ (j - 23) ∣ units x := by
  have hF : fracField x < 2 ^ 23 := Nat.mod_lt _ (by decide)
  have h23 : 2 ^ 23 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
  unfold units at h ⊢
  by_cases hE : expField x = 0
  · rw [ite_eq_left hE] at h
    exact absurd (Nat.lt_of_le_of_lt h (Nat.lt_of_lt_of_le hF h23)) (Nat.lt_irrefl _)
  · rw [ite_eq_right hE] at h ⊢
    have hle : j - 23 ≤ expField x - 1 := by
      apply Nat.le_of_not_lt
      intro hc
      have h1 : 24 + (expField x - 1) ≤ j := by omega
      have h2 : (2 ^ 23 + fracField x) * 2 ^ (expField x - 1) < 2 ^ 24 * 2 ^ (expField x - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      have h3 : 2 ^ 24 * 2 ^ (expField x - 1) ≤ 2 ^ j := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) h1
      exact absurd (Nat.lt_of_le_of_lt h (Nat.lt_of_lt_of_le h2 h3)) (Nat.lt_irrefl _)
    exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 hle) _

/-- **The lattice over ℝ**: if `2^j · 2^-149 ≤ |toReal x|` with `j ≥ 23` (`2^k ≤ |toReal x|`
with `k = j - 149 ≥ -126`), then `toReal x` is an integer multiple of `2^(j-23) · 2^-149`
(`2^(k-23)`). -/
theorem toReal_lattice (x : BitVec 32) (j : ℕ) (hj : 23 ≤ j)
    (h : (2 : ℝ) ^ j / 2 ^ 149 ≤ |toReal x|) :
    ∃ n : ℤ, toReal x = n * 2 ^ (j - 23) / 2 ^ 149 := by
  rw [abs_toReal] at h
  have hu : 2 ^ j ≤ units x := by
    have h' : (2 : ℝ) ^ j ≤ units x := (div_le_div_iff_of_pos_right (by positivity)).mp h
    exact_mod_cast h'
  have hd : ((2 ^ (j - 23) : ℕ) : ℤ) ∣ signedUnits x := by
    have hn := Int.natCast_dvd_natCast.mpr (pow_dvd_units x j hj hu)
    unfold signedUnits
    split
    · exact dvd_neg.mpr hn
    · exact hn
  obtain ⟨n, hn⟩ := hd
  refine ⟨n, ?_⟩
  unfold toReal
  rw [hn]
  push_cast
  ring

/-- Every value is an integer multiple of `2^-149` (the integer is `signedUnits x`). -/
theorem toReal_mem_lattice (x : BitVec 32) : ∃ n : ℤ, toReal x = n / 2 ^ 149 :=
  ⟨signedUnits x, rfl⟩

/-! ## Normality -/

/-- A value of magnitude at least `2^-126` has a biased exponent of at least `1`. -/
theorem one_le_expField (x : BitVec 32) (h : 1 / 2 ^ 126 ≤ |toReal x|) : 1 ≤ expField x := by
  by_contra hc
  have hE : expField x = 0 := by omega
  have hu : ((units x : ℕ) : ℝ) < 2 ^ 23 := by exact_mod_cast units_lt_of_expField_zero x hE
  rw [abs_toReal] at h
  have h2 : (units x : ℝ) / 2 ^ 149 < 1 / 2 ^ 126 := by
    rw [div_lt_iff₀ (by positivity)]
    calc (units x : ℝ) < 2 ^ 23 := hu
      _ = 1 / 2 ^ 126 * 2 ^ 149 := by norm_num
  linarith

/-- **A finite value of magnitude at least `2^-126` is normal.** -/
theorem isNormal_of_le (x : BitVec 32) (hx : isFinite x = true) (h : 1 / 2 ^ 126 ≤ |toReal x|) :
    isNormal x = true := by
  have h1 := one_le_expField x h
  simp only [isFinite, bne_iff_ne, ne_eq] at hx
  have h0 : ¬ expField x = 0 := by omega
  simp [isNormal, h0, hx]

end Binary32Real
