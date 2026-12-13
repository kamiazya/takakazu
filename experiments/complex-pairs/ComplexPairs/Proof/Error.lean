import ComplexPairs.Proof.Algebra
import Binary32Real.Full
import Mathlib.Analysis.Complex.Norm

/-!
# Error propagation of `+` and `·` on binary32 pairs

The scalars are IEEE 754 binary32 with round-to-nearest-even (`Evidentc.Binary32.rne`). A bit
pattern is read over ℝ by `Binary32Real.toReal`, a pair of bit patterns as a complex number by
`toC32`. `u = 2^-24` is the unit roundoff. The rounding lemmas are those of
`experiments/binary32-real` (`Binary32Real.mul_err`, `add_err`, `sub_err`: the standard model
with underflow, below the overflow threshold); nothing about rounding is proven again here,
except that a sum or difference of two binary32 values has no underflow error (`add_abs`,
`sub_abs`, from the grid `2^-149` on which both the operands and the result lie), and that a
zero product is exact (`mul_abs`).

Scope of every bound: finite operands, round-to-nearest-even, gradual underflow, each
operation rounded once in the order written (no fused multiply-add, no reassociation), and
the explicit hypotheses against overflow. Inputs are taken as exact.

* `add_error`: if `|a + c|` and `|b + d|` are below the overflow threshold, both components
  of the sum are finite and each has relative error at most `u`:
  `|re − (a + c)| ≤ u·|a + c|`. `add_norm_error`: `‖fl(z + w) − (z + w)‖ ≤ u·‖z + w‖` in `ℂ`.
* `mul_error`: if `|a·c| + |b·d| ≤ 2^127`, `|a·d| + |b·c| ≤ 2^127` and none of the four
  products underflows (`NoUnderflow`: zero, or at least `2^-126` in magnitude), both
  components of the product are finite and
  `|re − (a·c − b·d)| ≤ (2u + u²)·(|a·c| + |b·d|)`,
  `|im − (a·d + b·c)| ≤ (2u + u²)·(|a·d| + |b·c|)`.
* `mul_error_underflow`: without the hypothesis on underflow, the same bounds plus
  `(2 + 2u)·2^-150`.
* `mul_norm_error`: under the hypotheses of `mul_error`,
  `‖fl(z · w) − z · w‖ ≤ √2·(2u + u²)·‖z‖·‖w‖` in `ℂ`. The constant `√2·(2u + u²) ≈ 2.83·u`
  is what the componentwise bound gives. It is not the least: Brent, Percival and Zimmermann
  (*Error bounds on complex floating-point multiplication*, Math. Comp. 76 (2007)) prove
  `√5·u`, which is not proven here.
* `mul_re_no_relative_bound`: the bound of the real part is relative to `|a·c| + |b·d|`, not
  to `|a·c − b·d|`. On the operands of `mul_re_cancels`, which meet every hypothesis of
  `mul_error`, the computed real part is `0` and the exact real part is `2^-24`.

* `absLe_iff`, `absLe_nan`: the comparison `absLe` of `ComplexPairs.Defs`, which chooses the
  branch of Smith's algorithm, is `|x| ≤ |y|` on finite bit patterns and false on a NaN.

Searched before writing (AGENTS.md): mathlib v4.19.0 has no floating-point error analysis of
complex arithmetic; `Complex.sq_norm` and `Complex.normSq_apply` are used for the norm.
Among the experiments, `experiments/adaptive-predicates` proves the same fact about sums and
differences (`AdaptivePredicates.rel_of_grid`, `add_grid`, `sub_grid`, in the form
`z = t·(1 + δ)`) and bounds a difference of two products of differences
(`AdaptivePredicates.orient_err_real`) for its orientation predicate. They are in the proof
modules of that experiment, not in `experiments/binary32-real`, and are not required here:
`rounded_grid`, `add_abs` and `sub_abs` state the fact again, in the form `|z − t| ≤ u·|t|`.
One copy in `experiments/binary32-real` would serve both. No experiment and nothing in
evidentc has a comparison of binary32 magnitudes, a complex product or a complex division.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace ComplexPairs

open Evidentc Evidentc.Binary32 Binary32Real

/-- The complex number of a pair of binary32 bit patterns. -/
noncomputable def toC32 (z : BitVec 32 × BitVec 32) : ℂ := toC (toReal z.1, toReal z.2)

/-- The product `p` does not underflow: it is zero, or at least `2^-126` in magnitude. -/
def NoUnderflow (p : ℝ) : Prop := p = 0 ∨ 1 / 2 ^ 126 ≤ |p|

/-! ## Scalar lemmas -/

/-- A rounded value of a multiple of `2^-149` has no underflow error: binary32 values are
multiples of `2^-149`, so a subnormal such value is rounded to itself. -/
theorem rounded_grid {n : ℤ} {z : BitVec 32} (h : Rounded ((n : ℝ) / 2 ^ 149) (toReal z)) :
    |toReal z - (n : ℝ) / 2 ^ 149| ≤ u * |(n : ℝ) / 2 ^ 149| := by
  by_cases ht : 1 / 2 ^ 126 ≤ |(n : ℝ) / 2 ^ 149|
  · obtain ⟨δ, hδ, hz⟩ := h.rel ht
    rw [hz, show (n : ℝ) / 2 ^ 149 * (1 + δ) - n / 2 ^ 149 = (n : ℝ) / 2 ^ 149 * δ by ring,
      abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hδ (abs_nonneg _)
  · have h1 := h.abs_of_lt (not_le.1 ht)
    have hm : toReal z - (n : ℝ) / 2 ^ 149 = ((signedUnits z - n : ℤ) : ℝ) / 2 ^ 149 := by
      unfold toReal; push_cast; ring
    rw [hm] at h1 ⊢
    have h2 : |((signedUnits z - n : ℤ) : ℝ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 149), div_le_iff₀ (by positivity)] at h1
      calc |((signedUnits z - n : ℤ) : ℝ)| ≤ 1 / 2 ^ 150 * 2 ^ 149 := h1
        _ = 1 / 2 := by norm_num
    have h3 : signedUnits z - n = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ |((signedUnits z - n : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
      linarith
    rw [h3, Int.cast_zero, zero_div, abs_zero]
    exact mul_nonneg u_pos.le (abs_nonneg _)

/-- `-` of finite values below the overflow threshold: finite, relative error at most `u`,
with no underflow term. -/
theorem sub_abs (x y : BitVec 32) (hx : isFinite x = true) (hy : isFinite y = true)
    (h : |toReal x - toReal y| < overflowThreshold) :
    isFinite (Binary32.sub x y) = true ∧
      |toReal (Binary32.sub x y) - (toReal x - toReal y)| ≤ u * |toReal x - toReal y| := by
  obtain ⟨hf, hr⟩ := sub_err x y hx hy h
  have e : toReal x - toReal y = ((signedUnits x - signedUnits y : ℤ) : ℝ) / 2 ^ 149 := by
    unfold toReal; push_cast; ring
  rw [e] at hr ⊢
  exact ⟨hf, rounded_grid hr⟩

/-- `+` of finite values below the overflow threshold: finite, relative error at most `u`,
with no underflow term. -/
theorem add_abs (x y : BitVec 32) (hx : isFinite x = true) (hy : isFinite y = true)
    (h : |toReal x + toReal y| < overflowThreshold) :
    isFinite (Binary32.add x y) = true ∧
      |toReal (Binary32.add x y) - (toReal x + toReal y)| ≤ u * |toReal x + toReal y| := by
  obtain ⟨hf, hr⟩ := add_err x y hx hy h
  have e : toReal x + toReal y = ((signedUnits x + signedUnits y : ℤ) : ℝ) / 2 ^ 149 := by
    unfold toReal; push_cast; ring
  rw [e] at hr ⊢
  exact ⟨hf, rounded_grid hr⟩

/-- `*` below the overflow threshold: finite, error at most `u·|x·y| + 2^-150`. -/
theorem mul_abs_underflow (x y : BitVec 32) (hx : isFinite x = true) (hy : isFinite y = true)
    (h : |toReal x * toReal y| < overflowThreshold) :
    isFinite (Binary32.mul x y) = true ∧
      |toReal (Binary32.mul x y) - toReal x * toReal y| ≤ u * |toReal x * toReal y| + 1 / 2 ^ 150 := by
  obtain ⟨hf, hr⟩ := mul_err x y hx hy h
  exact ⟨hf, hr.abs_sub_le⟩

/-- `*` below the overflow threshold of a product that does not underflow: finite, relative
error at most `u`; a zero product is exact. -/
theorem mul_abs (x y : BitVec 32) (hx : isFinite x = true) (hy : isFinite y = true)
    (h : |toReal x * toReal y| < overflowThreshold) (hn : NoUnderflow (toReal x * toReal y)) :
    isFinite (Binary32.mul x y) = true ∧
      |toReal (Binary32.mul x y) - toReal x * toReal y| ≤ u * |toReal x * toReal y| + 0 := by
  obtain ⟨hf, hr⟩ := mul_err x y hx hy h
  refine ⟨hf, ?_⟩
  rw [add_zero]
  rcases hn with h0 | hn
  · rw [h0] at hr ⊢
    have hr' : Rounded (((0 : ℤ) : ℝ) / 2 ^ 149) (toReal (Binary32.mul x y)) := by simpa using hr
    simpa using rounded_grid hr'
  · obtain ⟨δ, hδ, hz⟩ := hr.rel hn
    rw [hz, show toReal x * toReal y * (1 + δ) - toReal x * toReal y = toReal x * toReal y * δ by ring,
      abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hδ (abs_nonneg _)

/-! ## The difference and the sum of two rounded products -/

/-- Over ℝ: if `P₁`, `P₂` are within `u·|pᵢ| + e` of `p₁`, `p₂` and `R` is within
`u·|P₁ − P₂|` of `P₁ − P₂`, then `R` is within `(2u + u²)·(|p₁| + |p₂|) + (2 + 2u)·e` of
`p₁ − p₂`; and `|P₁ − P₂| ≤ (1 + u)·(|p₁| + |p₂|) + 2e`. -/
theorem diff_core {p1 p2 P1 P2 e : ℝ} (h1 : |P1 - p1| ≤ u * |p1| + e)
    (h2 : |P2 - p2| ≤ u * |p2| + e) :
    |P1 - P2| ≤ (1 + u) * (|p1| + |p2|) + 2 * e ∧
      ∀ R : ℝ, |R - (P1 - P2)| ≤ u * |P1 - P2| →
        |R - (p1 - p2)| ≤ (2 * u + u ^ 2) * (|p1| + |p2|) + (2 + 2 * u) * e := by
  have hu := u_pos
  have hP : |P1 - P2| ≤ (1 + u) * (|p1| + |p2|) + 2 * e := by
    have t : |P1 - P2| ≤ |P1 - p1| + |P2 - p2| + |p1| + |p2| :=
      abs_le.2 ⟨by linarith [neg_abs_le (P1 - p1), le_abs_self (P2 - p2), neg_abs_le p1, le_abs_self p2],
        by linarith [le_abs_self (P1 - p1), neg_abs_le (P2 - p2), le_abs_self p1, neg_abs_le p2]⟩
    linarith
  refine ⟨hP, fun R hR => ?_⟩
  have t : |R - (p1 - p2)| ≤ |R - (P1 - P2)| + |P1 - p1| + |P2 - p2| :=
    abs_le.2 ⟨by linarith [neg_abs_le (R - (P1 - P2)), neg_abs_le (P1 - p1), le_abs_self (P2 - p2)],
      by linarith [le_abs_self (R - (P1 - P2)), le_abs_self (P1 - p1), neg_abs_le (P2 - p2)]⟩
  have hR' : |R - (P1 - P2)| ≤ u * ((1 + u) * (|p1| + |p2|) + 2 * e) :=
    hR.trans (mul_le_mul_of_nonneg_left hP hu.le)
  nlinarith

/-- `(1 + u)·2^127 + 2·2^-150` is below the overflow threshold. -/
theorem below_threshold {S e t : ℝ} (hS : S ≤ 2 ^ 127) (he : e ≤ 1 / 2 ^ 150)
    (ht : t ≤ (1 + u) * S + 2 * e) : t < overflowThreshold := by
  have h1 : (1 + u) * S ≤ (1 + u) * 2 ^ 127 := mul_le_mul_of_nonneg_left hS (by linarith [u_pos])
  have h2 : (1 + u) * (2 : ℝ) ^ 127 + 2 * (1 / 2 ^ 150) < overflowThreshold := by
    unfold u overflowThreshold; norm_num
  linarith

/-- The rounded difference of two finite values `P₁`, `P₂` that are within `u·|pᵢ| + e` of
`p₁`, `p₂` (rounded products), with `|p₁| + |p₂| ≤ 2^127` and `e ≤ 2^-150`. -/
theorem sub_of_products {P1 P2 : BitVec 32} {p1 p2 e : ℝ} (he : e ≤ 1 / 2 ^ 150)
    (hf1 : isFinite P1 = true) (hf2 : isFinite P2 = true)
    (h1 : |toReal P1 - p1| ≤ u * |p1| + e) (h2 : |toReal P2 - p2| ≤ u * |p2| + e)
    (hs : |p1| + |p2| ≤ 2 ^ 127) :
    isFinite (Binary32.sub P1 P2) = true ∧
      |toReal (Binary32.sub P1 P2) - (p1 - p2)| ≤
        (2 * u + u ^ 2) * (|p1| + |p2|) + (2 + 2 * u) * e := by
  obtain ⟨hP, hcore⟩ := diff_core h1 h2
  obtain ⟨hf, hr⟩ := sub_abs P1 P2 hf1 hf2 (below_threshold hs he hP)
  exact ⟨hf, hcore _ hr⟩

/-- The rounded sum of two rounded products, as `sub_of_products`. -/
theorem add_of_products {P1 P2 : BitVec 32} {p1 p2 e : ℝ} (he : e ≤ 1 / 2 ^ 150)
    (hf1 : isFinite P1 = true) (hf2 : isFinite P2 = true)
    (h1 : |toReal P1 - p1| ≤ u * |p1| + e) (h2 : |toReal P2 - p2| ≤ u * |p2| + e)
    (hs : |p1| + |p2| ≤ 2 ^ 127) :
    isFinite (Binary32.add P1 P2) = true ∧
      |toReal (Binary32.add P1 P2) - (p1 + p2)| ≤
        (2 * u + u ^ 2) * (|p1| + |p2|) + (2 + 2 * u) * e := by
  have h2' : |(-toReal P2) - (-p2)| ≤ u * |-p2| + e := by
    rw [show -toReal P2 - -p2 = -(toReal P2 - p2) by ring, abs_neg, abs_neg]; exact h2
  obtain ⟨hP, hcore⟩ := diff_core h1 h2'
  rw [abs_neg] at hP hcore
  rw [sub_neg_eq_add] at hP
  obtain ⟨hf, hr⟩ := add_abs P1 P2 hf1 hf2 (below_threshold hs he hP)
  have := hcore (toReal (Binary32.add P1 P2)) (by rw [sub_neg_eq_add]; exact hr)
  rw [sub_neg_eq_add] at this
  exact ⟨hf, this⟩

/-! ## Addition -/

/-- **Error of the sum, componentwise**: for finite components whose exact sums are below the
overflow threshold, both components of `fl(z + w)` are finite and each has relative error at
most `u` (subnormal sums are exact). -/
theorem add_error (a b c d : BitVec 32) (ha : isFinite a = true) (hb : isFinite b = true)
    (hc : isFinite c = true) (hd : isFinite d = true)
    (hre : |toReal a + toReal c| < overflowThreshold)
    (him : |toReal b + toReal d| < overflowThreshold) :
    isFinite (add rne (a, b) (c, d)).1 = true ∧ isFinite (add rne (a, b) (c, d)).2 = true ∧
      |toReal (add rne (a, b) (c, d)).1 - (toReal a + toReal c)| ≤ u * |toReal a + toReal c| ∧
      |toReal (add rne (a, b) (c, d)).2 - (toReal b + toReal d)| ≤ u * |toReal b + toReal d| := by
  obtain ⟨hf1, h1⟩ := add_abs a c ha hc hre
  obtain ⟨hf2, h2⟩ := add_abs b d hb hd him
  exact ⟨hf1, hf2, h1, h2⟩

/-- Over ℝ: componentwise relative errors at most `k` give a relative error at most `k` in
the norm of `ℂ`. -/
theorem norm_of_relative {x y s t k : ℝ} (hk : 0 ≤ k) (hx : |x - s| ≤ k * |s|)
    (hy : |y - t| ≤ k * |t|) :
    ‖(⟨x, y⟩ : ℂ) - ⟨s, t⟩‖ ≤ k * ‖(⟨s, t⟩ : ℂ)‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hk (norm_nonneg _))
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  have h1 : (x - s) * (x - s) ≤ k ^ 2 * (s * s) := by
    have := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs, mul_pow, sq_abs] at this
    nlinarith
  have h2 : (y - t) * (y - t) ≤ k ^ 2 * (t * t) := by
    have := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs, mul_pow, sq_abs] at this
    nlinarith
  nlinarith

/-- **Error of the sum in ℂ**: under the hypotheses of `add_error`,
`‖fl(z + w) − (z + w)‖ ≤ u·‖z + w‖`. -/
theorem add_norm_error (a b c d : BitVec 32) (ha : isFinite a = true) (hb : isFinite b = true)
    (hc : isFinite c = true) (hd : isFinite d = true)
    (hre : |toReal a + toReal c| < overflowThreshold)
    (him : |toReal b + toReal d| < overflowThreshold) :
    ‖toC32 (add rne (a, b) (c, d)) - (toC32 (a, b) + toC32 (c, d))‖ ≤
      u * ‖toC32 (a, b) + toC32 (c, d)‖ := by
  obtain ⟨-, -, h1, h2⟩ := add_error a b c d ha hb hc hd hre him
  have e : toC32 (a, b) + toC32 (c, d) = ⟨toReal a + toReal c, toReal b + toReal d⟩ := by
    apply Complex.ext <;> simp [toC32]
  rw [e]
  exact norm_of_relative u_pos.le h1 h2

/-! ## Multiplication -/

/-- The product with an error term `e` per scalar product: the common part of `mul_error`
(`e = 0`) and `mul_error_underflow` (`e = 2^-150`). -/
theorem mul_error_with {e : ℝ} (he : e ≤ 1 / 2 ^ 150) (a b c d : BitVec 32)
    (hac : isFinite (Binary32.mul a c) = true ∧
      |toReal (Binary32.mul a c) - toReal a * toReal c| ≤ u * |toReal a * toReal c| + e)
    (hbd : isFinite (Binary32.mul b d) = true ∧
      |toReal (Binary32.mul b d) - toReal b * toReal d| ≤ u * |toReal b * toReal d| + e)
    (had : isFinite (Binary32.mul a d) = true ∧
      |toReal (Binary32.mul a d) - toReal a * toReal d| ≤ u * |toReal a * toReal d| + e)
    (hbc : isFinite (Binary32.mul b c) = true ∧
      |toReal (Binary32.mul b c) - toReal b * toReal c| ≤ u * |toReal b * toReal c| + e)
    (hre : |toReal a * toReal c| + |toReal b * toReal d| ≤ 2 ^ 127)
    (him : |toReal a * toReal d| + |toReal b * toReal c| ≤ 2 ^ 127) :
    isFinite (mul rne (a, b) (c, d)).1 = true ∧ isFinite (mul rne (a, b) (c, d)).2 = true ∧
      |toReal (mul rne (a, b) (c, d)).1 - (toReal a * toReal c - toReal b * toReal d)| ≤
        (2 * u + u ^ 2) * (|toReal a * toReal c| + |toReal b * toReal d|) + (2 + 2 * u) * e ∧
      |toReal (mul rne (a, b) (c, d)).2 - (toReal a * toReal d + toReal b * toReal c)| ≤
        (2 * u + u ^ 2) * (|toReal a * toReal d| + |toReal b * toReal c|) + (2 + 2 * u) * e := by
  obtain ⟨hf1, h1⟩ := sub_of_products he hac.1 hbd.1 hac.2 hbd.2 hre
  obtain ⟨hf2, h2⟩ := add_of_products he had.1 hbc.1 had.2 hbc.2 him
  exact ⟨hf1, hf2, h1, h2⟩

theorem lt_threshold_of_le {p q : ℝ} (h : |p| + |q| ≤ 2 ^ 127) :
    |p| < overflowThreshold ∧ |q| < overflowThreshold := by
  have h2 : (2 : ℝ) ^ 127 < overflowThreshold := by unfold overflowThreshold; norm_num
  exact ⟨by linarith [abs_nonneg q], by linarith [abs_nonneg p]⟩

/-- **Error of the product, componentwise.** For finite `a`, `b`, `c`, `d` with
`|a·c| + |b·d| ≤ 2^127`, `|a·d| + |b·c| ≤ 2^127` and no underflow in the four products, both
components of `fl(z · w)` (four rounded products, one rounded difference, one rounded sum)
are finite, and
`|re − (a·c − b·d)| ≤ (2u + u²)·(|a·c| + |b·d|)`,
`|im − (a·d + b·c)| ≤ (2u + u²)·(|a·d| + |b·c|)`. -/
theorem mul_error (a b c d : BitVec 32) (ha : isFinite a = true) (hb : isFinite b = true)
    (hc : isFinite c = true) (hd : isFinite d = true)
    (hac : NoUnderflow (toReal a * toReal c)) (hbd : NoUnderflow (toReal b * toReal d))
    (had : NoUnderflow (toReal a * toReal d)) (hbc : NoUnderflow (toReal b * toReal c))
    (hre : |toReal a * toReal c| + |toReal b * toReal d| ≤ 2 ^ 127)
    (him : |toReal a * toReal d| + |toReal b * toReal c| ≤ 2 ^ 127) :
    isFinite (mul rne (a, b) (c, d)).1 = true ∧ isFinite (mul rne (a, b) (c, d)).2 = true ∧
      |toReal (mul rne (a, b) (c, d)).1 - (toReal a * toReal c - toReal b * toReal d)| ≤
        (2 * u + u ^ 2) * (|toReal a * toReal c| + |toReal b * toReal d|) ∧
      |toReal (mul rne (a, b) (c, d)).2 - (toReal a * toReal d + toReal b * toReal c)| ≤
        (2 * u + u ^ 2) * (|toReal a * toReal d| + |toReal b * toReal c|) := by
  have t1 := lt_threshold_of_le hre
  have t2 := lt_threshold_of_le him
  have := mul_error_with (e := 0) (by positivity) a b c d (mul_abs a c ha hc t1.1 hac)
    (mul_abs b d hb hd t1.2 hbd) (mul_abs a d ha hd t2.1 had) (mul_abs b c hb hc t2.2 hbc) hre him
  simpa using this

/-- **Error of the product with underflow.** Without the hypothesis on underflow, each bound
of `mul_error` holds with `(2 + 2u)·2^-150` added. -/
theorem mul_error_underflow (a b c d : BitVec 32) (ha : isFinite a = true) (hb : isFinite b = true)
    (hc : isFinite c = true) (hd : isFinite d = true)
    (hre : |toReal a * toReal c| + |toReal b * toReal d| ≤ 2 ^ 127)
    (him : |toReal a * toReal d| + |toReal b * toReal c| ≤ 2 ^ 127) :
    isFinite (mul rne (a, b) (c, d)).1 = true ∧ isFinite (mul rne (a, b) (c, d)).2 = true ∧
      |toReal (mul rne (a, b) (c, d)).1 - (toReal a * toReal c - toReal b * toReal d)| ≤
        (2 * u + u ^ 2) * (|toReal a * toReal c| + |toReal b * toReal d|) +
          (2 + 2 * u) * (1 / 2 ^ 150) ∧
      |toReal (mul rne (a, b) (c, d)).2 - (toReal a * toReal d + toReal b * toReal c)| ≤
        (2 * u + u ^ 2) * (|toReal a * toReal d| + |toReal b * toReal c|) +
          (2 + 2 * u) * (1 / 2 ^ 150) := by
  have t1 := lt_threshold_of_le hre
  have t2 := lt_threshold_of_le him
  exact mul_error_with le_rfl a b c d (mul_abs_underflow a c ha hc t1.1)
    (mul_abs_underflow b d hb hd t1.2) (mul_abs_underflow a d ha hd t2.1)
    (mul_abs_underflow b c hb hc t2.2) hre him

/-- Over ℝ: the componentwise bounds of a product, with the constant `k`, give
`√2·k·‖z‖·‖w‖` in the norm of `ℂ`. -/
theorem norm_of_componentwise {x y a b c d k : ℝ} (hk : 0 ≤ k)
    (hx : |x - (a * c - b * d)| ≤ k * (|a * c| + |b * d|))
    (hy : |y - (a * d + b * c)| ≤ k * (|a * d| + |b * c|)) :
    ‖(⟨x, y⟩ : ℂ) - ⟨a, b⟩ * ⟨c, d⟩‖ ≤ Real.sqrt 2 * k * (‖(⟨a, b⟩ : ℂ)‖ * ‖(⟨c, d⟩ : ℂ)‖) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Complex.sq_norm, Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  rw [abs_mul, abs_mul] at hx hy
  have hA := abs_nonneg a
  have hB := abs_nonneg b
  have hC := abs_nonneg c
  have hD := abs_nonneg d
  have h1 : (x - (a * c - b * d)) * (x - (a * c - b * d)) ≤ k ^ 2 * (|a| * |c| + |b| * |d|) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs, mul_pow] at this
    nlinarith
  have h2 : (y - (a * d + b * c)) * (y - (a * d + b * c)) ≤ k ^ 2 * (|a| * |d| + |b| * |c|) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs, mul_pow] at this
    nlinarith
  have h3 : (|a| * |c| + |b| * |d|) ^ 2 + (|a| * |d| + |b| * |c|) ^ 2 ≤
      2 * ((|a| ^ 2 + |b| ^ 2) * (|c| ^ 2 + |d| ^ 2)) := by
    nlinarith [mul_nonneg (sq_nonneg (|a| - |b|)) (add_nonneg (sq_nonneg |c|) (sq_nonneg |d|)),
      mul_nonneg (mul_nonneg hA hB) (sq_nonneg (|c| - |d|))]
  rw [sq_abs, sq_abs, sq_abs, sq_abs] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg k)
  nlinarith

/-- **Error of the product in ℂ.** Under the hypotheses of `mul_error`,
`‖fl(z · w) − z · w‖ ≤ √2·(2u + u²)·‖z‖·‖w‖`. -/
theorem mul_norm_error (a b c d : BitVec 32) (ha : isFinite a = true) (hb : isFinite b = true)
    (hc : isFinite c = true) (hd : isFinite d = true)
    (hac : NoUnderflow (toReal a * toReal c)) (hbd : NoUnderflow (toReal b * toReal d))
    (had : NoUnderflow (toReal a * toReal d)) (hbc : NoUnderflow (toReal b * toReal c))
    (hre : |toReal a * toReal c| + |toReal b * toReal d| ≤ 2 ^ 127)
    (him : |toReal a * toReal d| + |toReal b * toReal c| ≤ 2 ^ 127) :
    ‖toC32 (mul rne (a, b) (c, d)) - toC32 (a, b) * toC32 (c, d)‖ ≤
      Real.sqrt 2 * (2 * u + u ^ 2) * (‖toC32 (a, b)‖ * ‖toC32 (c, d)‖) := by
  obtain ⟨-, -, h1, h2⟩ := mul_error a b c d ha hb hc hd hac hbd had hbc hre him
  exact norm_of_componentwise (by have := u_pos; positivity) h1 h2

/-! ## The real part has no relative error bound with a constant below 1 -/

theorem toReal_of_units {x : BitVec 32} {n : ℤ} (h : signedUnits x = n) :
    toReal x = (n : ℝ) / 2 ^ 149 := by
  unfold toReal; rw [h]

/-- **The bound of the real part is not relative to the real part.** The operands
`z = (1 + 2^-12, 1)`, `w = (1 + 2^-12, 1 + 2^-11)` meet every hypothesis of `mul_error`
(finite, no underflow, far from overflow); the computed real part of `z · w` is `0`, and the
exact real part is `2^-24`. So no bound `|re − (a·c − b·d)| ≤ K·|a·c − b·d|` with `K < 1`
holds under those hypotheses. -/
theorem mul_re_no_relative_bound :
    let a : BitVec 32 := 0x3F800800
    let b : BitVec 32 := 0x3F800000
    let c : BitVec 32 := 0x3F800800
    let d : BitVec 32 := 0x3F801000
    (isFinite a = true ∧ isFinite b = true ∧ isFinite c = true ∧ isFinite d = true) ∧
      (NoUnderflow (toReal a * toReal c) ∧ NoUnderflow (toReal b * toReal d) ∧
        NoUnderflow (toReal a * toReal d) ∧ NoUnderflow (toReal b * toReal c)) ∧
      (|toReal a * toReal c| + |toReal b * toReal d| ≤ 2 ^ 127 ∧
        |toReal a * toReal d| + |toReal b * toReal c| ≤ 2 ^ 127) ∧
      toReal (mul rne (a, b) (c, d)).1 = 0 ∧
      toReal a * toReal c - toReal b * toReal d = 1 / 2 ^ 24 := by
  intro a b c d
  have ea : toReal a = 1 + 1 / 2 ^ 12 := by
    rw [toReal_of_units (n := (2 ^ 23 + 2 ^ 11) * 2 ^ 126) (by decide +kernel)]; norm_num
  have eb : toReal b = 1 := by
    rw [toReal_of_units (n := 2 ^ 149) (by decide +kernel)]; norm_num
  have ed : toReal d = 1 + 1 / 2 ^ 11 := by
    rw [toReal_of_units (n := (2 ^ 23 + 2 ^ 12) * 2 ^ 126) (by decide +kernel)]; norm_num
  have ez : toReal (mul rne (a, b) (c, d)).1 = 0 := by
    rw [toReal_of_units (n := 0) (by decide +kernel)]; norm_num
  refine ⟨by decide, ?_, ?_, ez, ?_⟩
  · rw [ea, eb, ed]
    refine ⟨Or.inr ?_, Or.inr ?_, Or.inr ?_, Or.inr ?_⟩ <;> norm_num [abs_of_pos]
  · rw [ea, eb, ed]
    constructor <;> norm_num [abs_of_pos]
  · rw [ea, eb, ed]; norm_num

/-! ## The comparison of magnitudes -/

/-- The magnitude of a binary32 value grows with its biased exponent: the formula of
`Evidentc.Binary32.units` at a smaller exponent field is below the formula at a larger one. -/
theorem units_formula_lt {E1 E2 T1 T2 : ℕ} (hT : T1 < 2 ^ 23) (hE : E1 < E2) :
    (if E1 = 0 then T1 else (2 ^ 23 + T1) * 2 ^ (E1 - 1)) <
      (if E2 = 0 then T2 else (2 ^ 23 + T2) * 2 ^ (E2 - 1)) := by
  rw [if_neg (by omega : E2 ≠ 0)]
  have hp : 2 ^ E1 ≤ 2 ^ (E2 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos : 0 < 2 ^ (E2 - 1) := Nat.two_pow_pos _
  have hle : 2 ^ 23 * 2 ^ (E2 - 1) ≤ (2 ^ 23 + T2) * 2 ^ (E2 - 1) :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  by_cases h1 : E1 = 0
  · rw [if_pos h1]
    have : 2 ^ 23 * 1 ≤ 2 ^ 23 * 2 ^ (E2 - 1) := Nat.mul_le_mul_left _ hpos
    omega
  · rw [if_neg h1]
    have e : 2 ^ E1 = 2 * 2 ^ (E1 - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hq : 0 < 2 ^ (E1 - 1) := Nat.two_pow_pos _
    have h3 : (2 ^ 23 + T1) * 2 ^ (E1 - 1) < 2 ^ 23 * 2 ^ E1 := by
      rw [e]; nlinarith
    have h4 : 2 ^ 23 * 2 ^ E1 ≤ 2 ^ 23 * 2 ^ (E2 - 1) := Nat.mul_le_mul_left _ hp
    omega

theorem magnitude_bits (x : BitVec 32) :
    x.toNat % 2 ^ 31 = expField x * 2 ^ 23 + fracField x ∧ fracField x < 2 ^ 23 := by
  unfold expField fracField
  have := x.isLt
  omega

/-- **`absLe` compares magnitudes.** On bit patterns that are not NaNs (finite or infinite) the
comparison of the magnitude bits is the comparison of the magnitudes in units of `2^-149`
(`Evidentc.Binary32.units`, which gives an infinity the formula of the exponent field 255). -/
theorem absLe_eq_units (x y : BitVec 32) (hx : isNaN x = false) (hy : isNaN y = false) :
    absLe x y = decide (units x ≤ units y) := by
  obtain ⟨ex, hfx⟩ := magnitude_bits x
  obtain ⟨ey, hfy⟩ := magnitude_bits y
  unfold absLe
  rw [hx, hy, ex, ey]
  simp only [Bool.not_false, Bool.true_and, decide_eq_decide]
  unfold units
  rcases Nat.lt_trichotomy (expField x) (expField y) with h | h | h
  · have := units_formula_lt (T2 := fracField y) hfx h
    constructor
    · intro _; omega
    · intro _; nlinarith
  · rw [h]
    by_cases h0 : expField y = 0
    · simp only [h0, if_true]; omega
    · simp only [h0, if_false]
      have hq : 0 < 2 ^ (expField y - 1) := Nat.two_pow_pos _
      constructor
      · intro hle
        exact Nat.mul_le_mul_right _ (by omega)
      · intro hle
        have := Nat.le_of_mul_le_mul_right hle hq
        omega
  · have := units_formula_lt (T2 := fracField x) hfy h
    constructor
    · intro _; nlinarith
    · intro _; omega

/-- **`absLe` is `|x| ≤ |y|` over ℝ**, on finite bit patterns. -/
theorem absLe_iff (x y : BitVec 32) (hx : isFinite x = true) (hy : isFinite y = true) :
    absLe x y = true ↔ |toReal x| ≤ |toReal y| := by
  rw [absLe_eq_units x y (not_isNaN_of_isFinite hx) (not_isNaN_of_isFinite hy), decide_eq_true_iff,
    abs_toReal, abs_toReal,
    div_le_div_iff_of_pos_right (by positivity)]
  exact Nat.cast_le.symm

/-- `absLe` is false when either operand is a NaN, as an IEEE 754 comparison is. -/
theorem absLe_nan (x y : BitVec 32) (h : isNaN x = true ∨ isNaN y = true) : absLe x y = false := by
  unfold absLe
  rcases h with h | h <;> simp [h]

end ComplexPairs
