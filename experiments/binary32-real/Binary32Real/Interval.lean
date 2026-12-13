import Binary32Real.Expr

/-!
# Discharging the range side condition from bounds on the inputs

`Expr.allowed_rel` needs `Expr.Safe ε v`: every intermediate value, with the margins of its
ratio interval `Expr.bounds ε`, stays in the range of the standard model. This file
discharges it for every input `v` in a box (`Expr.InBox`: `lo n ≤ v n ≤ hi n` for every
input name `n` of the expression) by interval arithmetic on positive values: `Expr.ival`
computes an interval `[lo, hi]` with `0 < lo` for the real value of every subexpression
(`lo_a · lo_b` and `hi_a · hi_b` for a product, `lo_a / hi_b` and `hi_a / lo_b` for a
quotient), and `Expr.SafeOn` states the range conditions on these intervals, which are
inequalities between numbers. `Expr.safeOn_spec` proves that `Expr.SafeOn` implies
`Expr.Safe` on the whole box, and `Expr.allowed_error_on` and `Expr.rne_error_on` combine it
with `Expr.allowed_rel` into the error bound. For a concrete model, `Expr.SafeOn` is closed
by `norm_num [Expr.SafeOn, Expr.ival, Expr.bounds, litExact, InRange, rneModel, u]`, with no
lemma about the model (see `Binary32Real.Example.IdealGas`).

Scope: products and quotients of positive inputs and positive literals. Inputs of either
sign, and sums and differences, are not covered; the interval of a product or quotient is
then not given by its endpoints in this order.

Searched before writing (AGENTS.md): mathlib v4.19.0 has interval multiplication
(`NonemptyInterval`, `Interval` in `Mathlib/Algebra/Order/Interval/Basic.lean`), but only for
ordered monoids with monotone multiplication (`MulLeftMono`), which ℝ is not ("this
multiplication does not apply to ℚ or ℝ"), and its division only for ordered commutative
groups; there are no lemmas that bound a real expression by an interval evaluation. The
bounds here are plain pairs, as `Expr.bounds` is.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace Binary32Real

open Evidentc Evidentc.Binary32

/-- An interval for the real value of a positive expression, from intervals `B n` for its
inputs. -/
noncomputable def Expr.ival (B : String → ℝ × ℝ) : Expr → ℝ × ℝ
  | .input n => B n
  | .lit m e => ((m : ℝ) / 10 ^ e, (m : ℝ) / 10 ^ e)
  | .mul a b => ((a.ival B).1 * (b.ival B).1, (a.ival B).2 * (b.ival B).2)
  | .div a b => ((a.ival B).1 / (b.ival B).2, (a.ival B).2 / (b.ival B).1)

/-- Every input of the expression is in its interval: `(B n).1 ≤ v n ≤ (B n).2`. -/
def Expr.InBox (B : String → ℝ × ℝ) (v : String → ℝ) : Expr → Prop
  | .input n => (B n).1 ≤ v n ∧ v n ≤ (B n).2
  | .lit _ _ => True
  | .mul a b => a.InBox B v ∧ b.InBox B v
  | .div a b => a.InBox B v ∧ b.InBox B v

/-- The range side condition on the input intervals `B`: every input interval is positive,
every literal is in range, every product and quotient stays in range over the intervals of
its operands and the ratio intervals `Expr.bounds ε`, and every divisor stays in
`[2^-126, 2^126]`. Each conjunct is an inequality between numbers. -/
def Expr.SafeOn (ε : ErrorModel) (B : String → ℝ × ℝ) : Expr → Prop
  | .input n => 0 < (B n).1
  | .lit m e => InRange ((m : ℝ) / 10 ^ e)
  | .mul a b => a.SafeOn ε B ∧ b.SafeOn ε B ∧
      1 / 2 ^ 126 ≤ (a.ival B).1 * (b.ival B).1 * ((a.bounds ε).1 * (b.bounds ε).1) ∧
      (a.ival B).2 * (b.ival B).2 * ((a.bounds ε).2 * (b.bounds ε).2) < 2 ^ 127
  | .div a b => a.SafeOn ε B ∧ b.SafeOn ε B ∧
      1 / 2 ^ 126 ≤ (a.ival B).1 / (b.ival B).2 * ((a.bounds ε).1 / (b.bounds ε).2) ∧
      (a.ival B).2 / (b.ival B).1 * ((a.bounds ε).2 / (b.bounds ε).1) < 2 ^ 127 ∧
      1 / 2 ^ 126 ≤ (b.ival B).1 * (b.bounds ε).1 ∧ (b.ival B).2 * (b.bounds ε).2 ≤ 2 ^ 126

/-- **The side condition from input intervals.** If `Expr.SafeOn ε B` holds, then for every
`v` in the box, `Expr.Safe ε v` holds and the real value lies in `Expr.ival B`, whose lower
end is positive. -/
theorem Expr.safeOn_spec (ε : ErrorModel) (hε : ε.Valid) (B : String → ℝ × ℝ) (v : String → ℝ)
    (e : Expr) (hs : e.SafeOn ε B) (hv : e.InBox B v) :
    e.Safe ε v ∧ 0 < (e.ival B).1 ∧ (e.ival B).1 ≤ e.evalReal v ∧ e.evalReal v ≤ (e.ival B).2 := by
  induction e with
  | input n =>
    exact ⟨trivial, hs, hv.1, hv.2⟩
  | lit m e =>
    have h0 : 0 < (m : ℝ) / 10 ^ e :=
      lt_of_le_of_ne (by positivity) (Ne.symm hs.ne_zero)
    exact ⟨hs, h0, le_rfl, le_rfl⟩
  | mul a b iha ihb =>
    obtain ⟨hsa, hsb, h1, h2⟩ := hs
    obtain ⟨sa, la0, la, ha⟩ := iha hsa hv.1
    obtain ⟨sb, lb0, lb, hb⟩ := ihb hsb hv.2
    have hLa := a.bounds_pos ε hε
    have hLb := b.bounds_pos ε hε
    have hra : 0 < a.evalReal v := lt_of_lt_of_le la0 la
    have hrb : 0 < b.evalReal v := lt_of_lt_of_le lb0 lb
    have hlo : (a.ival B).1 * (b.ival B).1 ≤ a.evalReal v * b.evalReal v :=
      mul_le_mul la lb lb0.le hra.le
    have hhi : a.evalReal v * b.evalReal v ≤ (a.ival B).2 * (b.ival B).2 :=
      mul_le_mul ha hb hrb.le (le_trans hra.le ha)
    have hL : 0 ≤ (a.bounds ε).1 * (b.bounds ε).1 := by nlinarith
    have hH : 0 ≤ (a.bounds ε).2 * (b.bounds ε).2 := by nlinarith
    refine ⟨⟨sa, sb, ?_, ?_⟩, by simp only [Expr.ival]; positivity, hlo, hhi⟩
    · rw [abs_of_pos (by positivity)]
      exact le_trans h1 (mul_le_mul_of_nonneg_right hlo hL)
    · rw [abs_of_pos (by positivity)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hhi hH) h2
  | div a b iha ihb =>
    obtain ⟨hsa, hsb, h1, h2, h3, h4⟩ := hs
    obtain ⟨sa, la0, la, ha⟩ := iha hsa hv.1
    obtain ⟨sb, lb0, lb, hb⟩ := ihb hsb hv.2
    have hLa := a.bounds_pos ε hε
    have hLb := b.bounds_pos ε hε
    have hra : 0 < a.evalReal v := lt_of_lt_of_le la0 la
    have hrb : 0 < b.evalReal v := lt_of_lt_of_le lb0 lb
    have hlo : (a.ival B).1 / (b.ival B).2 ≤ a.evalReal v / b.evalReal v :=
      div_le_div₀ hra.le la hrb hb
    have hhi : a.evalReal v / b.evalReal v ≤ (a.ival B).2 / (b.ival B).1 :=
      div_le_div₀ (le_trans hra.le ha) ha lb0 lb
    have hHb : 0 < (b.bounds ε).2 := lt_of_lt_of_le hLb.1 hLb.2
    have hL : 0 ≤ (a.bounds ε).1 / (b.bounds ε).2 := div_nonneg hLa.1.le hHb.le
    have hH : 0 ≤ (a.bounds ε).2 / (b.bounds ε).1 :=
      div_nonneg (le_trans hLa.1.le hLa.2) hLb.1.le
    have hub : 0 < (b.ival B).2 := lt_of_lt_of_le hrb hb
    refine ⟨⟨sa, sb, ⟨?_, ?_⟩, ?_, ?_⟩, by simp only [Expr.ival]; positivity, hlo, hhi⟩
    · rw [abs_of_pos (by positivity)]
      exact le_trans h1 (mul_le_mul_of_nonneg_right hlo hL)
    · rw [abs_of_pos (by positivity)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hhi hH) h2
    · rw [abs_of_pos hrb]
      exact le_trans h3 (mul_le_mul_of_nonneg_right lb hLb.1.le)
    · rw [abs_of_pos hrb]
      exact le_trans (mul_le_mul_of_nonneg_right hb (le_trans hLb.1.le hLb.2)) h4

/-- **The error bound of a positive expression over an input box.** If the arithmetic `A`
meets the error model `ε` and `Expr.SafeOn ε B` holds, then on every finite input whose real
values are in the box, every result that the expression may return is finite, the real
reading `r` is positive, and `|z - r| ≤ max (H - 1) (1 - L) · r` with `[L, H] = Expr.bounds ε`. -/
theorem Expr.allowed_error_on (A : AllowedOps) (ε : ErrorModel) (hA : A.Within ε)
    (hε : ε.Valid) (B : String → ℝ × ℝ) (e : Expr) (hs : e.SafeOn ε B)
    (σ : String → BitVec 32) (hσ : ∀ n, isFinite (σ n) = true)
    (hin : e.InBox B (fun n => toReal (σ n))) {z : BitVec 32} (hz : e.Allowed A σ z) :
    isFinite z = true ∧ 0 < e.evalReal (fun n => toReal (σ n)) ∧
      |toReal z - e.evalReal (fun n => toReal (σ n))| ≤
        max ((e.bounds ε).2 - 1) (1 - (e.bounds ε).1) * e.evalReal (fun n => toReal (σ n)) := by
  obtain ⟨hsafe, hl0, hl, -⟩ := e.safeOn_spec ε hε B _ hs hin
  obtain ⟨hf, ρ, hρ1, hρ2, hv⟩ := Expr.allowed_rel A ε hA hε σ hσ hz hsafe
  have hr : 0 < e.evalReal (fun n => toReal (σ n)) := lt_of_lt_of_le hl0 hl
  refine ⟨hf, hr, ?_⟩
  rw [hv]
  have := abs_sub_le_of_ratio (r := e.evalReal (fun n => toReal (σ n))) hρ1 hρ2
  rwa [abs_of_pos hr] at this

/-- **The same for binary32 with round-to-nearest-even**: the f32 reading in
`Binary32.rne` is finite and within `max (H - 1) (1 - L)` relative of the real reading, with
`[L, H] = Expr.bounds rneModel`. -/
theorem Expr.rne_error_on (B : String → ℝ × ℝ) (e : Expr) (hs : e.SafeOn rneModel B)
    (σ : String → BitVec 32) (hσ : ∀ n, isFinite (σ n) = true)
    (hin : e.InBox B (fun n => toReal (σ n))) :
    isFinite (e.evalF32 Binary32.rne σ) = true ∧ 0 < e.evalReal (fun n => toReal (σ n)) ∧
      |toReal (e.evalF32 Binary32.rne σ) - e.evalReal (fun n => toReal (σ n))| ≤
        max ((e.bounds rneModel).2 - 1) (1 - (e.bounds rneModel).1) *
          e.evalReal (fun n => toReal (σ n)) :=
  e.allowed_error_on rneAllowed rneModel rneAllowed_within rneModel_valid B hs σ hσ hin
    (e.allowed_rne σ)

end Binary32Real
