import DeriveRayleigh.Binary32Real
import DeriveRayleigh.Emit

/-!
# Error bounds for f32 expressions, composed from per-operation error models

An f32 expression (`FExpr`: inputs, decimal literals, `*`, `/` and squaring) is evaluated
over an *allowed-results* semantics: each operation occurrence may return any result in a
set that an arithmetic allows (`AllowedOps`, `FExpr.Allowed`). Binary32 with
round-to-nearest-even allows exactly one result (`rneAllowed`); WGSL allows several (see
below). An error model (`ErrorModel`) bounds the relative error of each operation over
the range of the standard model (`Binary32Real.InRange`): `AllowedOps.Within`.

`FExpr.bounds` composes the per-operation bounds into an interval `[L, H]` for the ratio of
the computed value to the real value of the expression: a product multiplies the
intervals and widens them by `1 ± ε`, a quotient divides them. `FExpr.Safe` is the side
condition that keeps every intermediate value in range, with the interval's margins.
`FExpr.allowed_rel` proves that under these conditions every allowed result `z` is finite
and `z = r · ρ` with `L ≤ ρ ≤ H`, where `r` is the real reading `FExpr.evalReal`. This is a
graded analysis in the sense of Numerical Fuzz (Kellison and Hsu): the grade of a term is
its interval, and the grade of a composite is computed from those of its parts. mathlib
v4.19.0 has no graded monad (grep for `GradedMonad` and `graded monad`), so the grade is a
plain function on the syntax tree (`FExpr.bounds`) and the soundness theorem an induction
on the derivation of a result.

What is general: the rule for every `FExpr` tree and every error model, and the instances
for binary32 round-to-nearest-even (`rneAllowed_within`, from the standard model in
`DeriveRayleigh.Binary32Real`). What is specific to the sky model: the domain
`1 ≤ x ≤ 10^6` (nm) and the proofs that it keeps every intermediate value in range
(`sky_safe`), and the numeric bounds.

## WGSL

WGSL (W3C CRD, 28 November 2026) does not fix f32 rounding. `wgslAllowed` over-approximates
what it permits, for values in the normal range:
* `x * y` is the exact product rounded up or down (§ 15.7.2, § 15.7.4.1). Both neighbours of
  a normal `t` in `[2^k, 2^(k+1))` are within `2^(k-23) ≤ 2^-23 · |t| = 2u · |t|` of it, so the
  set `|z - t| ≤ 2u · |t|` contains every result WGSL allows;
* `x / y` is within 2.5 ULP of the exact quotient for `|y|` in `[2^-126, 2^126]`
  (§ 15.7.4.1). The ULP of a normal `t` is at most `2^-23 · |t|`, so the set
  `|z - t| ≤ 5u · |t|` contains every allowed result;
* a decimal literal is converted to AbstractFloat (binary64) and then to f32, each step
  rounded up or down (§ 3.5.2, § 15.7.6): within `2^-52` and `2u` relative, so within
  `2u + 2^-51` in all. An integer literal below `2^24` is a value of both types and is kept.
That WGSL's results lie in these sets is assumed (claim `wgsl_error_model`), not proven:
nothing here formalizes WGSL's ULP or its rounding directions. Reassociation and fusion
(§ 15.7.5) and flushed subnormals are not modelled. § 15.7.5 lets an implementation reorder
`*` and `/` (for example `(a*b)/c` to `(a/c)*b`), which this set does not cover; the bound
assumes the expression is evaluated in the order written (claim `wgsl_f32_ast_semantics_scope`).
There is no addition to fuse, and every value on the domain is normal.
-/

namespace DeriveRayleigh

open Evidentc Evidentc.Binary32 Binary32Real

/-! ## Allowed results -/

/-- The results an arithmetic allows for each operation: `lit m e z` (the decimal `m / 10^e`
converts to `z`), `mul x y z`, `div x y z`. -/
structure AllowedOps where
  lit : ℕ → ℕ → BitVec 32 → Prop
  mul : BitVec 32 → BitVec 32 → BitVec 32 → Prop
  div : BitVec 32 → BitVec 32 → BitVec 32 → Prop

/-- `z` is a result that the expression may return on input `x` when each operation
occurrence returns any result that `A` allows. The two operands of `square a` are evaluated
separately, as the generated code `(a) * (a)` does. -/
inductive FExpr.Allowed (A : AllowedOps) (x : BitVec 32) : FExpr → BitVec 32 → Prop
  | input (n : String) : FExpr.Allowed A x (.input n) x
  | lit (m e : ℕ) (z : BitVec 32) : A.lit m e z → FExpr.Allowed A x (.lit m e) z
  | mul (a b : FExpr) (ya yb z : BitVec 32) : FExpr.Allowed A x a ya → FExpr.Allowed A x b yb →
      A.mul ya yb z → FExpr.Allowed A x (.mul a b) z
  | div (a b : FExpr) (ya yb z : BitVec 32) : FExpr.Allowed A x a ya → FExpr.Allowed A x b yb →
      A.div ya yb z → FExpr.Allowed A x (.div a b) z
  | square (a : FExpr) (ya yb z : BitVec 32) : FExpr.Allowed A x a ya → FExpr.Allowed A x a yb →
      A.mul ya yb z → FExpr.Allowed A x (.square a) z

/-- Binary32 with round-to-nearest-even: one result per operation. -/
def rneAllowed : AllowedOps where
  lit m e z := z = Binary32.ofDecimal m e
  mul x y z := z = Binary32.mul x y
  div x y z := z = Binary32.div x y

/-- The f32 reading in `Binary32.rne` is a result that `rneAllowed` allows. -/
theorem FExpr.allowed_rne (x : BitVec 32) (e : FExpr) :
    e.Allowed rneAllowed x (e.evalF32 Binary32.rne x) := by
  induction e with
  | input n => exact .input n
  | lit m e => exact .lit m e _ rfl
  | mul a b iha ihb => exact .mul a b _ _ _ iha ihb rfl
  | div a b iha ihb => exact .div a b _ _ _ iha ihb rfl
  | square a iha => exact .square a _ _ _ iha iha rfl

/-! ## Error models -/

/-- Relative error bounds per operation. -/
structure ErrorModel where
  lit : ℝ
  mul : ℝ
  div : ℝ

/-- The decimal `m / 10^e` is an integer in `[1, 2^24)`, which binary32 represents. -/
def litExact (m e : ℕ) : Bool := m % 10 ^ e == 0 && 10 ^ e ≤ m && m < 2 ^ 24 * 10 ^ e

theorem litExact_spec {m e : ℕ} (h : litExact m e = true) :
    10 ^ e ∣ m ∧ 10 ^ e ≤ m ∧ m < 2 ^ 24 * 10 ^ e := by
  simp only [litExact, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨Nat.dvd_of_mod_eq_zero h.1.1, h.1.2, h.2⟩

/-- The arithmetic `A` meets the error model `ε` in the range of the standard model: an
exact integer literal is kept, any other literal, product and quotient is within relative
error `ε.lit`, `ε.mul`, `ε.div`, and the result is finite. A quotient is constrained only
for a divisor of magnitude in `[2^-126, 2^126]`, as WGSL's division (§ 15.7.4.1). -/
structure AllowedOps.Within (A : AllowedOps) (ε : ErrorModel) : Prop where
  lit_exact : ∀ (m e : ℕ) (z : BitVec 32), litExact m e = true → A.lit m e z →
    isFinite z = true ∧ toReal z = (m : ℝ) / 10 ^ e
  lit : ∀ (m e : ℕ) (z : BitVec 32), InRange ((m : ℝ) / 10 ^ e) → A.lit m e z →
    isFinite z = true ∧ ∃ δ : ℝ, |δ| ≤ ε.lit ∧ toReal z = (m : ℝ) / 10 ^ e * (1 + δ)
  mul : ∀ x y z : BitVec 32, isFinite x = true → isFinite y = true → InRange (toReal x * toReal y) →
    A.mul x y z → isFinite z = true ∧ ∃ δ : ℝ, |δ| ≤ ε.mul ∧ toReal z = toReal x * toReal y * (1 + δ)
  div : ∀ x y z : BitVec 32, isFinite x = true → isFinite y = true → InRange (toReal x / toReal y) →
    1 / 2 ^ 126 ≤ |toReal y| → |toReal y| ≤ 2 ^ 126 →
    A.div x y z → isFinite z = true ∧ ∃ δ : ℝ, |δ| ≤ ε.div ∧ toReal z = toReal x / toReal y * (1 + δ)

/-- Round-to-nearest-even: every operation within `u = 2^-24`. -/
noncomputable def rneModel : ErrorModel := ⟨u, u, u⟩

/-- **The standard model for every operation of `FExpr`**: binary32 with
round-to-nearest-even meets `rneModel`. -/
theorem rneAllowed_within : rneAllowed.Within rneModel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m e z h hz
    obtain ⟨h1, h2, h3⟩ := litExact_spec h
    obtain ⟨hf, -, hv⟩ := ofDecimal_exact m e h1 h2 h3
    subst hz; exact ⟨hf, hv⟩
  · intro m e z h hz
    obtain ⟨hf, -, hv⟩ := ofDecimal_rel m e h
    subst hz; exact ⟨hf, hv⟩
  · intro x y z hx hy h hz
    obtain ⟨hf, -, hv⟩ := mul_rel x y hx hy h
    subst hz; exact ⟨hf, hv⟩
  · intro x y z hx hy h _ _ hz
    obtain ⟨hf, -, hv⟩ := div_rel x y hx hy h
    subst hz; exact ⟨hf, hv⟩

/-! ## Composition -/

/-- The interval `[L, H]` for the ratio of the computed value to the real value. -/
noncomputable def FExpr.bounds (ε : ErrorModel) : FExpr → ℝ × ℝ
  | .input _ => (1, 1)
  | .lit m e => if litExact m e then (1, 1) else (1 - ε.lit, 1 + ε.lit)
  | .mul a b => ((a.bounds ε).1 * (b.bounds ε).1 * (1 - ε.mul),
      (a.bounds ε).2 * (b.bounds ε).2 * (1 + ε.mul))
  | .div a b => ((a.bounds ε).1 / (b.bounds ε).2 * (1 - ε.div),
      (a.bounds ε).2 / (b.bounds ε).1 * (1 + ε.div))
  | .square a => ((a.bounds ε).1 * (a.bounds ε).1 * (1 - ε.mul),
      (a.bounds ε).2 * (a.bounds ε).2 * (1 + ε.mul))

/-- The error model has each bound in `[0, 1)`. -/
def ErrorModel.Valid (ε : ErrorModel) : Prop :=
  0 ≤ ε.lit ∧ ε.lit < 1 ∧ 0 ≤ ε.mul ∧ ε.mul < 1 ∧ 0 ≤ ε.div ∧ ε.div < 1

theorem FExpr.bounds_pos (ε : ErrorModel) (hε : ε.Valid) (e : FExpr) :
    0 < (e.bounds ε).1 ∧ (e.bounds ε).1 ≤ (e.bounds ε).2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hε
  induction e with
  | input _ => simp [FExpr.bounds]
  | lit m e =>
    unfold FExpr.bounds
    split
    · simp
    · exact ⟨by simp; linarith, by simp; linarith⟩
  | mul a b iha ihb =>
    simp only [FExpr.bounds]
    have : 0 < 1 - ε.mul := by linarith
    obtain ⟨ha0, ha1⟩ := iha; obtain ⟨hb0, hb1⟩ := ihb
    refine ⟨by positivity, ?_⟩
    have hab : (a.bounds ε).1 * (b.bounds ε).1 ≤ (a.bounds ε).2 * (b.bounds ε).2 :=
      mul_le_mul ha1 hb1 hb0.le (ha0.le.trans ha1)
    exact mul_le_mul hab (by linarith) (by linarith) (by nlinarith)
  | div a b iha ihb =>
    simp only [FExpr.bounds]
    have : 0 < 1 - ε.div := by linarith
    obtain ⟨ha0, ha1⟩ := iha; obtain ⟨hb0, hb1⟩ := ihb
    have hb2 : 0 < (b.bounds ε).2 := lt_of_lt_of_le hb0 hb1
    refine ⟨by positivity, ?_⟩
    have hab : (a.bounds ε).1 / (b.bounds ε).2 ≤ (a.bounds ε).2 / (b.bounds ε).1 :=
      div_le_div₀ (ha0.le.trans ha1) ha1 hb0 hb1
    exact mul_le_mul hab (by linarith) (by linarith)
      (div_nonneg (ha0.le.trans ha1) hb0.le)
  | square a iha =>
    simp only [FExpr.bounds]
    have : 0 < 1 - ε.mul := by linarith
    obtain ⟨ha0, ha1⟩ := iha
    refine ⟨by positivity, ?_⟩
    have hab : (a.bounds ε).1 * (a.bounds ε).1 ≤ (a.bounds ε).2 * (a.bounds ε).2 :=
      mul_le_mul ha1 ha1 ha0.le (ha0.le.trans ha1)
    exact mul_le_mul hab (by linarith) (by linarith) (by nlinarith)

/-- `r · ρ` is in the range of the standard model for every `ρ` in `[l, h]`. -/
def RangeMargin (r l h : ℝ) : Prop := 1 / 2 ^ 126 ≤ |r| * l ∧ |r| * h < 2 ^ 127

theorem RangeMargin.inRange {r l h ρ : ℝ} (hm : RangeMargin r l h) (h1 : l ≤ ρ) (h2 : ρ ≤ h)
    (hl : 0 < l) : InRange (r * ρ) := by
  have hρ : 0 < ρ := lt_of_lt_of_le hl h1
  unfold InRange
  rw [abs_mul, abs_of_pos hρ]
  constructor
  · exact le_trans hm.1 (mul_le_mul_of_nonneg_left h1 (abs_nonneg r))
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 (abs_nonneg r)) hm.2

/-- The side condition of `FExpr.allowed_rel` on the real input `v`: every literal is in
range, and every product and quotient stays in range for every ratio its operands may have;
a divisor stays in `[2^-126, 2^126]` in magnitude. -/
def FExpr.Safe (ε : ErrorModel) (v : ℝ) : FExpr → Prop
  | .input _ => True
  | .lit m e => InRange ((m : ℝ) / 10 ^ e)
  | .mul a b => a.Safe ε v ∧ b.Safe ε v ∧
      RangeMargin (a.evalReal v * b.evalReal v) ((a.bounds ε).1 * (b.bounds ε).1)
        ((a.bounds ε).2 * (b.bounds ε).2)
  | .div a b => a.Safe ε v ∧ b.Safe ε v ∧
      RangeMargin (a.evalReal v / b.evalReal v) ((a.bounds ε).1 / (b.bounds ε).2)
        ((a.bounds ε).2 / (b.bounds ε).1) ∧
      1 / 2 ^ 126 ≤ |b.evalReal v| * (b.bounds ε).1 ∧ |b.evalReal v| * (b.bounds ε).2 ≤ 2 ^ 126
  | .square a => a.Safe ε v ∧
      RangeMargin (a.evalReal v * a.evalReal v) ((a.bounds ε).1 * (a.bounds ε).1)
        ((a.bounds ε).2 * (a.bounds ε).2)

/-- **Error propagation for f32 expressions.** If the arithmetic `A` meets the error model
`ε`, the input `x` is finite and the side condition holds on its real value, every result
`z` that the expression may return is finite and equals the real reading times a ratio `ρ`
in `FExpr.bounds`. -/
theorem FExpr.allowed_rel (A : AllowedOps) (ε : ErrorModel) (hA : A.Within ε) (hε : ε.Valid)
    (x : BitVec 32) (hx : isFinite x = true) {e : FExpr} {z : BitVec 32}
    (h : e.Allowed A x z) : e.Safe ε (toReal x) →
    isFinite z = true ∧ ∃ ρ : ℝ, (e.bounds ε).1 ≤ ρ ∧ ρ ≤ (e.bounds ε).2 ∧
      toReal z = e.evalReal (toReal x) * ρ := by
  have hε' := hε
  obtain ⟨_, hl1, _, hm1, _, hd1⟩ := hε'
  induction h with
  | input n =>
    intro _
    exact ⟨hx, 1, by simp [FExpr.bounds], by simp [FExpr.bounds], by simp [FExpr.evalReal]⟩
  | lit m e z hz =>
    intro hs
    by_cases hex : litExact m e = true
    · obtain ⟨hf, hv⟩ := hA.lit_exact m e z hex hz
      exact ⟨hf, 1, by simp [FExpr.bounds, hex], by simp [FExpr.bounds, hex],
        by simp [FExpr.evalReal, hv]⟩
    · obtain ⟨hf, δ, hδ, hv⟩ := hA.lit m e z hs hz
      rw [abs_le] at hδ
      refine ⟨hf, 1 + δ, ?_, ?_, by simp [FExpr.evalReal, hv]⟩
      · simp only [FExpr.bounds, hex]; simp; linarith
      · simp only [FExpr.bounds, hex]; simp; linarith
  | mul a b ya yb z _ _ hz iha ihb =>
    intro hs
    obtain ⟨hsa, hsb, hm⟩ := hs
    obtain ⟨hfa, ρa, ha1, ha2, hva⟩ := iha hsa
    obtain ⟨hfb, ρb, hb1, hb2, hvb⟩ := ihb hsb
    have hLa := (a.bounds_pos ε hε).1
    have hLb := (b.bounds_pos ε hε).1
    have hlo : (a.bounds ε).1 * (b.bounds ε).1 ≤ ρa * ρb :=
      mul_le_mul ha1 hb1 hLb.le (by linarith)
    have hhi : ρa * ρb ≤ (a.bounds ε).2 * (b.bounds ε).2 :=
      mul_le_mul ha2 hb2 (by linarith) (by linarith)
    have hρ : InRange (toReal ya * toReal yb) := by
      rw [hva, hvb, show a.evalReal (toReal x) * ρa * (b.evalReal (toReal x) * ρb) =
        (a.evalReal (toReal x) * b.evalReal (toReal x)) * (ρa * ρb) by ring]
      exact hm.inRange hlo hhi (by positivity)
    obtain ⟨hf, δ, hδ, hv⟩ := hA.mul ya yb z hfa hfb hρ hz
    rw [abs_le] at hδ
    refine ⟨hf, ρa * ρb * (1 + δ), ?_, ?_, ?_⟩
    · exact mul_le_mul hlo (by linarith) (by linarith) (by nlinarith)
    · exact mul_le_mul hhi (by linarith) (by linarith) (by nlinarith)
    · rw [hv, hva, hvb]; simp only [FExpr.evalReal]; ring
  | div a b ya yb z _ _ hz iha ihb =>
    intro hs
    obtain ⟨hsa, hsb, hm, hd1', hd2'⟩ := hs
    obtain ⟨hfa, ρa, ha1, ha2, hva⟩ := iha hsa
    obtain ⟨hfb, ρb, hb1, hb2, hvb⟩ := ihb hsb
    have hLa := (a.bounds_pos ε hε).1
    have hLb := (b.bounds_pos ε hε).1
    have hρb : 0 < ρb := by linarith
    have hlo : (a.bounds ε).1 / (b.bounds ε).2 ≤ ρa / ρb :=
      div_le_div₀ (by linarith) ha1 hρb hb2
    have hhi : ρa / ρb ≤ (a.bounds ε).2 / (b.bounds ε).1 :=
      div_le_div₀ (by linarith) ha2 hLb hb1
    have hlo0 : 0 < (a.bounds ε).1 / (b.bounds ε).2 := by
      have : 0 < (b.bounds ε).2 := by linarith
      positivity
    have hρ : InRange (toReal ya / toReal yb) := by
      rw [hva, hvb, show a.evalReal (toReal x) * ρa / (b.evalReal (toReal x) * ρb) =
        (a.evalReal (toReal x) / b.evalReal (toReal x)) * (ρa / ρb) by ring]
      exact hm.inRange hlo hhi hlo0
    have hyb : |toReal yb| = |b.evalReal (toReal x)| * ρb := by
      rw [hvb, abs_mul, abs_of_pos hρb]
    have hyb1 : 1 / 2 ^ 126 ≤ |toReal yb| := by
      rw [hyb]; exact le_trans hd1' (mul_le_mul_of_nonneg_left hb1 (abs_nonneg _))
    have hyb2 : |toReal yb| ≤ 2 ^ 126 := by
      rw [hyb]; exact le_trans (mul_le_mul_of_nonneg_left hb2 (abs_nonneg _)) hd2'
    obtain ⟨hf, δ, hδ, hv⟩ := hA.div ya yb z hfa hfb hρ hyb1 hyb2 hz
    rw [abs_le] at hδ
    refine ⟨hf, ρa / ρb * (1 + δ), ?_, ?_, ?_⟩
    · exact mul_le_mul hlo (by linarith) (by linarith) (le_trans hlo0.le hlo)
    · exact mul_le_mul hhi (by linarith) (by linarith) (le_trans hlo0.le (le_trans hlo hhi))
    · rw [hv, hva, hvb]; simp only [FExpr.evalReal]; ring
  | square a ya yb z _ _ hz iha ihb =>
    intro hs
    obtain ⟨hsa, hm⟩ := hs
    obtain ⟨hfa, ρa, ha1, ha2, hva⟩ := iha hsa
    obtain ⟨hfb, ρb, hb1, hb2, hvb⟩ := ihb hsa
    have hLa := (a.bounds_pos ε hε).1
    have hlo : (a.bounds ε).1 * (a.bounds ε).1 ≤ ρa * ρb :=
      mul_le_mul ha1 hb1 hLa.le (by linarith)
    have hhi : ρa * ρb ≤ (a.bounds ε).2 * (a.bounds ε).2 :=
      mul_le_mul ha2 hb2 (by linarith) (by linarith)
    have hρ : InRange (toReal ya * toReal yb) := by
      rw [hva, hvb, show a.evalReal (toReal x) * ρa * (a.evalReal (toReal x) * ρb) =
        (a.evalReal (toReal x) * a.evalReal (toReal x)) * (ρa * ρb) by ring]
      exact hm.inRange hlo hhi (by positivity)
    obtain ⟨hf, δ, hδ, hv⟩ := hA.mul ya yb z hfa hfb hρ hz
    rw [abs_le] at hδ
    refine ⟨hf, ρa * ρb * (1 + δ), ?_, ?_, ?_⟩
    · exact mul_le_mul hlo (by linarith) (by linarith) (by nlinarith)
    · exact mul_le_mul hhi (by linarith) (by linarith) (by nlinarith)
    · rw [hv, hva, hvb]; simp only [FExpr.evalReal]; ring

/-- The relative error that the bounds `[L, H]` give: `max (H - 1) (1 - L)`. -/
theorem abs_sub_le_of_ratio {r ρ L H : ℝ} (h1 : L ≤ ρ) (h2 : ρ ≤ H) :
    |r * ρ - r| ≤ max (H - 1) (1 - L) * |r| := by
  rw [show r * ρ - r = r * (ρ - 1) by ring, abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg r)
  rw [abs_le]
  constructor
  · have := le_max_right (H - 1) (1 - L); linarith
  · have := le_max_left (H - 1) (1 - L); linarith

/-! ## The sky model -/

/-- `λ` in µm: `wavelength_nm / 1000.0`. -/
def skyUm : FExpr := .div (.input "wavelength_nm") (.lit 10000 1)

theorem skyFinite_eq : skyFinite = .div (.lit 124062 8) (.square (.square skyUm)) := rfl

theorem litExact_1000 : litExact 10000 1 = true := by decide

theorem litExact_k : litExact 124062 8 = false := by decide

/-- Every intermediate ratio interval of the sky expression is within `[1/2, 2]`. -/
def SkyBounds (ε : ErrorModel) : Prop :=
  ∀ e ∈ [skyUm, .square skyUm, .square (.square skyUm), .lit 124062 8],
    1 / 2 ≤ (FExpr.bounds ε e).1 ∧ (FExpr.bounds ε e).2 ≤ 2

theorem margin_of {r l h A B : ℝ} (hr1 : A ≤ |r|) (hr2 : |r| ≤ B) (hl : 1 / 4 ≤ l)
    (hh : h ≤ 4) (hA : 4 / 2 ^ 126 ≤ A) (hB : 4 * B < 2 ^ 127) : RangeMargin r l h := by
  constructor
  · calc (1 : ℝ) / 2 ^ 126 = 4 / 2 ^ 126 * (1 / 4) := by ring
      _ ≤ |r| * l := mul_le_mul (le_trans hA hr1) hl (by norm_num) (abs_nonneg r)
  · calc |r| * h ≤ |r| * 4 := mul_le_mul_of_nonneg_left hh (abs_nonneg r)
      _ ≤ B * 4 := mul_le_mul_of_nonneg_right hr2 (by norm_num)
      _ < 2 ^ 127 := by linarith

theorem inRange_of_pos {c : ℝ} (h1 : 1 / 2 ^ 126 ≤ c) (h2 : c < 2 ^ 127) : InRange c := by
  have : 0 < c := lt_of_lt_of_le (by positivity) h1
  unfold InRange; rw [abs_of_pos this]; exact ⟨h1, h2⟩

theorem skyUm_evalReal (v : ℝ) : skyUm.evalReal v = v / 1000 := by
  simp [skyUm, FExpr.evalReal]; norm_num

/-- Products and quotients of ratios in `[1/2, 2]`. -/
theorem quarter_mul {a b c d : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) (hc : c ≤ 2) (hd : d ≤ 2)
    (hbd : b ≤ d) : 1 / 4 ≤ a * b ∧ c * d ≤ 4 := by
  constructor <;> nlinarith

theorem quarter_div {a b c d : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) (hc : c ≤ 2) (hd : d ≤ 2)
    (hbd : b ≤ d) : 1 / 4 ≤ a / d ∧ c / b ≤ 4 := by
  have hb0 : 0 < b := by linarith
  have hd0 : 0 < d := by linarith
  constructor
  · rw [le_div_iff₀ hd0]; nlinarith
  · rw [div_le_iff₀ hb0]; nlinarith

/-- The side condition holds for the sky expression on `1 ≤ v ≤ 10^6` (nm), for every valid
error model whose intermediate intervals are within `[1/2, 2]`. -/
theorem sky_safe (ε : ErrorModel) (hε : ε.Valid) (hb : SkyBounds ε) (v : ℝ) (h1 : 1 ≤ v)
    (h2 : v ≤ 10 ^ 6) : skyFinite.Safe ε v := by
  obtain ⟨hu1, hu2⟩ := hb skyUm (by simp)
  obtain ⟨hs1, hs2⟩ := hb (.square skyUm) (by simp)
  obtain ⟨hq1, hq2⟩ := hb (.square (.square skyUm)) (by simp)
  obtain ⟨hk1, hk2⟩ := hb (.lit 124062 8) (by simp)
  have hu := (skyUm.bounds_pos ε hε).2
  have hs := ((FExpr.square skyUm).bounds_pos ε hε).2
  have hq := ((FExpr.square (.square skyUm)).bounds_pos ε hε).2
  have hum := skyUm_evalReal v
  set w := v / 1000 with hw
  have hw1 : 1 / 1000 ≤ w := by rw [hw]; linarith
  have hw2 : w ≤ 1000 := by rw [hw]; linarith
  have hw0 : 0 < w := by linarith
  have hsq1 : 1 / 10 ^ 6 ≤ w * w := by nlinarith
  have hsq2 : w * w ≤ 10 ^ 6 := by nlinarith
  have hq4a : 1 / 10 ^ 12 ≤ w * w * (w * w) := by nlinarith
  have hq4b : w * w * (w * w) ≤ 10 ^ 12 := by nlinarith
  have hq0 : 0 < w * w * (w * w) := by positivity
  have hkq1 : 124062 / 10 ^ 8 / 10 ^ 12 ≤ 124062 / 10 ^ 8 / (w * w * (w * w)) :=
    div_le_div_of_nonneg_left (by norm_num) hq0 hq4b
  have hkq2 : 124062 / 10 ^ 8 / (w * w * (w * w)) ≤ 124062 / 10 ^ 8 * 10 ^ 12 := by
    rw [div_le_iff₀ hq0]; nlinarith
  rw [skyFinite_eq]
  simp only [FExpr.Safe, FExpr.evalReal, hum]
  have hk0 : (0 : ℝ) < (124062 : ℕ) / 10 ^ 8 := by positivity
  refine ⟨inRange_of_pos (by norm_num) (by norm_num), ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · -- the side condition of `skyUm`
    simp only [skyUm, FExpr.Safe, FExpr.evalReal, FExpr.bounds, litExact_1000, if_true]
    refine ⟨trivial, inRange_of_pos (by norm_num) (by norm_num), ?_, ?_, ?_⟩
    · norm_num
      rw [← hw]
      exact margin_of (A := 1 / 1000) (B := 1000) (by rw [abs_of_pos hw0]; exact hw1)
        (by rw [abs_of_pos hw0]; exact hw2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · norm_num
    · norm_num
  · have := quarter_mul hu1 hu1 hu2 hu2 hu
    exact margin_of (A := 1 / 10 ^ 6) (B := 10 ^ 6) (by rw [abs_of_pos (by positivity)]; exact hsq1)
      (by rw [abs_of_pos (by positivity)]; exact hsq2) this.1 this.2 (by norm_num) (by norm_num)
  · have := quarter_mul hs1 hs1 hs2 hs2 hs
    exact margin_of (A := 1 / 10 ^ 12) (B := 10 ^ 12) (by rw [abs_of_pos (by positivity)]; exact hq4a)
      (by rw [abs_of_pos (by positivity)]; exact hq4b) this.1 this.2 (by norm_num) (by norm_num)
  · have := quarter_div hk1 hq1 hk2 hq2 hq
    push_cast
    exact margin_of (A := 124062 / 10 ^ 8 / 10 ^ 12) (B := 124062 / 10 ^ 8 * 10 ^ 12)
      (by rw [abs_of_pos (by positivity)]; exact hkq1)
      (by rw [abs_of_pos (by positivity)]; exact hkq2) this.1 this.2 (by norm_num) (by norm_num)
  · rw [abs_of_pos hq0]
    calc (1 : ℝ) / 2 ^ 126 ≤ 1 / 10 ^ 12 * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul hq4a hq1 (by norm_num) hq0.le
  · rw [abs_of_pos hq0]
    calc _ ≤ (10 : ℝ) ^ 12 * 2 := mul_le_mul hq4b hq2 (by linarith) (by norm_num)
      _ ≤ 2 ^ 126 := by norm_num

theorem sky_evalReal_pos (v : ℝ) (h1 : 1 ≤ v) : 0 < skyFinite.evalReal v := by
  rw [skyFinite_eq]
  simp only [FExpr.evalReal, skyUm_evalReal]
  have : 0 < v / 1000 := by linarith
  positivity

/-- **The relative error of the sky expression under any error model** that keeps the
intermediate intervals within `[1/2, 2]`: on finite inputs `1 ≤ x ≤ 10^6` (nm), every allowed
result is finite and within `max (H - 1) (1 - L)` relative of the derived formula `k / λ^4`
(`λ = x / 1000`, `k = 0.00124062`), where `[L, H]` is `FExpr.bounds` of the expression. -/
theorem sky_allowed_error (A : AllowedOps) (ε : ErrorModel) (hA : A.Within ε) (hε : ε.Valid)
    (hb : SkyBounds ε) (x : BitVec 32) (hx : isFinite x = true) (h1 : 1 ≤ toReal x)
    (h2 : toReal x ≤ 10 ^ 6) (z : BitVec 32) (hz : skyFinite.Allowed A x z) :
    isFinite z = true ∧ |toReal z - skySolution.value.eval (skyEnv (toReal x))| ≤
      max ((skyFinite.bounds ε).2 - 1) (1 - (skyFinite.bounds ε).1) *
        skySolution.value.eval (skyEnv (toReal x)) := by
  obtain ⟨hf, ρ, hρ1, hρ2, hv⟩ :=
    FExpr.allowed_rel A ε hA hε x hx hz (sky_safe ε hε hb _ h1 h2)
  refine ⟨hf, ?_⟩
  rw [hv, ← sky_lower_real]
  have := abs_sub_le_of_ratio (r := skyFinite.evalReal (toReal x)) hρ1 hρ2
  rwa [abs_of_pos (sky_evalReal_pos _ h1)] at this

/-! ### Binary32 with round-to-nearest-even -/

theorem rneModel_valid : rneModel.Valid := by
  have := u_pos; have := u_lt
  unfold ErrorModel.Valid rneModel; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith

theorem sky_bounds_rne :
    skyFinite.bounds rneModel = ((1 - u) ^ 2 / (1 + u) ^ 7, (1 + u) ^ 2 / (1 - u) ^ 7) := by
  have := u_pos; have := u_lt
  have h1 : 1 - u ≠ 0 := by linarith
  have h2 : 1 + u ≠ 0 := by linarith
  rw [skyFinite_eq]
  simp only [FExpr.bounds, skyUm, litExact_1000, litExact_k, rneModel, if_true,
    Bool.false_eq_true, if_false, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

theorem skyBounds_rne : SkyBounds rneModel := by
  intro e he
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    simp only [FExpr.bounds, skyUm, litExact_1000, litExact_k, rneModel, if_true,
      Bool.false_eq_true, if_false] <;> unfold u <;> norm_num

/-- The relative error bound `(1 + u)^2 / (1 - u)^7 - 1` is below `9.0000026 · u`, and so
below `5.37 · 10^-7`. -/
theorem sky_rne_bound_lt :
    (1 + u) ^ 2 / (1 - u) ^ 7 - 1 < 90000026 / 10 ^ 7 * u ∧
      (1 + u) ^ 2 / (1 - u) ^ 7 - 1 < 537 / 10 ^ 9 := by
  unfold u; constructor <;> norm_num

/-- **Claim `bounded_numeric_error`.** On every finite binary32 input `x` with
`1 ≤ x ≤ 10^6` (the wavelength in nm, so `λ` from 1 nm to 1 mm), the f32 expression read in
binary32 with round-to-nearest-even (the IR's semantics, `sky_ir_eval`) returns a finite
value whose relative error against the derived formula `k / λ^4`, with `λ = x / 1000` and
`k = 0.00124062`, is at most `(1 + u)^2 / (1 - u)^7 - 1` (`u = 2^-24`; below `5.37 · 10^-7`
by `sky_rne_bound_lt`). The input is taken as exact: the bound is against the formula at
the real value of the f32 input. -/
theorem sky_f32_error (x : BitVec 32) (hx : isFinite x = true) (h1 : 1 ≤ toReal x)
    (h2 : toReal x ≤ 10 ^ 6) :
    isFinite (skyFinite.evalF32 Binary32.rne x) = true ∧
      |toReal (skyFinite.evalF32 Binary32.rne x) - skySolution.value.eval (skyEnv (toReal x))| ≤
        ((1 + u) ^ 2 / (1 - u) ^ 7 - 1) * skySolution.value.eval (skyEnv (toReal x)) := by
  obtain ⟨hf, he⟩ := sky_allowed_error rneAllowed rneModel rneAllowed_within rneModel_valid
    skyBounds_rne x hx h1 h2 _ (FExpr.allowed_rne x skyFinite)
  refine ⟨hf, ?_⟩
  rw [sky_bounds_rne] at he
  have hmax : max ((1 + u) ^ 2 / (1 - u) ^ 7 - 1) (1 - (1 - u) ^ 2 / (1 + u) ^ 7) =
      (1 + u) ^ 2 / (1 - u) ^ 7 - 1 := by
    apply max_eq_left; unfold u; norm_num
  simpa only [hmax] using he

/-! ### WGSL -/

/-- The error model of WGSL f32 arithmetic on normal values (see the module documentation):
literals within `2u + 2^-51`, `*` within `2u`, `/` within `5u` (2.5 ULP). -/
noncomputable def wgslModel : ErrorModel := ⟨2 * u + 1 / 2 ^ 51, 2 * u, 5 * u⟩

/-- An over-approximation of the results that WGSL allows for f32 literals, `*` and `/` on
normal values (see the module documentation); outside the range it allows anything. That
WGSL's results lie in these sets is assumed (claim `wgsl_error_model`). -/
def wgslAllowed : AllowedOps where
  lit m e z := (litExact m e = true → isFinite z = true ∧ toReal z = (m : ℝ) / 10 ^ e) ∧
    (InRange ((m : ℝ) / 10 ^ e) → isFinite z = true ∧
      |toReal z - (m : ℝ) / 10 ^ e| ≤ (2 * u + 1 / 2 ^ 51) * |(m : ℝ) / 10 ^ e|)
  mul x y z := isFinite x = true → isFinite y = true → InRange (toReal x * toReal y) →
    isFinite z = true ∧ |toReal z - toReal x * toReal y| ≤ 2 * u * |toReal x * toReal y|
  div x y z := isFinite x = true → isFinite y = true → InRange (toReal x / toReal y) →
    1 / 2 ^ 126 ≤ |toReal y| → |toReal y| ≤ 2 ^ 126 →
    isFinite z = true ∧ |toReal z - toReal x / toReal y| ≤ 5 * u * |toReal x / toReal y|

theorem rel_of_abs {z t c : ℝ} (ht : t ≠ 0) (h : |z - t| ≤ c * |t|) :
    ∃ δ : ℝ, |δ| ≤ c ∧ z = t * (1 + δ) := by
  refine ⟨(z - t) / t, ?_, by field_simp⟩
  rw [abs_div, div_le_iff₀ (abs_pos.2 ht)]; exact h

theorem wgslAllowed_within : wgslAllowed.Within wgslModel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m e z h hz; exact hz.1 h
  · intro m e z h hz
    obtain ⟨hf, hv⟩ := hz.2 h
    exact ⟨hf, rel_of_abs h.ne_zero hv⟩
  · intro x y z hx hy h hz
    obtain ⟨hf, hv⟩ := hz hx hy h
    exact ⟨hf, rel_of_abs h.ne_zero hv⟩
  · intro x y z hx hy h h1 h2 hz
    obtain ⟨hf, hv⟩ := hz hx hy h h1 h2
    exact ⟨hf, rel_of_abs h.ne_zero hv⟩

theorem wgslModel_valid : wgslModel.Valid := by
  have := u_pos; have := u_lt
  unfold ErrorModel.Valid wgslModel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> norm_num <;> linarith

theorem skyBounds_wgsl : SkyBounds wgslModel := by
  intro e he
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    simp only [FExpr.bounds, skyUm, litExact_1000, litExact_k, wgslModel, if_true,
      Bool.false_eq_true, if_false] <;> unfold u <;> norm_num

/-- The relative error of the sky expression under the WGSL error model is below
`33.0001 · u` (it is `(1 + 2u + 2^-51)(1 + 5u) / ((1 - 5u)^4 (1 - 2u)^3) - 1`). -/
theorem sky_wgsl_bound_le :
    max ((skyFinite.bounds wgslModel).2 - 1) (1 - (skyFinite.bounds wgslModel).1) ≤
      330001 / 10000 * u := by
  rw [skyFinite_eq]
  simp only [FExpr.bounds, skyUm, litExact_1000, litExact_k, wgslModel, if_true,
    Bool.false_eq_true, if_false]
  unfold u
  rw [max_le_iff]
  constructor <;> norm_num

/-- **Claim `wgsl_numeric_error_bound`.** On finite inputs `1 ≤ x ≤ 10^6` (nm), every result
that the WGSL error model allows for the sky expression (each operation occurrence choosing
independently) is finite and within `33.0001 · u` relative of the derived formula. -/
theorem sky_wgsl_error (x : BitVec 32) (hx : isFinite x = true) (h1 : 1 ≤ toReal x)
    (h2 : toReal x ≤ 10 ^ 6) (z : BitVec 32) (hz : skyFinite.Allowed wgslAllowed x z) :
    isFinite z = true ∧ |toReal z - skySolution.value.eval (skyEnv (toReal x))| ≤
      330001 / 10000 * u * skySolution.value.eval (skyEnv (toReal x)) := by
  obtain ⟨hf, he⟩ := sky_allowed_error wgslAllowed wgslModel wgslAllowed_within wgslModel_valid
    skyBounds_wgsl x hx h1 h2 z hz
  refine ⟨hf, le_trans he (mul_le_mul_of_nonneg_right sky_wgsl_bound_le ?_)⟩
  rw [← sky_lower_real]; exact (sky_evalReal_pos _ h1).le

/-- **Claim `cpu_gpu_agreement`.** On finite inputs `1 ≤ x ≤ 10^6` (nm), every result that
the WGSL error model allows for the sky expression is within `43 · u` (about
`2.56 · 10^-6`) relative of the binary32 round-to-nearest-even result, which the Rust code
computes (claim `rust_f32_is_ieee_binary32`, assumed). -/
theorem sky_cpu_gpu (x : BitVec 32) (hx : isFinite x = true) (h1 : 1 ≤ toReal x)
    (h2 : toReal x ≤ 10 ^ 6) (z : BitVec 32) (hz : skyFinite.Allowed wgslAllowed x z) :
    |toReal z - toReal (skyFinite.evalF32 Binary32.rne x)| ≤
      43 * u * |toReal (skyFinite.evalF32 Binary32.rne x)| := by
  obtain ⟨-, hg⟩ := sky_wgsl_error x hx h1 h2 z hz
  obtain ⟨-, hc⟩ := sky_f32_error x hx h1 h2
  have hEr := (sky_rne_bound_lt).1
  have hv : 0 < skySolution.value.eval (skyEnv (toReal x)) := by
    rw [← sky_lower_real]; exact sky_evalReal_pos _ h1
  set v := skySolution.value.eval (skyEnv (toReal x))
  set c := toReal (skyFinite.evalF32 Binary32.rne x)
  have hc2 : |c - v| ≤ 90000026 / 10 ^ 7 * u * v :=
    le_trans hc (mul_le_mul_of_nonneg_right hEr.le hv.le)
  have := u_pos; have := u_lt
  have hc' : (1 - 90000026 / 10 ^ 7 * u) * v ≤ |c| := by
    have := abs_sub_abs_le_abs_sub v c
    rw [abs_sub_comm, abs_of_pos hv] at this
    nlinarith
  calc |toReal z - c| ≤ |toReal z - v| + |c - v| := by
        rw [show toReal z - c = (toReal z - v) - (c - v) by ring]; exact abs_sub _ _
    _ ≤ 330001 / 10000 * u * v + 90000026 / 10 ^ 7 * u * v := add_le_add hg hc2
    _ ≤ 43 * u * ((1 - 90000026 / 10 ^ 7 * u) * v) := by
        have key : 0 ≤ 43 - 330001 / 10000 - 90000026 / 10 ^ 7 - 43 * (90000026 / 10 ^ 7) * u := by
          linarith
        nlinarith [mul_nonneg (mul_nonneg u_pos.le hv.le) key]
    _ ≤ 43 * u * |c| := by
        apply mul_le_mul_of_nonneg_left hc'; positivity

end DeriveRayleigh
