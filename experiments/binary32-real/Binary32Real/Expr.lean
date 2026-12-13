import Binary32Real.Basic

/-!
# Error bounds for f32 expressions, composed from per-operation error models

An f32 expression (`Expr`: named inputs, decimal literals, `*` and `/`) is evaluated over an
*allowed-results* semantics: each operation occurrence may return any result in a set that
an arithmetic allows (`AllowedOps`, `Expr.Allowed`). Binary32 with round-to-nearest-even
allows exactly one result (`rneAllowed`, `Expr.allowed_rne`); an arithmetic with looser
rounding, such as WGSL's, allows several. An error model (`ErrorModel`) bounds the relative
error of each operation over the range of the standard model (`InRange`):
`AllowedOps.Within`.

`Expr.bounds` composes the per-operation bounds into an interval `[L, H]` for the ratio of
the computed value to the real value of the expression: a product multiplies the intervals
and widens them by `1 ± ε`, a quotient divides them. `Expr.Safe` is the side condition that
keeps every intermediate value in range, with the interval's margins. `Expr.allowed_rel`
proves that under these conditions every allowed result `z` is finite and `z = r · ρ` with
`L ≤ ρ ≤ H`, where `r` is the real reading `Expr.evalReal`. `Binary32Real.Interval`
discharges `Expr.Safe` from bounds on the inputs, with no lemma specific to the expression.

This is a graded analysis in the sense of Numerical Fuzz (Kellison and Hsu): the grade of a
term is its interval, and the grade of a composite is computed from those of its parts.
mathlib v4.19.0 has no graded monad (grep for `GradedMonad` and `graded monad`), so the grade
is a plain function on the syntax tree (`Expr.bounds`) and the soundness theorem an induction
on the derivation of a result.

## Scope

* Operations: `*`, `/` and decimal literals. A square `a * a` is `.mul a a`; its two operands
  are evaluated separately, as generated code `(a) * (a)` does. `+` and `-` have
  standard-model lemmas (`add_rel`, `sub_rel`, `add_err`, `sub_err`), but they are not
  composed here: `x - y`, or `x + y` with operands of different signs, may cancel, so no
  relative interval for the result follows from intervals for the operands.
* Range: every intermediate result must be a normal value below `2^127` (`InRange`). The
  per-operation lemmas of `Binary32Real.Full` also cover the top binade `[2^127, 2^128 -
  2^103)` and subnormal results (with an absolute error term of at most `2^-150`), but the
  composition does not use them: a subnormal intermediate result has no relative bound, so
  composing it needs an absolute error term that later operations scale, which this
  interval analysis does not track.
* Inputs are taken as exact: the bound is against the real reading at the real values of
  the f32 inputs.
* Shared subexpressions: generated code can compute a subexpression `d` once, as a
  declaration `let n = d`, and read `n` at every use. `Expr.AllowedLet` is the semantics of
  `let n = d; e`, where `d` returns one allowed result that every read of `n` sees.
  `Expr.AllowedLet.subst` proves that each such result is a result of the inlined expression
  `e.subst n d`, in which each occurrence of `d` chooses independently, so every bound
  proven for the inlined expression holds for the shared one. Over a binary32 interface,
  which is a function of its operands, the two have the same value (`Expr.evalF32_subst`).
  `Expr.substDecls` inlines a list of declarations, each reading the earlier ones, as an IR
  program's (`Binary32Real.Ir`).
  The bound of the inlined expression does not use that every use sees one rounding, which
  can lose precision (in `d / d` the shared rounding cancels). When every use multiplies, as
  in a power of `d`, it appears to lose nothing; that is an observation, not a theorem here.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace Binary32Real

open Evidentc Evidentc.Binary32

/-- An f32 expression over named inputs. -/
inductive Expr where
  | input (name : String)
  /-- The decimal `m / 10 ^ e`. -/
  | lit (m e : ℕ)
  | mul (a b : Expr)
  | div (a b : Expr)
  deriving Repr, DecidableEq

/-- The real reading of the expression, without rounding, on real inputs `v`. -/
noncomputable def Expr.evalReal (v : String → ℝ) : Expr → ℝ
  | .input n => v n
  | .lit m e => (m : ℝ) / 10 ^ e
  | .mul a b => a.evalReal v * b.evalReal v
  | .div a b => a.evalReal v / b.evalReal v

/-- The f32 reading of the expression over a binary32 interface `ops`, on inputs `σ`. -/
def Expr.evalF32 {F : Type} (ops : Binary32Ops F) (σ : String → F) : Expr → F
  | .input n => σ n
  | .lit m e => ops.ofDecimal m e
  | .mul a b => ops.mul (a.evalF32 ops σ) (b.evalF32 ops σ)
  | .div a b => ops.div (a.evalF32 ops σ) (b.evalF32 ops σ)

/-! ## Allowed results -/

/-- The results an arithmetic allows for each operation: `lit m e z` (the decimal `m / 10^e`
converts to `z`), `mul x y z`, `div x y z`. -/
structure AllowedOps where
  lit : ℕ → ℕ → BitVec 32 → Prop
  mul : BitVec 32 → BitVec 32 → BitVec 32 → Prop
  div : BitVec 32 → BitVec 32 → BitVec 32 → Prop

/-- `z` is a result that the expression may return on inputs `σ` when each operation
occurrence returns any result that `A` allows. -/
inductive Expr.Allowed (A : AllowedOps) (σ : String → BitVec 32) : Expr → BitVec 32 → Prop
  | input (n : String) : Expr.Allowed A σ (.input n) (σ n)
  | lit (m e : ℕ) (z : BitVec 32) : A.lit m e z → Expr.Allowed A σ (.lit m e) z
  | mul (a b : Expr) (ya yb z : BitVec 32) : Expr.Allowed A σ a ya → Expr.Allowed A σ b yb →
      A.mul ya yb z → Expr.Allowed A σ (.mul a b) z
  | div (a b : Expr) (ya yb z : BitVec 32) : Expr.Allowed A σ a ya → Expr.Allowed A σ b yb →
      A.div ya yb z → Expr.Allowed A σ (.div a b) z

/-- Binary32 with round-to-nearest-even: one result per operation. -/
def rneAllowed : AllowedOps where
  lit m e z := z = Binary32.ofDecimal m e
  mul x y z := z = Binary32.mul x y
  div x y z := z = Binary32.div x y

/-- The f32 reading in `Binary32.rne` is a result that `rneAllowed` allows. -/
theorem Expr.allowed_rne (σ : String → BitVec 32) (e : Expr) :
    e.Allowed rneAllowed σ (e.evalF32 Binary32.rne σ) := by
  induction e with
  | input n => exact .input n
  | lit m e => exact .lit m e _ rfl
  | mul a b iha ihb => exact .mul a b _ _ _ iha ihb rfl
  | div a b iha ihb => exact .div a b _ _ _ iha ihb rfl

/-! ## Shared subexpressions -/

/-- `e.subst n d` is `e` with every input named `n` replaced by `d`: the inlining of the
declaration `let n = d` into `e`. -/
def Expr.subst : Expr → String → Expr → Expr
  | .input m, n, d => if m = n then d else .input m
  | .lit m k, _, _ => .lit m k
  | .mul a b, n, d => .mul (a.subst n d) (b.subst n d)
  | .div a b, n, d => .div (a.subst n d) (b.subst n d)

/-- `z` is a result that `let n = d; e` may return on inputs `σ`: `d` is evaluated once, to
one result `y` that `A` allows, and `e` reads `y` at every use of `n`. -/
def Expr.AllowedLet (A : AllowedOps) (σ : String → BitVec 32) (n : String) (d e : Expr)
    (z : BitVec 32) : Prop :=
  ∃ y, d.Allowed A σ y ∧ e.Allowed A (Function.update σ n y) z

/-- Inlining keeps a result: if `d` may return `y` and `e` may return `z` when `n` is `y`,
then `e.subst n d` may return `z`, each occurrence of `d` choosing `y`. -/
theorem Expr.allowed_subst (A : AllowedOps) (σ : String → BitVec 32) (n : String) (d : Expr)
    {y : BitVec 32} (hd : d.Allowed A σ y) {e : Expr} {z : BitVec 32}
    (he : e.Allowed A (Function.update σ n y) z) : (e.subst n d).Allowed A σ z := by
  induction he with
  | input m =>
    by_cases hm : m = n
    · subst hm
      simp only [Expr.subst, if_true, Function.update_self]
      exact hd
    · simp only [Expr.subst, hm, if_false, ne_eq, not_false_eq_true, Function.update_of_ne]
      exact .input m
  | lit m k z hz => exact .lit m k z hz
  | mul a b ya yb z _ _ hz iha ihb => exact .mul _ _ ya yb z iha ihb hz
  | div a b ya yb z _ _ hz iha ihb => exact .div _ _ ya yb z iha ihb hz

/-- **The results of a shared subexpression are results of its inlining**: every result of
`let n = d; e` is a result of `e.subst n d`, so a bound on the results of the inlined
expression bounds those of the shared one. -/
theorem Expr.AllowedLet.subst {A : AllowedOps} {σ : String → BitVec 32} {n : String}
    {d e : Expr} {z : BitVec 32} (h : Expr.AllowedLet A σ n d e z) :
    (e.subst n d).Allowed A σ z := by
  obtain ⟨y, hd, he⟩ := h
  exact Expr.allowed_subst A σ n d hd he

/-- Over a binary32 interface, inlining does not change the value: computing `d` once and
at each use give the same result. -/
theorem Expr.evalF32_subst {F : Type} (ops : Binary32Ops F) (σ : String → F) (n : String)
    (d e : Expr) :
    (e.subst n d).evalF32 ops σ = e.evalF32 ops (Function.update σ n (d.evalF32 ops σ)) := by
  induction e with
  | input m =>
    by_cases hm : m = n
    · subst hm; simp [Expr.subst, Expr.evalF32]
    · simp [Expr.subst, Expr.evalF32, hm]
  | lit m k => rfl
  | mul a b iha ihb => simp only [Expr.subst, Expr.evalF32, iha, ihb]
  | div a b iha ihb => simp only [Expr.subst, Expr.evalF32, iha, ihb]

/-- Over ℝ, inlining does not change the value. -/
theorem Expr.evalReal_subst (v : String → ℝ) (n : String) (d e : Expr) :
    (e.subst n d).evalReal v = e.evalReal (Function.update v n (d.evalReal v)) := by
  induction e with
  | input m =>
    by_cases hm : m = n
    · subst hm; simp [Expr.subst, Expr.evalReal]
    · simp [Expr.subst, Expr.evalReal, hm]
  | lit m k => rfl
  | mul a b iha ihb => simp only [Expr.subst, Expr.evalReal, iha, ihb]
  | div a b iha ihb => simp only [Expr.subst, Expr.evalReal, iha, ihb]

/-- `ds.substDecls e` is `e` with the declarations `ds` inlined, `ds` in order, each
initializer reading the earlier declarations: `let n₁ = d₁; …; let nₖ = dₖ; e`. The later
declarations are inlined first, so the initializers they bring in are inlined by the earlier
ones. -/
def Expr.substDecls : List (String × Expr) → Expr → Expr
  | [], e => e
  | (n, d) :: ds, e => (Expr.substDecls ds e).subst n d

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

/-- **The standard model for every operation of `Expr`**: binary32 with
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

/-- A relative bound from an absolute one: `|z - t| ≤ c · |t|` with `t ≠ 0` gives
`z = t · (1 + δ)` with `|δ| ≤ c`. For arithmetics described by such bounds (as WGSL's). -/
theorem rel_of_abs {z t c : ℝ} (ht : t ≠ 0) (h : |z - t| ≤ c * |t|) :
    ∃ δ : ℝ, |δ| ≤ c ∧ z = t * (1 + δ) := by
  refine ⟨(z - t) / t, ?_, by field_simp; try ring⟩
  rw [abs_div, div_le_iff₀ (abs_pos.2 ht)]; exact h

/-! ## Composition -/

/-- The interval `[L, H]` for the ratio of the computed value to the real value. -/
noncomputable def Expr.bounds (ε : ErrorModel) : Expr → ℝ × ℝ
  | .input _ => (1, 1)
  | .lit m e => if litExact m e then (1, 1) else (1 - ε.lit, 1 + ε.lit)
  | .mul a b => ((a.bounds ε).1 * (b.bounds ε).1 * (1 - ε.mul),
      (a.bounds ε).2 * (b.bounds ε).2 * (1 + ε.mul))
  | .div a b => ((a.bounds ε).1 / (b.bounds ε).2 * (1 - ε.div),
      (a.bounds ε).2 / (b.bounds ε).1 * (1 + ε.div))

/-- The error model has each bound in `[0, 1)`. -/
def ErrorModel.Valid (ε : ErrorModel) : Prop :=
  0 ≤ ε.lit ∧ ε.lit < 1 ∧ 0 ≤ ε.mul ∧ ε.mul < 1 ∧ 0 ≤ ε.div ∧ ε.div < 1

theorem rneModel_valid : rneModel.Valid := by
  have := u_pos; have := u_lt
  unfold ErrorModel.Valid rneModel; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith

theorem Expr.bounds_pos (ε : ErrorModel) (hε : ε.Valid) (e : Expr) :
    0 < (e.bounds ε).1 ∧ (e.bounds ε).1 ≤ (e.bounds ε).2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hε
  induction e with
  | input _ => simp [Expr.bounds]
  | lit m e =>
    unfold Expr.bounds
    split
    · simp
    · exact ⟨by simp; linarith, by simp; linarith⟩
  | mul a b iha ihb =>
    simp only [Expr.bounds]
    have : 0 < 1 - ε.mul := by linarith
    obtain ⟨ha0, ha1⟩ := iha; obtain ⟨hb0, hb1⟩ := ihb
    refine ⟨by positivity, ?_⟩
    have hab : (a.bounds ε).1 * (b.bounds ε).1 ≤ (a.bounds ε).2 * (b.bounds ε).2 :=
      mul_le_mul ha1 hb1 hb0.le (ha0.le.trans ha1)
    exact mul_le_mul hab (by linarith) (by linarith) (by nlinarith)
  | div a b iha ihb =>
    simp only [Expr.bounds]
    have : 0 < 1 - ε.div := by linarith
    obtain ⟨ha0, ha1⟩ := iha; obtain ⟨hb0, hb1⟩ := ihb
    have hb2 : 0 < (b.bounds ε).2 := lt_of_lt_of_le hb0 hb1
    refine ⟨by positivity, ?_⟩
    have hab : (a.bounds ε).1 / (b.bounds ε).2 ≤ (a.bounds ε).2 / (b.bounds ε).1 :=
      div_le_div₀ (ha0.le.trans ha1) ha1 hb0 hb1
    exact mul_le_mul hab (by linarith) (by linarith)
      (div_nonneg (ha0.le.trans ha1) hb0.le)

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

/-- The side condition of `Expr.allowed_rel` on the real inputs `v`: every literal is in
range, and every product and quotient stays in range for every ratio its operands may have;
a divisor stays in `[2^-126, 2^126]` in magnitude. -/
def Expr.Safe (ε : ErrorModel) (v : String → ℝ) : Expr → Prop
  | .input _ => True
  | .lit m e => InRange ((m : ℝ) / 10 ^ e)
  | .mul a b => a.Safe ε v ∧ b.Safe ε v ∧
      RangeMargin (a.evalReal v * b.evalReal v) ((a.bounds ε).1 * (b.bounds ε).1)
        ((a.bounds ε).2 * (b.bounds ε).2)
  | .div a b => a.Safe ε v ∧ b.Safe ε v ∧
      RangeMargin (a.evalReal v / b.evalReal v) ((a.bounds ε).1 / (b.bounds ε).2)
        ((a.bounds ε).2 / (b.bounds ε).1) ∧
      1 / 2 ^ 126 ≤ |b.evalReal v| * (b.bounds ε).1 ∧ |b.evalReal v| * (b.bounds ε).2 ≤ 2 ^ 126

/-- **Error propagation for f32 expressions.** If the arithmetic `A` meets the error model
`ε`, every input is finite and the side condition holds on their real values, every result
`z` that the expression may return is finite and equals the real reading times a ratio `ρ`
in `Expr.bounds`. -/
theorem Expr.allowed_rel (A : AllowedOps) (ε : ErrorModel) (hA : A.Within ε) (hε : ε.Valid)
    (σ : String → BitVec 32) (hσ : ∀ n, isFinite (σ n) = true) {e : Expr} {z : BitVec 32}
    (h : e.Allowed A σ z) : e.Safe ε (fun n => toReal (σ n)) →
    isFinite z = true ∧ ∃ ρ : ℝ, (e.bounds ε).1 ≤ ρ ∧ ρ ≤ (e.bounds ε).2 ∧
      toReal z = e.evalReal (fun n => toReal (σ n)) * ρ := by
  have hε' := hε
  obtain ⟨_, hl1, _, hm1, _, hd1⟩ := hε'
  set v : String → ℝ := fun n => toReal (σ n) with hv
  induction h with
  | input n =>
    intro _
    exact ⟨hσ n, 1, by simp [Expr.bounds], by simp [Expr.bounds], by simp [Expr.evalReal, hv]⟩
  | lit m e z hz =>
    intro hs
    by_cases hex : litExact m e = true
    · obtain ⟨hf, hval⟩ := hA.lit_exact m e z hex hz
      exact ⟨hf, 1, by simp [Expr.bounds, hex], by simp [Expr.bounds, hex],
        by simp [Expr.evalReal, hval]⟩
    · obtain ⟨hf, δ, hδ, hval⟩ := hA.lit m e z hs hz
      rw [abs_le] at hδ
      refine ⟨hf, 1 + δ, ?_, ?_, by simp [Expr.evalReal, hval]⟩
      · simp only [Expr.bounds, hex]; simp; linarith
      · simp only [Expr.bounds, hex]; simp; linarith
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
      rw [hva, hvb, show a.evalReal v * ρa * (b.evalReal v * ρb) =
        (a.evalReal v * b.evalReal v) * (ρa * ρb) by ring]
      exact hm.inRange hlo hhi (by positivity)
    obtain ⟨hf, δ, hδ, hval⟩ := hA.mul ya yb z hfa hfb hρ hz
    rw [abs_le] at hδ
    refine ⟨hf, ρa * ρb * (1 + δ), ?_, ?_, ?_⟩
    · exact mul_le_mul hlo (by linarith) (by linarith) (by nlinarith)
    · exact mul_le_mul hhi (by linarith) (by linarith) (by nlinarith)
    · rw [hval, hva, hvb]; simp only [Expr.evalReal]; ring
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
      rw [hva, hvb, show a.evalReal v * ρa / (b.evalReal v * ρb) =
        (a.evalReal v / b.evalReal v) * (ρa / ρb) by ring]
      exact hm.inRange hlo hhi hlo0
    have hyb : |toReal yb| = |b.evalReal v| * ρb := by
      rw [hvb, abs_mul, abs_of_pos hρb]
    have hyb1 : 1 / 2 ^ 126 ≤ |toReal yb| := by
      rw [hyb]; exact le_trans hd1' (mul_le_mul_of_nonneg_left hb1 (abs_nonneg _))
    have hyb2 : |toReal yb| ≤ 2 ^ 126 := by
      rw [hyb]; exact le_trans (mul_le_mul_of_nonneg_left hb2 (abs_nonneg _)) hd2'
    obtain ⟨hf, δ, hδ, hval⟩ := hA.div ya yb z hfa hfb hρ hyb1 hyb2 hz
    rw [abs_le] at hδ
    refine ⟨hf, ρa / ρb * (1 + δ), ?_, ?_, ?_⟩
    · exact mul_le_mul hlo (by linarith) (by linarith) (le_trans hlo0.le hlo)
    · exact mul_le_mul hhi (by linarith) (by linarith) (le_trans hlo0.le (le_trans hlo hhi))
    · rw [hval, hva, hvb]; simp only [Expr.evalReal]; ring

/-- The relative error that the bounds `[L, H]` give: `max (H - 1) (1 - L)`. -/
theorem abs_sub_le_of_ratio {r ρ L H : ℝ} (h1 : L ≤ ρ) (h2 : ρ ≤ H) :
    |r * ρ - r| ≤ max (H - 1) (1 - L) * |r| := by
  rw [show r * ρ - r = r * (ρ - 1) by ring, abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg r)
  rw [abs_le]
  constructor
  · have := le_max_right (H - 1) (1 - L); linarith
  · have := le_max_left (H - 1) (1 - L); linarith

end Binary32Real
