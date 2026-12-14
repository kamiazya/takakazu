import Binary32Real.Full
import Binary32Real.Ir
import Evidentc.Ir.F32DivRecip

/-!
# Division by a constant as multiplication by its rounded reciprocal, over ℝ

The rewrite `Evidentc.Ir.F32Program.rewriteDivRecip` (shared library, Lean core only) replaces
`x / c`, for a literal `c` with `2^-126 ≤ c < 2^126`, by `x * r` with `r = rne(1/c)`
(`Evidentc.Binary32.recip`), and proves that in round-to-nearest-even the rewritten program
computes each replaced division as `x * rne(1/c)` (`F32Program.rewriteDivRecip_eval`). This
file states what that changes in the error, with `q = x / c` the exact quotient of the binary32
values and `u = 2^-24`:

* `recip_rel`: for `2^-126 ≤ |c| ≤ 2^126`, `rne(1/c)` is finite and `1/c · (1 + δ)`,
  `|δ| ≤ u`;
* `mul_recip_rel`: for finite `x` and such `c`, if `2^-126 ≤ |q| < 2^127` (the range of
  `div_rel`, where `x / c` itself is `q · (1 + δ)` with `|δ| ≤ u`), then `x * rne(1/c)` is
  finite and `q · (1 + δ)` with `|δ| ≤ 2u + u^2`. The product `x · r` may fall just below
  `2^-126`; its absolute error there, at most `2^-150`, is at most `u · |q|`;
* `mul_recip_err`: for finite `x` (zero included) and such `c`, if `|q| · (1 + u)` is below the
  overflow threshold `2^128 − 2^103`, then `x * rne(1/c)` is finite and
  `|x * rne(1/c) − q| ≤ (2u + u^2) · |q| + 2^-150`: subnormal and zero results included;
* `mul_recip_sub_div`: on the range of `mul_recip_rel`,
  `|x * rne(1/c) − rne(x / c)| ≤ (3u + u^2) · |q|`, by the triangle inequality.

`2u + u^2` is the product of the two relative errors; it is a bound on the relative error, not
in units in the last place, and it is not claimed to be the least such bound. For `c = 1000` a
relative error of more than `u` occurs (`Example.perMille_rewritten_exceeds_u`), so the bound
`u` of the division does not hold for the rewritten program.

For whole expressions, `recipAllowed` lets each division `x / y` return either `rne(x / y)` or
`rne(x · rne(1/y))`, and `recipAllowed_within` proves that it meets the error model
`recipModel` (`u` for literals and products, `2u + u^2` for quotients), so `Expr.allowed_rel`
and `Expr.allowed_error_on` compose a bound that holds both for the original program and for
the rewritten one. `Expr.ofIr_divRecip_allowed` proves that the value of the IR expression with
its divisions replaced is a result that `recipAllowed` allows of the translation of the
original expression, and `rewriteDivRecip_allowed` the same for the rewritten program of one
`f32` parameter, without declarations. `rewriteDivRecip_allowed_decls` covers programs with
any parameters whose declarations and result translate: the rewritten program's value is a
result that `recipAllowed` allows of the translated result with the translated declarations
inlined (`Expr.substDecls`). A model whose error budget was proven with `rneModel` therefore recomputes it with `recipModel` to cover the rewrite.

Searched before writing (AGENTS.md): mathlib v4.19.0 has no floating point reciprocal or
error bound of `x · fl(1/c)` (grep for `reciprocal` in `Mathlib/Data/FP`, `recip`, `roundoff`);
the per-operation lemmas are this package's (`div_rel`, `mul_err`).
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace Binary32Real

open Evidentc Evidentc.Binary32

/-- The literal `1.0` is exactly `1`. -/
theorem one_exact : isFinite (ofDecimal 1 0) = true ∧ toReal (ofDecimal 1 0) = 1 := by
  obtain ⟨hf, -, hv⟩ := ofDecimal_exact 1 0 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hf, by rw [hv]; norm_num⟩

/-- **The rounded reciprocal**: for a finite `c` with `2^-126 ≤ |c| ≤ 2^126`,
`Binary32.recip c` is finite and equal to `1/c · (1 + δ)` with `|δ| ≤ u`. -/
theorem recip_rel (c : BitVec 32) (hc : isFinite c = true) (hc1 : 1 / 2 ^ 126 ≤ |toReal c|)
    (hc2 : |toReal c| ≤ 2 ^ 126) :
    isFinite (recip c) = true ∧ ∃ δ : ℝ, |δ| ≤ u ∧ toReal (recip c) = 1 / toReal c * (1 + δ) := by
  obtain ⟨h1f, h1v⟩ := one_exact
  have hc0 : 0 < |toReal c| := lt_of_lt_of_le (by positivity) hc1
  have hr : InRange (toReal (ofDecimal 1 0) / toReal c) := by
    rw [h1v, InRange, abs_div, abs_one]
    constructor
    · exact one_div_le_one_div_of_le hc0 hc2
    · calc 1 / |toReal c| ≤ 1 / (1 / 2 ^ 126) := one_div_le_one_div_of_le (by positivity) hc1
        _ < 2 ^ 127 := by norm_num
  obtain ⟨hf, -, δ, hδ, hv⟩ := div_rel _ c h1f hc hr
  refine ⟨hf, δ, hδ, ?_⟩
  unfold recip
  rw [hv, h1v]

/-- The relative error of two roundings: `|δ₁ + δ₂ + δ₁δ₂| ≤ 2u + u^2`. -/
theorem abs_two_le {δ₁ δ₂ : ℝ} (h₁ : |δ₁| ≤ u) (h₂ : |δ₂| ≤ u) :
    |δ₁ + δ₂ + δ₁ * δ₂| ≤ 2 * u + u ^ 2 := by
  have hm : |δ₁ * δ₂| ≤ u ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul h₁ h₂ (abs_nonneg _) u_pos.le
  calc |δ₁ + δ₂ + δ₁ * δ₂| ≤ |δ₁ + δ₂| + |δ₁ * δ₂| := abs_add_le _ _
    _ ≤ |δ₁| + |δ₂| + |δ₁ * δ₂| := by gcongr; exact abs_add_le _ _
    _ ≤ 2 * u + u ^ 2 := by linarith

/-- The product `x · rne(1/c)` is the quotient times `1 + δ₁`, `|δ₁| ≤ u`, and is below
`|q| · (1 + u)` in magnitude. -/
theorem mul_recip_exact (x c : BitVec 32) (hc : isFinite c = true)
    (hc1 : 1 / 2 ^ 126 ≤ |toReal c|) (hc2 : |toReal c| ≤ 2 ^ 126) :
    isFinite (recip c) = true ∧ ∃ δ₁ : ℝ, |δ₁| ≤ u ∧
      toReal x * toReal (recip c) = toReal x / toReal c * (1 + δ₁) ∧
      |toReal x * toReal (recip c)| ≤ |toReal x / toReal c| * (1 + u) := by
  obtain ⟨hrf, δ₁, hδ₁, hr⟩ := recip_rel c hc hc1 hc2
  have ht : toReal x * toReal (recip c) = toReal x / toReal c * (1 + δ₁) := by rw [hr]; ring
  refine ⟨hrf, δ₁, hδ₁, ht, ?_⟩
  rw [ht, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc |1 + δ₁| ≤ |(1 : ℝ)| + |δ₁| := abs_add_le _ _
    _ ≤ 1 + u := by rw [abs_one]; linarith

/-- `2^127 · (1 + u)` is below the overflow threshold `2^128 − 2^103`. -/
theorem top_lt_overflow : 2 ^ 127 * (1 + u) < overflowThreshold := by
  unfold overflowThreshold u; norm_num

/-- **Division by a constant as multiplication by its rounded reciprocal, over the whole
finite range**: for finite `x` and finite `c` with `2^-126 ≤ |c| ≤ 2^126`, if the quotient
`q = x / c` has `|q| · (1 + u)` below the overflow threshold, `x * rne(1/c)` is finite and
`|x * rne(1/c) − q| ≤ (2u + u^2) · |q| + 2^-150`. -/
theorem mul_recip_err (x c : BitVec 32) (hx : isFinite x = true) (hc : isFinite c = true)
    (hc1 : 1 / 2 ^ 126 ≤ |toReal c|) (hc2 : |toReal c| ≤ 2 ^ 126)
    (h : |toReal x / toReal c| * (1 + u) < overflowThreshold) :
    isFinite (mul x (recip c)) = true ∧
      |toReal (mul x (recip c)) - toReal x / toReal c| ≤
        (2 * u + u ^ 2) * |toReal x / toReal c| + 1 / 2 ^ 150 := by
  obtain ⟨hrf, δ₁, hδ₁, ht, hle⟩ := mul_recip_exact x c hc hc1 hc2
  obtain ⟨hf, δ₂, η, hδ₂, hη, -, -, hz⟩ := mul_err x (recip c) hx hrf (lt_of_le_of_lt hle h)
  refine ⟨hf, ?_⟩
  set q := toReal x / toReal c
  rw [hz, ht, show q * (1 + δ₁) * (1 + δ₂) + η - q = q * (δ₁ + δ₂ + δ₁ * δ₂) + η by ring]
  calc |q * (δ₁ + δ₂ + δ₁ * δ₂) + η| ≤ |q * (δ₁ + δ₂ + δ₁ * δ₂)| + |η| := abs_add_le _ _
    _ ≤ (2 * u + u ^ 2) * |q| + 1 / 2 ^ 150 := by
      rw [abs_mul, mul_comm]
      exact add_le_add (mul_le_mul_of_nonneg_right (abs_two_le hδ₁ hδ₂) (abs_nonneg q)) hη

/-- **Division by a constant as multiplication by its rounded reciprocal, on the normal
range**: for finite `x` and finite `c` with `2^-126 ≤ |c| ≤ 2^126`, if `q = x / c` has
`2^-126 ≤ |q| < 2^127` (where `x / c` is `q · (1 + δ)` with `|δ| ≤ u`, `div_rel`),
`x * rne(1/c)` is finite and `q · (1 + δ)` with `|δ| ≤ 2u + u^2`. -/
theorem mul_recip_rel (x c : BitVec 32) (hx : isFinite x = true) (hc : isFinite c = true)
    (hc1 : 1 / 2 ^ 126 ≤ |toReal c|) (hc2 : |toReal c| ≤ 2 ^ 126)
    (h : InRange (toReal x / toReal c)) :
    isFinite (mul x (recip c)) = true ∧ ∃ δ : ℝ, |δ| ≤ 2 * u + u ^ 2 ∧
      toReal (mul x (recip c)) = toReal x / toReal c * (1 + δ) := by
  obtain ⟨hrf, δ₁, hδ₁, ht, hle⟩ := mul_recip_exact x c hc hc1 hc2
  have hov : |toReal x * toReal (recip c)| < overflowThreshold := by
    calc _ ≤ |toReal x / toReal c| * (1 + u) := hle
      _ < 2 ^ 127 * (1 + u) := by
        have := u_pos; exact mul_lt_mul_of_pos_right h.2 (by linarith)
      _ < overflowThreshold := top_lt_overflow
  obtain ⟨hf, δ₂, η, hδ₂, hη, h1, h2, hz⟩ := mul_err x (recip c) hx hrf hov
  refine ⟨hf, ?_⟩
  set q := toReal x / toReal c
  apply rel_of_abs h.ne_zero
  have hs := abs_two_le hδ₁ hδ₂
  have := u_pos
  by_cases hn : 1 / 2 ^ 126 ≤ |toReal x * toReal (recip c)|
  · rw [hz, h1 hn, ht, add_zero,
      show q * (1 + δ₁) * (1 + δ₂) - q = q * (δ₁ + δ₂ + δ₁ * δ₂) by ring, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg q)
  · rw [hz, h2 (lt_of_not_ge hn), ht, show q * (1 + δ₁) * (1 + 0) + η - q = q * δ₁ + η by ring]
    have hηq : |η| ≤ u * |q| := by
      calc |η| ≤ 1 / 2 ^ 150 := hη
        _ = u * (1 / 2 ^ 126) := by unfold u; norm_num
        _ ≤ u * |q| := mul_le_mul_of_nonneg_left h.1 u_pos.le
    calc |q * δ₁ + η| ≤ |q * δ₁| + |η| := abs_add_le _ _
      _ ≤ u * |q| + u * |q| := by
        rw [abs_mul, mul_comm]
        exact add_le_add (mul_le_mul_of_nonneg_right hδ₁ (abs_nonneg q)) hηq
      _ ≤ (2 * u + u ^ 2) * |q| := by nlinarith [abs_nonneg q]

/-- **Against the rounded quotient**: on the range of `mul_recip_rel`,
`|x * rne(1/c) − rne(x / c)| ≤ (3u + u^2) · |q|`. -/
theorem mul_recip_sub_div (x c : BitVec 32) (hx : isFinite x = true) (hc : isFinite c = true)
    (hc1 : 1 / 2 ^ 126 ≤ |toReal c|) (hc2 : |toReal c| ≤ 2 ^ 126)
    (h : InRange (toReal x / toReal c)) :
    |toReal (mul x (recip c)) - toReal (div x c)| ≤ (3 * u + u ^ 2) * |toReal x / toReal c| := by
  obtain ⟨-, δ, hδ, hz⟩ := mul_recip_rel x c hx hc hc1 hc2 h
  obtain ⟨-, -, δ', hδ', hd⟩ := div_rel x c hx hc h
  set q := toReal x / toReal c
  rw [hz, hd, show q * (1 + δ) - q * (1 + δ') = q * (δ - δ') by ring, abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg q)
  calc |δ - δ'| ≤ |δ| + |δ'| := abs_sub _ _
    _ ≤ 3 * u + u ^ 2 := by linarith

/-! ## Expressions -/

/-- An arithmetic that answers each division `x / y` either as binary32 with
round-to-nearest-even does or as `x * rne(1/y)`; literals and products as
round-to-nearest-even. Every result of the original expression in `Binary32.rne` and every
result of the rewritten one are among its results. -/
def recipAllowed : AllowedOps where
  lit m e z := z = Binary32.ofDecimal m e
  mul x y z := z = Binary32.mul x y
  div x y z := z = Binary32.div x y ∨ z = Binary32.mul x (recip y)

/-- The error model of `recipAllowed`: `u` for literals and products, `2u + u^2` for
quotients. -/
noncomputable def recipModel : ErrorModel := ⟨u, u, 2 * u + u ^ 2⟩

theorem recipModel_valid : recipModel.Valid := by
  have := u_pos; have := u_lt
  unfold ErrorModel.Valid recipModel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> nlinarith

/-- **The error model of the rewrite**: `recipAllowed` meets `recipModel`. -/
theorem recipAllowed_within : recipAllowed.Within recipModel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m e z h hz
    exact rneAllowed_within.lit_exact m e z h hz
  · intro m e z h hz
    exact rneAllowed_within.lit m e z h hz
  · intro x y z hx hy h hz
    exact rneAllowed_within.mul x y z hx hy h hz
  · intro x y z hx hy h h1 h2 hz
    rcases hz with hz | hz
    · obtain ⟨hf, δ, hδ, hv⟩ := rneAllowed_within.div x y z hx hy h h1 h2 hz
      have := u_pos
      refine ⟨hf, δ, ?_, hv⟩
      show |δ| ≤ 2 * u + u ^ 2
      have : |δ| ≤ u := hδ
      nlinarith
    · subst hz
      exact mul_recip_rel x y hx hy h1 h2 h

/-- Every result that round-to-nearest-even allows, `recipAllowed` allows. -/
theorem Expr.Allowed.recip_of_rne {σ : String → BitVec 32} {e : Expr} {z : BitVec 32}
    (h : e.Allowed rneAllowed σ z) : e.Allowed recipAllowed σ z := by
  induction h with
  | input n => exact .input n
  | lit m e z hz => exact .lit m e z hz
  | mul a b ya yb z _ _ hz iha ihb => exact .mul a b ya yb z iha ihb hz
  | div a b ya yb z _ _ hz iha ihb => exact .div a b ya yb z iha ihb (Or.inl hz)

/-- **The rewritten IR expression is allowed by `recipAllowed`**: on inputs `σ` that agree
with every binding of the IR's `f32` environment, a value in `Binary32.rne` of the IR
expression with its divisions replaced (`Ir.FExpr.divRecip`) is a result that `recipAllowed`
allows of the translation of the original expression. -/
theorem Expr.ofIr_divRecip_allowed (env : Ir.Env) (fenv : List (String × BitVec 32))
    (σ : String → BitVec 32) (hσ : ∀ n x, fenv.lookup n = some x → σ n = x) :
    ∀ (e : Ir.FExpr) (E : Expr), Expr.ofIr e = some E →
      ∀ z, e.divRecip.evalWith Binary32.rne env fenv = some z → E.Allowed recipAllowed σ z := by
  intro e
  induction e with
  | var n =>
    intro E h z hz
    rw [Expr.ofIr_evalWith Binary32.rne env fenv σ hσ (.var n) E h z hz]
    exact (E.allowed_rne σ).recip_of_rne
  | lit m k =>
    intro E h z hz
    rw [Expr.ofIr_evalWith Binary32.rne env fenv σ hσ (.lit m k) E h z hz]
    exact (E.allowed_rne σ).recip_of_rne
  | pow n k =>
    intro E h z hz
    rw [Expr.ofIr_evalWith Binary32.rne env fenv σ hσ (.pow n k) E h z hz]
    exact (E.allowed_rne σ).recip_of_rne
  | mul a b iha ihb =>
    intro E h z hz
    cases ha : Expr.ofIr a <;> cases hb : Expr.ofIr b <;> simp [Expr.ofIr, ha, hb] at h
    subst h
    simp only [Ir.FExpr.divRecip] at hz
    cases hva : a.divRecip.evalWith Binary32.rne env fenv <;>
      cases hvb : b.divRecip.evalWith Binary32.rne env fenv <;>
      simp [Ir.FExpr.evalWith, hva, hvb] at hz
    exact .mul _ _ _ _ _ (iha _ ha _ hva) (ihb _ hb _ hvb) hz.symm
  | div a b iha ihb =>
    intro E h z hz
    cases ha : Expr.ofIr a <;> cases hb : Expr.ofIr b <;> simp [Expr.ofIr, ha, hb] at h
    subst h
    simp only [Ir.FExpr.divRecip] at hz
    -- The match is eliminated before `b` is known to be a literal (see
    -- `Ir.FExpr.evalWith_divRecip`).
    split at hz
    · next m' e' hrl =>
      obtain ⟨m₀, e₀, hbl, hr⟩ := Ir.FExpr.recipLit?_some hrl
      clear hrl
      subst hbl
      simp only [Expr.ofIr, Option.some.injEq] at hb
      subst hb
      cases hva : a.divRecip.evalWith Binary32.rne env fenv <;>
        simp [Ir.FExpr.evalWith, hva] at hz
      refine .div _ _ _ _ _ (iha _ ha _ hva) (.lit _ _ _ rfl) (Or.inr ?_)
      rw [← hz, ← (Ir.recipLit?_spec hr).2]
      rfl
    · cases hva : a.divRecip.evalWith Binary32.rne env fenv <;>
        cases hvb : b.divRecip.evalWith Binary32.rne env fenv <;>
        simp [Ir.FExpr.evalWith, hva, hvb] at hz
      exact .div _ _ _ _ _ (iha _ ha _ hva) (ihb _ hb _ hvb) (Or.inl hz.symm)
  | add a b => intro E h; simp [Expr.ofIr] at h
  | sub a b => intro E h; simp [Expr.ofIr] at h
  | neg a _ => intro E h; simp [Expr.ofIr] at h
  | ofU32 a => intro E h; simp [Expr.ofIr] at h
  | sqrt a _ => intro E h; simp [Expr.ofIr] at h
  | trunc a _ => intro E h; simp [Expr.ofIr] at h
  | floor a _ => intro E h; simp [Expr.ofIr] at h
  | ofBits w => intro E h; simp [Expr.ofIr] at h
  | exponentField x => intro E h; simp [Expr.ofIr] at h
  | selectLt a b t f => intro E h; simp [Expr.ofIr] at h

/-- **The rewritten program is allowed by `recipAllowed`**: for a program
`fn(param: f32) -> f32 { r }` whose result translates to `E`, every value that
`F32Program.rewriteDivRecip` gives, in the IR's semantics `Binary32.rne`, on the argument `x`, is
a result that `recipAllowed` allows of `E` with every input read as `x`. So every bound that
`Expr.allowed_rel` proves for `E` with `recipModel` holds for the rewritten program. -/
theorem rewriteDivRecip_allowed (param : String) (r : Ir.FExpr) (E : Expr)
    (h : Expr.ofIr r = some E) (x z : BitVec 32)
    (hz : (Ir.F32Program.mk [(param, .f32)] [] [] r).rewriteDivRecip.1.eval [.inr x] = some z) :
    E.Allowed recipAllowed (fun _ => x) z := by
  have hp : ∀ m y, [(param, x)].lookup m = some y → (fun _ => x : String → BitVec 32) m = y := by
    intro m y hm
    by_cases hmp : m = param
    · subst hmp; simpa [List.lookup] using hm
    · have : (m == param) = false := by simp [hmp]
      simp [List.lookup, this] at hm
  rw [Ir.F32Program.rewriteDivRecip_eval] at hz
  unfold Ir.F32Program.divRecipResult at hz
  split at hz
  · simp only [Ir.F32Program.eval, Ir.F32Program.evalWith, Ir.F32Program.divRecipRef,
      Ir.divRecipRefDecls, Ir.bindParams, Ir.execStmts, Ir.execFDecls, List.map,
      List.nodup_cons, List.mem_nil_iff, not_false_eq_true, List.nodup_nil, and_self,
      if_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hz
    rw [← Ir.FExpr.evalWith_divRecip Binary32.rne Ir.rne_recipLitOk] at hz
    exact Expr.ofIr_divRecip_allowed [] [(param, x)] _ hp r E h z hz
  · simp only [Ir.F32Program.eval, Ir.F32Program.evalWith, Ir.bindParams, Ir.execStmts,
      Ir.execFDecls, List.map, List.nodup_cons, List.mem_nil_iff, not_false_eq_true,
      List.nodup_nil, and_self, if_true, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def] at hz
    rw [Expr.ofIr_evalWith Binary32.rne [] [(param, x)] _ hp r E h z hz]
    exact (E.allowed_rne _).recip_of_rne


/-- **The declarations with their divisions replaced**: running `Ir.divRecipDecls ds` and then
`r.divRecip` in `Binary32.rne`, on inputs `σ` that agree with the environment, gives a result
that `recipAllowed` allows of `r'` with the translated declarations inlined. -/
theorem execFDecls_divRecip_allowed (env : Ir.Env) (r : Ir.FExpr) (r' : Expr)
    (hr : Expr.ofIr r = some r') :
    ∀ (ds : List (String × Ir.FExpr)) (ds' : List (String × Expr)), declsOfIr ds = some ds' →
      ∀ (fenv : List (String × BitVec 32)) (σ : String → BitVec 32),
        (∀ n x, fenv.lookup n = some x → σ n = x) → ∀ z,
          (Ir.execFDecls Binary32.rne env (Ir.divRecipDecls ds) fenv).bind
              (r.divRecip.evalWith Binary32.rne env) = some z →
          (Expr.substDecls ds' r').Allowed recipAllowed σ z
  | [], ds', h, fenv, σ, hσ, z, hz => by
    simp only [declsOfIr, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp only [Ir.divRecipDecls, Ir.execFDecls, Option.bind_eq_bind, Option.bind_some] at hz
    exact Expr.ofIr_divRecip_allowed env fenv σ hσ r r' hr z hz
  | (n, d) :: ds, ds', h, fenv, σ, hσ, z, hz => by
    obtain ⟨d', ds'', hd, hds, rfl⟩ := declsOfIr_cons h
    cases hvd : d.divRecip.evalWith Binary32.rne env fenv with
    | none => simp [Ir.divRecipDecls, Ir.execFDecls, hvd] at hz
    | some y =>
      have hy := Expr.ofIr_divRecip_allowed env fenv σ hσ d d' hd y hvd
      simp only [Ir.divRecipDecls, Ir.execFDecls, hvd, Option.bind_eq_bind,
        Option.bind_some] at hz
      exact Expr.allowed_subst recipAllowed σ n d' hy
        (execFDecls_divRecip_allowed env r r' hr ds ds'' hds _ _ (agree_cons hσ n y) z hz)

/-- **The rewritten program, with declarations and several arguments, is allowed by
`recipAllowed`**: if the translation of the declarations and the result of `p` is `(ds', r')`,
every value that `F32Program.rewriteDivRecip` gives, in the IR's semantics `Binary32.rne`, on
`args`, is a result that `recipAllowed` allows of `r'` with the declarations `ds'` inlined
(`Expr.substDecls`), on inputs `σ` that agree with the arguments. So every bound that
`Expr.allowed_rel` proves for the inlined expression with `recipModel` holds for the rewritten
program. -/
theorem rewriteDivRecip_allowed_decls (p : Ir.F32Program) (ds' : List (String × Expr))
    (r' : Expr) (h : ofIrProgram p = some (ds', r')) (args : List (BitVec 32 ⊕ BitVec 32))
    (σ : String → BitVec 32) (hσ : ArgsAgree p.params args σ) (z : BitVec 32)
    (hz : p.rewriteDivRecip.1.eval args = some z) :
    (Expr.substDecls ds' r').Allowed recipAllowed σ z := by
  rw [Ir.F32Program.rewriteDivRecip_eval] at hz
  unfold Ir.F32Program.divRecipResult at hz
  split at hz
  · have hz' : p.divRecip.evalWith Binary32.rne args = some z := by
      rw [Ir.F32Program.evalWith_divRecip Binary32.rne Ir.rne_recipLitOk]; exact hz
    have hp := ofIrProgram_some h
    obtain ⟨env, fenv, env', hb, -, he⟩ := F32Program.evalWith_some _ _ _ _ hz'
    exact execFDecls_divRecip_allowed env' p.result r' hp.2 p.decls ds' hp.1 fenv σ
      (hσ env fenv hb) z he
  · exact (ofIrProgram_allowed_rne p ds' r' h args σ hσ z hz).recip_of_rne

end Binary32Real
