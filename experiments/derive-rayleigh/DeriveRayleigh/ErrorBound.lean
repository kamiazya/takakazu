import Binary32Real
import DeriveRayleigh.Emit

/-!
# The f32 error bound of the sky expression

The composition of per-operation error models into an error bound for an f32 expression is
general and lives in the `Binary32Real` package (`experiments/binary32-real`): the
expression syntax `Binary32Real.Expr`, its allowed-results semantics (`Expr.Allowed`), the
error models (`ErrorModel`, `AllowedOps.Within`, `rneAllowed_within` for binary32 with
round-to-nearest-even), the composition (`Expr.bounds`, `Expr.allowed_rel`), and the
discharge of its range side condition from bounds on the inputs (`Expr.SafeOn`,
`Expr.safeOn_spec`, `Expr.allowed_error_on`). `Expr` here is the package's
`Binary32Real.Expr`, not the model's `DeriveRayleigh.Expr`.

This file connects the lowering's `FExpr` to it: `FExpr.toExpr` reads `square a` as
`a * a`, whose two operands are evaluated separately, as the generated code `(a) * (a)`
does, so the f32 reading and the real reading are unchanged (`FExpr.toExpr_evalF32`,
`FExpr.toExpr_evalReal`). What is specific to the sky model: the domain `1 ≤ x ≤ 10^6` (nm),
the numeric bounds, and the WGSL error model below. The side condition on the domain is
closed by `norm_num` on the generic definitions (`sky_safeOn_rne`, `sky_safeOn_wgsl`).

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

## `λ` and `λ²` computed once

The generated code computes `λ = wavelength_nm / 1000.0` once, as the declaration
`lambda_um`, and its square once, as the declaration `cse_0 = lambda_um * lambda_um`, which
the exact rewrite `Evidentc.Ir.F32Program.rewrite` adds (`skyProgram_rewrite`); the result is
`0.00124062 / (cse_0 * cse_0)`. Under round-to-nearest-even this changes no value: the
rewritten IR program returns the expression read in `Binary32.rne` (`sky_ir_eval`), so
`sky_f32_error` is about the generated code. Under WGSL's error model, the uses of `λ` and of
`λ²` can no longer round differently: the results of the generated code are those of
`let lambda_um = d; let cse_0 = s; e` (`AllowedEmitted`), one result of `d` and one of `s`
shared by every use, and these are among the results of the expression with both inlined,
where each occurrence chooses independently (`Binary32Real.Expr.AllowedLet.subst`,
`Binary32Real.Expr.allowed_subst`, `skyLetBody_subst`, `allowedEmitted_inlined`). The
declarations and the result used there are the rewritten IR program's, translated to
`Binary32Real.Expr` by `Binary32Real.ofIrProgram` (`skyEmitted_ofIr`, by `decide`).
So `sky_wgsl_error_shared` and `sky_cpu_gpu_shared` give the generated code the bounds of
`sky_wgsl_error` and `sky_cpu_gpu`. The bounds do not get smaller: they come from the
inlined expression, where the rounding of `λ` counts four times and that of `λ²` twice, and
counting each once would give the same interval, because a factor `(1 + δ)^k` of one shared
rounding has the same extremes, at `δ = ±ε`, as the product of `k` independent factors
`1 + δᵢ` (an observation, not a theorem here).
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace DeriveRayleigh

open Evidentc Evidentc.Binary32 Binary32Real

/-! ## From the lowering's expression to `Binary32Real.Expr` -/

/-- The lowering's expression as a `Binary32Real.Expr`: `square a` is `a * a`. -/
def FExpr.toExpr : FExpr → Binary32Real.Expr
  | .input n => .input n
  | .lit m e => .lit m e
  | .mul a b => .mul a.toExpr b.toExpr
  | .div a b => .div a.toExpr b.toExpr
  | .square a => .mul a.toExpr a.toExpr

/-- The f32 reading is unchanged, for every binary32 interface. -/
theorem FExpr.toExpr_evalF32 {F : Type} (ops : Binary32Ops F) (x : F) (e : FExpr) :
    e.toExpr.evalF32 ops (fun _ => x) = e.evalF32 ops x := by
  induction e <;> simp_all [FExpr.toExpr, Binary32Real.Expr.evalF32, FExpr.evalF32]

/-- The real reading is unchanged. -/
theorem FExpr.toExpr_evalReal (x : ℝ) (e : FExpr) :
    e.toExpr.evalReal (fun _ => x) = e.evalReal x := by
  induction e <;> simp_all [FExpr.toExpr, Binary32Real.Expr.evalReal, FExpr.evalReal]

/-! ## The sky model -/

/-- The sky expression as a `Binary32Real.Expr`. -/
def skyExpr : Binary32Real.Expr := skyFinite.toExpr

theorem skyExpr_eq : skyExpr =
    .div (.lit 124062 8)
      (.mul (.mul (.div (.input "wavelength_nm") (.lit 10000 1))
          (.div (.input "wavelength_nm") (.lit 10000 1)))
        (.mul (.div (.input "wavelength_nm") (.lit 10000 1))
          (.div (.input "wavelength_nm") (.lit 10000 1)))) := rfl

/-- The domain of the input: `1 ≤ x ≤ 10^6` (nm). -/
noncomputable def skyBox (_ : String) : ℝ × ℝ := (1, 10 ^ 6)

theorem sky_inBox (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ 10 ^ 6) : skyExpr.InBox skyBox (fun _ => x) := by
  simp only [skyExpr_eq, Binary32Real.Expr.InBox, skyBox]
  exact ⟨trivial, ⟨⟨⟨h1, h2⟩, trivial⟩, ⟨h1, h2⟩, trivial⟩, ⟨⟨h1, h2⟩, trivial⟩, ⟨h1, h2⟩, trivial⟩

theorem sky_evalReal (x : ℝ) : skyExpr.evalReal (fun _ => x) = skySolution.value.eval (skyEnv x) := by
  rw [skyExpr, FExpr.toExpr_evalReal, sky_lower_real]

/-- **The relative error of the sky expression under any error model** whose side condition
holds on the domain: on finite inputs `1 ≤ x ≤ 10^6` (nm), every allowed result is finite
and within `max (H - 1) (1 - L)` relative of the derived formula `k / λ^4` (`λ = x / 1000`,
`k = 0.00124062`), where `[L, H]` is `Expr.bounds` of the expression. -/
theorem sky_allowed_error (A : AllowedOps) (ε : ErrorModel) (hA : A.Within ε) (hε : ε.Valid)
    (hs : skyExpr.SafeOn ε skyBox) (x : BitVec 32) (hx : isFinite x = true) (h1 : 1 ≤ toReal x)
    (h2 : toReal x ≤ 10 ^ 6) (z : BitVec 32) (hz : skyExpr.Allowed A (fun _ => x) z) :
    isFinite z = true ∧ |toReal z - skySolution.value.eval (skyEnv (toReal x))| ≤
      max ((skyExpr.bounds ε).2 - 1) (1 - (skyExpr.bounds ε).1) *
        skySolution.value.eval (skyEnv (toReal x)) := by
  obtain ⟨hf, -, he⟩ := skyExpr.allowed_error_on A ε hA hε skyBox hs (fun _ => x) (fun _ => hx)
    (sky_inBox _ h1 h2) hz
  rw [sky_evalReal] at he
  exact ⟨hf, he⟩

theorem sky_evalReal_pos (v : ℝ) (h1 : 1 ≤ v) : 0 < skySolution.value.eval (skyEnv v) := by
  rw [← sky_lower_real]
  simp only [skyFinite, FExpr.evalReal]
  have : 0 < v / 10000 * 10 := by linarith
  positivity

/-! ### Binary32 with round-to-nearest-even -/

/-- The side condition on the domain, by `norm_num` on the generic definitions. -/
theorem sky_safeOn_rne : skyExpr.SafeOn rneModel skyBox := by
  norm_num [skyExpr_eq, skyBox, Binary32Real.Expr.SafeOn, Binary32Real.Expr.ival,
    Binary32Real.Expr.bounds, litExact, InRange, rneModel, u, abs_of_pos]

theorem sky_bounds_rne :
    skyExpr.bounds rneModel = ((1 - u) ^ 2 / (1 + u) ^ 7, (1 + u) ^ 2 / (1 - u) ^ 7) := by
  have := u_pos; have := u_lt
  have h1 : 1 - u ≠ 0 := by linarith
  have h2 : 1 + u ≠ 0 := by linarith
  have e1 : litExact 10000 1 = true := by decide
  have e2 : litExact 124062 8 = false := by decide
  simp only [skyExpr_eq, Binary32Real.Expr.bounds, e1, e2, rneModel, if_true, Bool.false_eq_true,
    if_false, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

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
  rw [← FExpr.toExpr_evalF32]
  obtain ⟨hf, he⟩ := sky_allowed_error rneAllowed rneModel rneAllowed_within rneModel_valid
    sky_safeOn_rne x hx h1 h2 _ (skyExpr.allowed_rne _)
  refine ⟨hf, ?_⟩
  rw [sky_bounds_rne] at he
  have hmax : max ((1 + u) ^ 2 / (1 - u) ^ 7 - 1) (1 - (1 - u) ^ 2 / (1 + u) ^ 7) =
      (1 + u) ^ 2 / (1 - u) ^ 7 - 1 := by
    apply max_eq_left; unfold u; norm_num
  simpa only [hmax, skyExpr] using he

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

/-- The side condition on the domain under the WGSL error model, by `norm_num` on the generic
definitions. -/
theorem sky_safeOn_wgsl : skyExpr.SafeOn wgslModel skyBox := by
  norm_num [skyExpr_eq, skyBox, Binary32Real.Expr.SafeOn, Binary32Real.Expr.ival,
    Binary32Real.Expr.bounds, litExact, InRange, wgslModel, u, abs_of_pos]

/-- The relative error of the sky expression under the WGSL error model is below
`33.0001 · u` (it is `(1 + 2u + 2^-51)(1 + 5u) / ((1 - 5u)^4 (1 - 2u)^3) - 1`). -/
theorem sky_wgsl_bound_le :
    max ((skyExpr.bounds wgslModel).2 - 1) (1 - (skyExpr.bounds wgslModel).1) ≤
      330001 / 10000 * u := by
  have e1 : litExact 10000 1 = true := by decide
  have e2 : litExact 124062 8 = false := by decide
  simp only [skyExpr_eq, Binary32Real.Expr.bounds, e1, e2, wgslModel, if_true, Bool.false_eq_true,
    if_false]
  unfold u
  rw [max_le_iff]
  constructor <;> norm_num

/-- **Claim `wgsl_numeric_error_bound`.** On finite inputs `1 ≤ x ≤ 10^6` (nm), every result
that the WGSL error model allows for the sky expression (each operation occurrence choosing
independently) is finite and within `33.0001 · u` relative of the derived formula. -/
theorem sky_wgsl_error (x : BitVec 32) (hx : isFinite x = true) (h1 : 1 ≤ toReal x)
    (h2 : toReal x ≤ 10 ^ 6) (z : BitVec 32) (hz : skyExpr.Allowed wgslAllowed (fun _ => x) z) :
    isFinite z = true ∧ |toReal z - skySolution.value.eval (skyEnv (toReal x))| ≤
      330001 / 10000 * u * skySolution.value.eval (skyEnv (toReal x)) := by
  obtain ⟨hf, he⟩ := sky_allowed_error wgslAllowed wgslModel wgslAllowed_within wgslModel_valid
    sky_safeOn_wgsl x hx h1 h2 z hz
  refine ⟨hf, le_trans he (mul_le_mul_of_nonneg_right sky_wgsl_bound_le ?_)⟩
  exact (sky_evalReal_pos _ h1).le

/-! ### The generated code, with `λ` and `λ²` computed once -/

/-- The first declaration of the generated code, `lambda_um = wavelength_nm / 1000.0`; the
rewritten IR program's, translated (`skyEmitted_ofIr`). -/
def skyLetDecl : Binary32Real.Expr := skyShared.2.toExpr

/-- The second declaration of the generated code, `cse_0 = lambda_um * lambda_um`, added by the
exact rewrite (`skyProgram_rewrite`); translated (`skyEmitted_ofIr`). -/
def skySqDecl : Binary32Real.Expr := .mul (.input "lambda_um") (.input "lambda_um")

/-- The result of the generated code, which reads `cse_0` at each use of `λ²`; the rewritten
IR program's result, translated (`skyEmitted_ofIr`). -/
def skyLetBody : Binary32Real.Expr :=
  .div (.lit 124062 8) (.mul (.input "cse_0") (.input "cse_0"))

/-- **The analysed declarations and result are those of the emitted program**: translating
the declarations and the result of `skyEmitted` (the rewritten IR program that the Rust and
WGSL code is lowered from) to `Binary32Real.Expr` gives exactly `lambda_um = skyLetDecl`,
`cse_0 = skySqDecl` and `skyLetBody`. So `sky_wgsl_error_shared` and `sky_cpu_gpu_shared` are
about the emitted program, as `skyExpr := skyFinite.toExpr` makes `sky_wgsl_error` about the
lowered expression. -/
theorem skyEmitted_ofIr :
    skyEmitted.bind Binary32Real.ofIrProgram =
      some ([(skyShared.1, skyLetDecl), ("cse_0", skySqDecl)], skyLetBody) := by
  decide

/-- Inlining both declarations gives the analysed expression. -/
theorem skyLetBody_subst :
    (skyLetBody.subst "cse_0" skySqDecl).subst skyShared.1 skyLetDecl = skyExpr := rfl

/-- `z` is a result that the generated code may return on inputs `σ`: `lambda_um` is evaluated
once, to one allowed result `y`, then `cse_0` once, reading `y`, and the result reads that one
value of `cse_0` at both uses (`Binary32Real.Expr.AllowedLet` for the inner declaration). -/
def AllowedEmitted (A : AllowedOps) (σ : String → BitVec 32) (z : BitVec 32) : Prop :=
  ∃ y, skyLetDecl.Allowed A σ y ∧
    Binary32Real.Expr.AllowedLet A (Function.update σ skyShared.1 y) "cse_0" skySqDecl skyLetBody z

/-- Every result of the generated code is a result of the inlined expression, where each
occurrence of `λ` and of `λ²` chooses independently. -/
theorem allowedEmitted_inlined {A : AllowedOps} {σ : String → BitVec 32} {z : BitVec 32}
    (h : AllowedEmitted A σ z) : skyExpr.Allowed A σ z := by
  obtain ⟨y, hy, hl⟩ := h
  rw [← skyLetBody_subst]
  exact Binary32Real.Expr.allowed_subst A σ skyShared.1 skyLetDecl hy hl.subst

/-- **Claim `wgsl_numeric_error_bound`, for the generated code.** On finite inputs
`1 ≤ x ≤ 10^6` (nm), every result that the WGSL error model allows for the generated code,
where `lambda_um` and `cse_0` are each evaluated once and their one result read at every use,
is finite and within `33.0001 · u` relative of the derived formula. -/
theorem sky_wgsl_error_shared (x : BitVec 32) (hx : isFinite x = true) (h1 : 1 ≤ toReal x)
    (h2 : toReal x ≤ 10 ^ 6) (z : BitVec 32) (hz : AllowedEmitted wgslAllowed (fun _ => x) z) :
    isFinite z = true ∧ |toReal z - skySolution.value.eval (skyEnv (toReal x))| ≤
      330001 / 10000 * u * skySolution.value.eval (skyEnv (toReal x)) :=
  sky_wgsl_error x hx h1 h2 z (allowedEmitted_inlined hz)

/-- **Claims `cpu_gpu_agreement_model_rust` and `cpu_gpu_agreement_model_wesl`.** On finite
inputs `1 ≤ x ≤ 10^6` (nm), every result that the WGSL error model allows for the sky
expression is within `43 · u` (about `2.56 · 10^-6`) relative of the binary32
round-to-nearest-even result, which the Rust code computes (claim `rust_f32_is_ieee_binary32`,
assumed). -/
theorem sky_cpu_gpu (x : BitVec 32) (hx : isFinite x = true) (h1 : 1 ≤ toReal x)
    (h2 : toReal x ≤ 10 ^ 6) (z : BitVec 32) (hz : skyExpr.Allowed wgslAllowed (fun _ => x) z) :
    |toReal z - toReal (skyFinite.evalF32 Binary32.rne x)| ≤
      43 * u * |toReal (skyFinite.evalF32 Binary32.rne x)| := by
  obtain ⟨-, hg⟩ := sky_wgsl_error x hx h1 h2 z hz
  obtain ⟨-, hc⟩ := sky_f32_error x hx h1 h2
  have hEr := (sky_rne_bound_lt).1
  have hv : 0 < skySolution.value.eval (skyEnv (toReal x)) := by
    exact sky_evalReal_pos _ h1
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

/-- **Claims `cpu_gpu_agreement_model_rust` and `cpu_gpu_agreement_model_wesl`, for the
generated code.** On finite inputs `1 ≤ x ≤ 10^6` (nm), every result that the WGSL error
model allows for the generated code, where `lambda_um` and `cse_0` are each evaluated once, is
within `43 · u` relative of the binary32 round-to-nearest-even result. -/
theorem sky_cpu_gpu_shared (x : BitVec 32) (hx : isFinite x = true) (h1 : 1 ≤ toReal x)
    (h2 : toReal x ≤ 10 ^ 6) (z : BitVec 32) (hz : AllowedEmitted wgslAllowed (fun _ => x) z) :
    |toReal z - toReal (skyFinite.evalF32 Binary32.rne x)| ≤
      43 * u * |toReal (skyFinite.evalF32 Binary32.rne x)| :=
  sky_cpu_gpu x hx h1 h2 z (allowedEmitted_inlined hz)

end DeriveRayleigh
