import DeriveRayleigh.ErrorBound

/-!
# The error bound of the sky program rewritten with `rewriteDivRecip` (opt-in)

The generated code does not use `Evidentc.Ir.F32Program.rewriteDivRecip`; the claims
`bounded_numeric_error` (`sky_f32_error`) and those of the generated code are unchanged. This
file states what the bound would be if the sky model's IR program (`skyProgram`) were
rewritten with it. The rewrite replaces the division `wavelength_nm / 1000.0` of the
declaration `lambda_um` by a multiplication by the literal of `rne(1/1000)`; the divisor of the
result, `lambda_um ^ 4`, is not a literal, so that division stays (checked by `#guard` below,
by evaluation).

`Binary32Real.rewriteDivRecip_allowed_decls` proves that every value of the rewritten program,
in the IR's semantics, is a result that `Binary32Real.recipAllowed` allows of the program's
translation with the declaration inlined, which is `skyExpr` (`skyProgram_ofIr`,
`skyProgram_inlined`). The composition with the error model `Binary32Real.recipModel` (`u` for
literals and products, `2u + u^2` for every quotient) gives the bound
`(1 + u)(1 + v) / ((1 - v)^4 (1 - u)^3) - 1` with `v = 2u + u^2` (`sky_recip_bound`), below
`14.00001 · u`: larger than the bound of `bounded_numeric_error`, about `9 · u`, because the
rounding of `λ` counts four times and is now `v` in place of `u`. `recipModel` also counts the
division that is not replaced at `v`, so the bound is not claimed to be the least one.
-/

set_option exponentiation.threshold 512

namespace DeriveRayleigh

open Evidentc Evidentc.Binary32 Binary32Real

/-- The sky model's IR program (`skyProgram_eq`). -/
def skyIr : Ir.F32Program :=
  { params := [("wavelength_nm", .f32)], body := [],
    decls := [("lambda_um", .div (.var "wavelength_nm") (.lit 10000 1))],
    result := .div (.lit 124062 8) (.pow "lambda_um" 4) }

theorem skyProgram_skyIr : skyProgram = some skyIr := skyProgram_eq

-- Tested by evaluation, not proven: the rewrite replaces the one division of `lambda_um`, by
-- the literal `0.001` (`1 / 10^3`), which is not the exact reciprocal of `1000`.
#guard skyIr.rewriteDivRecip.2.2 == [⟨(10000, 1), (1, 3), false⟩]

/-- The translation of the sky model's IR program: the declaration `lambda_um` and the result,
with the power as its tree of products. -/
theorem skyProgram_ofIr : ofIrProgram skyIr = some ([("lambda_um", skyLetDecl)],
    .div (.lit 124062 8) (.mul (.mul (.input "lambda_um") (.input "lambda_um"))
      (.mul (.input "lambda_um") (.input "lambda_um")))) := by
  decide

/-- Inlining the declaration gives the analysed expression. -/
theorem skyProgram_inlined :
    Binary32Real.Expr.substDecls [("lambda_um", skyLetDecl)]
      (.div (.lit 124062 8) (.mul (.mul (.input "lambda_um") (.input "lambda_um"))
        (.mul (.input "lambda_um") (.input "lambda_um")))) = skyExpr := rfl

/-- The side condition on the domain under `recipModel`, by `norm_num` on the generic
definitions. -/
theorem sky_safeOn_recip : skyExpr.SafeOn recipModel skyBox := by
  norm_num [skyExpr_eq, skyBox, Binary32Real.Expr.SafeOn, Binary32Real.Expr.ival,
    Binary32Real.Expr.bounds, litExact, InRange, recipModel, u, abs_of_pos]

/-- The relative error of the sky expression under `recipModel`: with `v = 2u + u^2`, it is
`(1 + u)(1 + v) / ((1 - v)^4 (1 - u)^3) - 1`, below `14.00001 · u`. -/
theorem sky_recip_bound :
    max ((skyExpr.bounds recipModel).2 - 1) (1 - (skyExpr.bounds recipModel).1) =
        (1 + u) / ((1 - (2 * u + u ^ 2)) ^ 4 * (1 - u) ^ 3) * (1 + (2 * u + u ^ 2)) - 1 ∧
      (1 + u) / ((1 - (2 * u + u ^ 2)) ^ 4 * (1 - u) ^ 3) * (1 + (2 * u + u ^ 2)) - 1 <
        1400001 / 10 ^ 5 * u := by
  have e1 : litExact 10000 1 = true := by decide
  have e2 : litExact 124062 8 = false := by decide
  simp only [skyExpr_eq, Binary32Real.Expr.bounds, e1, e2, recipModel, if_true,
    Bool.false_eq_true, if_false]
  unfold u
  constructor
  · rw [max_eq_left (by norm_num)]; norm_num
  · norm_num

/-- **Claim `rewritten_div_recip_numeric_error`.** On every finite binary32 input `x` with
`1 ≤ x ≤ 10^6` (nm), every value that the sky model's IR program rewritten by
`Evidentc.Ir.F32Program.rewriteDivRecip` returns in the IR's semantics (binary32 with
round-to-nearest-even) is finite and within `(1 + u)(1 + v) / ((1 - v)^4 (1 - u)^3) - 1`
relative of the derived formula `k / λ^4`, with `v = 2u + u^2` (below `14.00001 · u`,
`sky_recip_bound`). The input is taken as exact. -/
theorem sky_recip_error (x z : BitVec 32) (hx : isFinite x = true) (h1 : 1 ≤ toReal x)
    (h2 : toReal x ≤ 10 ^ 6) (hz : skyIr.rewriteDivRecip.1.eval [.inr x] = some z) :
    isFinite z = true ∧ |toReal z - skySolution.value.eval (skyEnv (toReal x))| ≤
      ((1 + u) / ((1 - (2 * u + u ^ 2)) ^ 4 * (1 - u) ^ 3) * (1 + (2 * u + u ^ 2)) - 1) *
        skySolution.value.eval (skyEnv (toReal x)) := by
  have ha := rewriteDivRecip_allowed_decls skyIr _ _ skyProgram_ofIr [.inr x] (fun _ => x)
    (argsAgree_single "wavelength_nm" x) z hz
  rw [skyProgram_inlined] at ha
  obtain ⟨hf, he⟩ := sky_allowed_error recipAllowed recipModel recipAllowed_within
    recipModel_valid sky_safeOn_recip x hx h1 h2 z ha
  rw [sky_recip_bound.1] at he
  exact ⟨hf, he⟩

end DeriveRayleigh
