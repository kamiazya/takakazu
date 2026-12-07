import F32Maxnum.Defs
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The Rust and WGSL lowerings of `maxNum` and `minNum` (H2)

Instances of the existing lowering theorems `Ir.FExpr.toRust_evalF32` and
`Ir.FExpr.toWgsl_evalF32`, with H1 (`maxnum_bits`, `minnum_bits`); no new lowering code. The
lowered expression has a value in the semantics of the Rust and WGSL ASTs of
`Evidentc/Target/`, not on a real WGSL implementation, where a NaN may be an indeterminate value
under the Finite Math Assumption (§ 15.7.2). An expression is checked when its first operand
reads a variable and both operands are checked (`maxNum_checked`, `minNum_checked`).
-/

namespace F32Maxnum

open Evidentc Evidentc.Ir

theorem maxNum_checked {a b : FExpr} (ha : a.hasVar = true) (hca : a.checked = true)
    (hcb : b.checked = true) : (maxNum a b).checked = true := by
  simp [maxNum, nanOr, one, zero, FExpr.checked, FExpr.hasVar, ha, hca, hcb,
    show Binary32.literalOk 1 0 = true by decide, show Binary32.literalOk 0 0 = true by decide]

theorem minNum_checked {a b : FExpr} (ha : a.hasVar = true) (hca : a.checked = true)
    (hcb : b.checked = true) : (minNum a b).checked = true := by
  simp [minNum, nanOr, one, zero, FExpr.checked, FExpr.hasVar, ha, hca, hcb,
    show Binary32.literalOk 1 0 = true by decide, show Binary32.literalOk 0 0 = true by decide]

variable (env : Env) (fenv : List (String × BitVec 32)) {a b : FExpr}

theorem maxNum_toRust (h : (maxNum a b).checked = true) :
    Rust.Expr.evalF32 Binary32.rne env fenv (maxNum a b).toRust = (do
      let x ← a.evalWith Binary32.rne env fenv
      let y ← b.evalWith Binary32.rne env fenv
      pure (maxNumSpec x y)) := by
  rw [FExpr.toRust_evalF32 _ _ _ _ h, maxnum_bits]

theorem minNum_toRust (h : (minNum a b).checked = true) :
    Rust.Expr.evalF32 Binary32.rne env fenv (minNum a b).toRust = (do
      let x ← a.evalWith Binary32.rne env fenv
      let y ← b.evalWith Binary32.rne env fenv
      pure (minNumSpec x y)) := by
  rw [FExpr.toRust_evalF32 _ _ _ _ h, minnum_bits]

theorem maxNum_toWgsl (h : (maxNum a b).checked = true) :
    Wgsl.Expr.evalF32 Binary32.rne env fenv (maxNum a b).toWgsl = (do
      let x ← a.evalWith Binary32.rne env fenv
      let y ← b.evalWith Binary32.rne env fenv
      pure (maxNumSpec x y)) := by
  rw [FExpr.toWgsl_evalF32 _ _ _ _ h, maxnum_bits]

theorem minNum_toWgsl (h : (minNum a b).checked = true) :
    Wgsl.Expr.evalF32 Binary32.rne env fenv (minNum a b).toWgsl = (do
      let x ← a.evalWith Binary32.rne env fenv
      let y ← b.evalWith Binary32.rne env fenv
      pure (minNumSpec x y)) := by
  rw [FExpr.toWgsl_evalF32 _ _ _ _ h, minnum_bits]

end F32Maxnum
