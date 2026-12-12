import F32Maxnum.Spec
import Evidentc.Ir

/-!
# `maxNum` and `minNum` on `selectLt` and literals (section 3.2) and their bits (H1)

`nanOr a b r` is `b` when `a` is a NaN, else `r`: a value that is not a NaN is below `1.0` or
above `0.0` (`Binary32.lt_one_or_zero_lt`), and a NaN gives false to both comparisons. `maxNum` and
`minNum` put `FExpr.max` and `FExpr.min` inside it. `a` is printed six times and `b` five
times, so an operand that is not a variable or a literal is better bound by a declaration
first. Lean core and evidentc only.
-/

namespace F32Maxnum

open Evidentc Evidentc.Ir Evidentc.Binary32

/-- The literal `1.0`. -/
def one : FExpr := .lit 1 0

/-- The literal `0.0`. -/
def zero : FExpr := .lit 0 0

/-- `b` when `a` is a NaN, else `r` (the core's `FExpr.nanOr`). -/
abbrev nanOr : FExpr → FExpr → FExpr → FExpr := FExpr.nanOr

/-- The core's `FExpr.maxNum`. -/
abbrev maxNum : FExpr → FExpr → FExpr := FExpr.maxNum

/-- The core's `FExpr.minNum`. -/
abbrev minNum : FExpr → FExpr → FExpr := FExpr.minNum

/-- H1 for `maxNum`: under `rne`, `maxNumSpec` of the operands' values, and none when either
operand has none, on every pair of bit patterns (the core's `FExpr.maxNum_rne`). -/
theorem maxnum_bits (env : Env) (fenv : List (String × BitVec 32)) (a b : FExpr) :
    (maxNum a b).evalWith Binary32.rne env fenv = (do
      let x ← a.evalWith Binary32.rne env fenv
      let y ← b.evalWith Binary32.rne env fenv
      pure (maxNumSpec x y)) :=
  FExpr.maxNum_rne env fenv a b

/-- H1 for `minNum`: under `rne`, `minNumSpec` of the operands' values, and none when either
operand has none, on every pair of bit patterns (the core's `FExpr.minNum_rne`). -/
theorem minnum_bits (env : Env) (fenv : List (String × BitVec 32)) (a b : FExpr) :
    (minNum a b).evalWith Binary32.rne env fenv = (do
      let x ← a.evalWith Binary32.rne env fenv
      let y ← b.evalWith Binary32.rne env fenv
      pure (minNumSpec x y)) :=
  FExpr.minNum_rne env fenv a b

end F32Maxnum
