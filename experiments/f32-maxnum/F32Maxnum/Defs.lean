import F32Maxnum.Spec
import Evidentc.Ir

/-!
# `maxNum` and `minNum` on `selectLt` and literals (section 3.2) and their bits (H1)

`nanOr a b r` is `b` when `a` is a NaN, else `r`: a value that is not a NaN is below `1.0` or
above `0.0` (`lt_one_or_zero_lt`), and a NaN gives false to both comparisons. `maxNum` and
`minNum` put `FExpr.max` and `FExpr.min` inside it. `a` is printed four times and `b` three
times, so an operand that is not a variable or a literal is better bound by a declaration
first. Lean core and evidentc only.
-/

namespace F32Maxnum

open Evidentc Evidentc.Ir Evidentc.Binary32

/-- The literal `1.0`. -/
def one : FExpr := .lit 1 0

/-- The literal `0.0`. -/
def zero : FExpr := .lit 0 0

/-- `b` when `a` is a NaN, else `r`. -/
def nanOr (a b r : FExpr) : FExpr := .selectLt a one r (.selectLt zero a r b)

def maxNum (a b : FExpr) : FExpr := nanOr a b (.selectLt a b b a)

def minNum (a b : FExpr) : FExpr := nanOr a b (.selectLt b a b a)

/-- A value that is not a NaN is below `1.0` or above `0.0`. -/
theorem lt_one_or_zero_lt {x : BitVec 32} (h : isNaN x = false) :
    (lt x (ofDecimal 1 0) || lt (ofDecimal 0 0) x) = true := by
  have h1 : isNaN (ofDecimal 1 0) = false := by decide +kernel
  have h0 : isNaN (ofDecimal 0 0) = false := by decide +kernel
  have s1 : 0 < signedUnits (ofDecimal 1 0) := by decide +kernel
  have s0 : signedUnits (ofDecimal 0 0) = 0 := by decide +kernel
  simp only [lt, h, h1, h0, s0, Bool.not_false, Bool.true_and, Bool.or_eq_true,
    decide_eq_true_eq]
  omega

/-- The value of `nanOr` on bits: `y` when `x` is a NaN, else `r`. -/
theorem nanOr_val (x y r : BitVec 32) :
    (if lt x (ofDecimal 1 0) then r else if lt (ofDecimal 0 0) x then r else y) =
      if isNaN x then y else r := by
  cases hx : isNaN x
  · have h := lt_one_or_zero_lt hx
    cases h1 : lt x (ofDecimal 1 0) <;> cases h2 : lt (ofDecimal 0 0) x <;> simp_all
  · simp [lt_of_isNaN_left hx, lt_of_isNaN_right _ hx]

/-- H1 for `maxNum`: under `rne`, `maxNumSpec` of the operands' values, and none when either
operand has none, on every pair of bit patterns. -/
theorem maxnum_bits (env : Env) (fenv : List (String × BitVec 32)) (a b : FExpr) :
    (maxNum a b).evalWith Binary32.rne env fenv = (do
      let x ← a.evalWith Binary32.rne env fenv
      let y ← b.evalWith Binary32.rne env fenv
      pure (maxNumSpec x y)) := by
  simp only [maxNum, nanOr, one, zero, FExpr.evalWith]
  cases a.evalWith Binary32.rne env fenv with
  | none => rfl
  | some x =>
    cases b.evalWith Binary32.rne env fenv with
    | none => rfl
    | some y =>
      refine congrArg some ((nanOr_val x y _).trans ?_)
      cases hx : isNaN x <;> cases hy : isNaN y <;>
        simp [maxNumSpec, Binary32.rne, hx, hy, lt_of_isNaN_right]

/-- H1 for `minNum`: under `rne`, `minNumSpec` of the operands' values, and none when either
operand has none, on every pair of bit patterns. -/
theorem minnum_bits (env : Env) (fenv : List (String × BitVec 32)) (a b : FExpr) :
    (minNum a b).evalWith Binary32.rne env fenv = (do
      let x ← a.evalWith Binary32.rne env fenv
      let y ← b.evalWith Binary32.rne env fenv
      pure (minNumSpec x y)) := by
  simp only [minNum, nanOr, one, zero, FExpr.evalWith]
  cases a.evalWith Binary32.rne env fenv with
  | none => rfl
  | some x =>
    cases b.evalWith Binary32.rne env fenv with
    | none => rfl
    | some y =>
      refine congrArg some ((nanOr_val x y _).trans ?_)
      cases hx : isNaN x <;> cases hy : isNaN y <;>
        simp [minNumSpec, Binary32.rne, hx, hy, lt_of_isNaN_left]

end F32Maxnum
