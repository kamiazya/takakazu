import F32Maxnum.Defs

/-!
# Controls C1–C5 (H3), decided by the Lean kernel

Each evaluates the definitions of section 3.2 under `rne` on two `f32` variables `x` and `y`
bound to bit patterns: `n = 0x7FC00000` (a quiet NaN), `1.0 = 0x3F800000`, `±0`, `±∞`.
`decide +kernel` only, checked by the kernel, not by compiled code.
-/

namespace F32Maxnum

open Evidentc Evidentc.Ir

/-- `f x y` under `rne`, with `x` and `y` bound to the bit patterns. -/
def ev (f : FExpr → FExpr → FExpr) (x y : BitVec 32) : Option (BitVec 32) :=
  (f (.var "x") (.var "y")).evalWith Binary32.rne [] [("x", x), ("y", y)]

/-- C4's mutant: the NaN test with one constant, `selectLt a one r (selectLt one a r b)`. -/
def nanOrOneConst (a b r : FExpr) : FExpr := .selectLt a one r (.selectLt one a r b)

def maxNumOneConst (a b : FExpr) : FExpr := nanOrOneConst a b (.selectLt a b b a)

/-- C1: a NaN operand gives the other operand; two NaNs give `n`. -/
theorem c1 :
    ev maxNum 0x7FC00000 0x3F800000 = some 0x3F800000 ∧
    ev maxNum 0x3F800000 0x7FC00000 = some 0x3F800000 ∧
    ev minNum 0x7FC00000 0x3F800000 = some 0x3F800000 ∧
    ev minNum 0x3F800000 0x7FC00000 = some 0x3F800000 ∧
    ev maxNum 0x7FC00000 0x7FC00000 = some 0x7FC00000 ∧
    ev minNum 0x7FC00000 0x7FC00000 = some 0x7FC00000 := by
  decide +kernel

/-- C2: on two zeros, the first operand. -/
theorem c2 :
    ev maxNum 0x80000000 0x00000000 = some 0x80000000 ∧
    ev maxNum 0x00000000 0x80000000 = some 0x00000000 ∧
    ev minNum 0x80000000 0x00000000 = some 0x80000000 ∧
    ev minNum 0x00000000 0x80000000 = some 0x00000000 := by
  decide +kernel

/-- C3: `FExpr.max` and `FExpr.min` give the NaN `n` on `(n, 1.0)`; `maxNum` and `minNum`
give `1.0`. -/
theorem c3 :
    ev FExpr.max 0x7FC00000 0x3F800000 = some 0x7FC00000 ∧
    ev maxNum 0x7FC00000 0x3F800000 = some 0x3F800000 ∧
    ev FExpr.min 0x7FC00000 0x3F800000 = some 0x7FC00000 ∧
    ev minNum 0x7FC00000 0x3F800000 = some 0x3F800000 := by
  decide +kernel

/-- C4: with one constant, the NaN test takes `1.0` for a NaN: on `(1.0, 0.0)` the mutant's
`maxNum` gives `0.0`, not `maxNumSpec 1.0 0.0 = 1.0`. -/
theorem c4 :
    ev maxNumOneConst 0x3F800000 0x00000000 = some 0x00000000 ∧
    maxNumSpec 0x3F800000 0x00000000 = 0x3F800000 := by
  decide +kernel

/-- C5: the infinities. -/
theorem c5 :
    ev maxNum 0x7F800000 0x7FC00000 = some 0x7F800000 ∧
    ev maxNum 0xFF800000 0x3F800000 = some 0x3F800000 ∧
    ev minNum 0xFF800000 0x7FC00000 = some 0xFF800000 := by
  decide +kernel

end F32Maxnum
