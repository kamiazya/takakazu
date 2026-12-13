import F32ArrayProgram.Share

/-!
# A second consumer: the naive complex division (H8)

The quotient `(a + bi) / (c + di)` written naively, `re = (a·c + b·d) / (c·c + d·d)` and
`im = (b·c − a·d) / (c·c + d·d)`. The expressions are copied verbatim from
`ComplexPairs.divNaiveReProgram` and `divNaiveImProgram` of the experiment complex-pairs
(parameters `a`, `b`, `c`, `d`, `f32`, no declarations), which requires mathlib and is
therefore not imported. As two single-result programs the denominator `c·c + d·d` is computed
twice; as one `F32ArrayProgram` with results `[re, im]` its rewrite computes it once.
-/

namespace F32ArrayExp

open Evidentc Evidentc.Ir

def cv (n : String) : FExpr := .var n

def abcd : List (String × Ty) := [("a", .f32), ("b", .f32), ("c", .f32), ("d", .f32)]

def naiveDen : FExpr := .add (.mul (cv "c") (cv "c")) (.mul (cv "d") (cv "d"))

def naiveRe : FExpr := .div (.add (.mul (cv "a") (cv "c")) (.mul (cv "b") (cv "d"))) naiveDen
def naiveIm : FExpr := .div (.sub (.mul (cv "b") (cv "c")) (.mul (cv "a") (cv "d"))) naiveDen

/-- The copies of the two single-result programs. -/
def divNaiveRe : F32Program := ⟨abcd, [], [], naiveRe⟩
def divNaiveIm : F32Program := ⟨abcd, [], [], naiveIm⟩

/-- The quotient as one program with two results. -/
def divNaiveArray : F32ArrayProgram := ⟨abcd, [], [], [naiveRe, naiveIm]⟩

/-- 0 for a product, 1 for an addition or a subtraction, 2 for a division. -/
def opKind : FExpr → Nat
  | .mul .. => 0
  | .add .. | .sub .. => 1
  | .div .. => 2
  | _ => 3

/-- The numbers of products, of additions or subtractions, and of divisions in `es`. -/
def opCounts (es : List FExpr) : List Nat :=
  [0, 1, 2].map fun k => ((es.flatMap FExpr.subterms).filter (opKind · == k)).length

/-- Kernel-decided: the programs are checked; the rewrite binds `c·c + d·d` once, and has 6
products, 3 additions or subtractions and 2 divisions, against 8, 4 and 2 in the two
single-result programs together. -/
theorem divNaive_checked_counts :
    divNaiveArray.checked = true ∧ divNaiveRe.checked = true ∧ divNaiveIm.checked = true ∧
      divNaiveArray.rewrite.1.decls = [("cse_0", naiveDen)] ∧
      opCounts divNaiveArray.rewrite.1.shareable = [6, 3, 2] ∧
      opCounts [divNaiveRe.result, divNaiveIm.result] = [8, 4, 2] := by decide +kernel

/-- For every interface and arguments, the value of the program is `[re, im]`, the values of
the two single-result programs. -/
theorem divNaive_values {F : Type} (ops : Binary32Ops F) (args : List (BitVec 32 ⊕ F)) :
    divNaiveArray.evalWith ops args =
      (do pure [← divNaiveRe.evalWith ops args, ← divNaiveIm.evalWith ops args]) := by
  simp only [F32ArrayProgram.evalWith, F32Program.evalWith, divNaiveArray, divNaiveRe, divNaiveIm,
    eq_true (show (abcd.map (·.1)).Nodup by decide), ite_true]
  cases bindParams abcd args with
  | none => simp
  | some ef =>
    obtain ⟨env, fenv⟩ := ef
    simp [execStmts, execFDecls, naiveRe, naiveIm, naiveDen, cv, FExpr.evalWith]
    cases List.lookup "a" fenv <;> cases List.lookup "b" fenv <;> cases List.lookup "c" fenv <;>
      cases List.lookup "d" fenv <;> simp

/-- The rewritten program has the same value (from `F32ArrayProgram.rewrite_evalWith`). -/
theorem divNaive_rewrite_values {F : Type} (ops : Binary32Ops F) (args : List (BitVec 32 ⊕ F)) :
    divNaiveArray.rewrite.1.evalWith ops args =
      (do pure [← divNaiveRe.evalWith ops args, ← divNaiveIm.evalWith ops args]) := by
  rw [F32ArrayProgram.rewrite_evalWith, divNaive_values]

end F32ArrayExp
