import LeanNativeFrontend.M3.R3

/-!
# M3, phase 4 (Q5): R3 lowered to an `Ir.ArrayProgram`

The two words of each input are eight `u32` parameters (`hi` then `lo`), and the two words of
the result are the two results. Each `W2.add` is a wrapping `+` of the low words, and a wrapping
`+` of the high words plus the carry `select .lt lo x 1 0`, the unsigned comparison of
`W2.add`. Only existing IR constructs are used. As in R2, the refusal stays in the Lean function
`r3`: the program has no failure.
-/

namespace LeanNativeFrontend.M3

open LeanNativeFrontend.Models Evidentc

/-- The carry of a low sum `lo` whose first operand is `x`. -/
def carry (lo x : String) : Ir.Expr := .select .lt (.var lo) (.var x) (.lit 1) (.lit 0)

/-- R3 as an `Ir.ArrayProgram`: `((a + b) + c) + d` on pairs of words, result `[hi, lo]`. -/
def r3Program : Ir.ArrayProgram :=
  { params := ["a_hi", "a_lo", "b_hi", "b_lo", "c_hi", "c_lo", "d_hi", "d_lo"],
    body := [.decl "s1_lo" (.add (.var "a_lo") (.var "b_lo")),
      .decl "s1_hi" (.add (.add (.var "a_hi") (.var "b_hi")) (carry "s1_lo" "a_lo")),
      .decl "s2_lo" (.add (.var "s1_lo") (.var "c_lo")),
      .decl "s2_hi" (.add (.add (.var "s1_hi") (.var "c_hi")) (carry "s2_lo" "s1_lo")),
      .decl "s3_lo" (.add (.var "s2_lo") (.var "d_lo"))],
    results := [.add (.add (.var "s2_hi") (.var "d_hi")) (carry "s3_lo" "s2_lo"), .var "s3_lo"] }

/-- The arguments of `r3Program`: the two words of each input. -/
def W2.args (a b c d : W2) : List (BitVec 32) := [a.hi, a.lo, b.hi, b.lo, c.hi, c.lo, d.hi, d.lo]

/-- The program passes the existing check before lowering. -/
theorem r3Program_checked : r3Program.checked = true := by decide

/-- The program evaluates to the word realization `r3Word`, on every input. -/
theorem r3Program_eval (a b c d : W2) :
    r3Program.eval (W2.args a b c d) = some [(r3Word a b c d).hi, (r3Word a b c d).lo] := by
  simp [r3Program, carry, W2.args, r3Word, W2.add, Ir.ArrayProgram.eval, Ir.execStmts,
    Ir.Stmt.exec, Ir.paramEnv, Ir.Expr.eval, Ir.Env.lookup, Ir.CmpOp.apply]
  rfl

/-- On `Dom 64`, the words of `r3Word` stand for R1's value (read off `r3_agrees`). -/
theorem r3Word_val {a b c d : Int} (h : Dom 64 a b c d) :
    (r3Word (.ofInt a) (.ofInt b) (.ofInt c) (.ofInt d)).val = sum4 a b c d := by
  have e := r3_agrees h
  rw [r3, ite_eq_left h, Option.some.injEq] at e
  exact e

/-- **The program agrees with R1 on R3's stated domain**: on the encoded inputs, it returns
two words that stand for `sum4 a b c d`. -/
theorem r3Program_agrees {a b c d : Int} (h : Dom 64 a b c d) :
    ∃ w : W2, r3Program.eval (W2.args (.ofInt a) (.ofInt b) (.ofInt c) (.ofInt d)) = some [w.hi, w.lo] ∧
      w.val = sum4 a b c d :=
  ⟨_, r3Program_eval .., r3Word_val h⟩

/--
info: LeanNativeFrontend.M3.r3Program_agrees {a b c d : Int} (h : Dom 64 a b c d) :
  ∃ w,
    r3Program.eval ((W2.ofInt a).args (W2.ofInt b) (W2.ofInt c) (W2.ofInt d)) = some [w.hi, w.lo] ∧ w.val = sum4 a b c d
-/
#guard_msgs in
#check r3Program_agrees

end LeanNativeFrontend.M3
