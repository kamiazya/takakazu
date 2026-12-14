import LimbFloat.Agree
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# `mulWords` as a program of the evidentc IR

`mulProg` is `mulWords` written as a program of the `u32` IR (`Evidentc.Ir.ArrayProgram`): four
parameters, the upper and the lower word of each operand, and two result words, the upper and
the lower word of the product. The product of the significands is the body of
`ExactRational.mul2Prog` of experiments/exact-rational, reused as it is (its declarations
`ExactRational.mul2Decls` and its four result expressions), on the variables `a0`, `a1`, `b0`,
`b1` that this program declares.

`mulProg_eval`: on every list of four argument words, the program returns the two words of
`mulWords` (through `exec_sigDecls`, `exec_product` and `exec_roundDecls`, the three parts of its body). With the lowering theorems of evidentc (`Ir.ArrayProgram.toRust?_eval`,
`Ir.ArrayProgram.toWgsl?_eval`), the Rust and the WGSL AST return them too (`targets_eval`).
-/

namespace LimbFloat

open Evidentc Evidentc.Ir Evidentc.Ir.U64 ExactRational

def mulParams : List String := ["a_hi", "a_lo", "b_hi", "b_lo"]

/-- `t` when `x == 0`, else `f`. -/
def isZeroExpr (x t f : Expr) : Expr := .select .eq x (.lit 0) t f

/-- The first declarations of `mulProg`: the significands with their implicit leading bit, in
two words each (`a0`, `a1` and `b0`, `b1`, lower first), under the names that
`ExactRational.mul2Decls` reads. -/
def sigDecls : List Stmt :=
  [.decl "a0" (.var "a_lo"),
   .decl "a1" (.add (.and (.var "a_hi") (.lit 0xFFFFF)) (.lit 0x100000)),
   .decl "b0" (.var "b_lo"),
   .decl "b1" (.add (.and (.var "b_hi") (.lit 0xFFFFF)) (.lit 0x100000))]

/-- The four words `w0` to `w3` of the product, lower first: the four result expressions of
`ExactRational.mul2Prog`, after its declarations `ExactRational.mul2Decls`. -/
def wordDecls : List Stmt :=
  [.decl "w0" (.mul (.var "a0") (.var "b0")),
   .decl "w1" (.add (.var "p1") (.var "q0")),
   .decl "w2" (.add (.var "t2") (.var "c1")),
   .decl "w3" (.add (.var "q2") (.var "c2"))]

/-- The other declarations: the bit `nb`; the normalized words `m0` to `m3`; the quotient
`qhi`, `qlo`, the sticky word `st`, the increment `inc` and the rounded significand `rhi`,
`rlo`; and the exponent `ex`. -/
def roundDecls : List Stmt :=
  [.decl "nb" (.shr (.var "w3") 9),
   .decl "m0" (isZeroExpr (.var "nb") (.shl (.var "w0") 1) (.var "w0")),
   .decl "m1" (isZeroExpr (.var "nb") (.add (.shl (.var "w1") 1) (.shr (.var "w0") 31)) (.var "w1")),
   .decl "m2" (isZeroExpr (.var "nb") (.add (.shl (.var "w2") 1) (.shr (.var "w1") 31)) (.var "w2")),
   .decl "m3" (isZeroExpr (.var "nb") (.add (.shl (.var "w3") 1) (.shr (.var "w2") 31)) (.var "w3")),
   .decl "qlo" (.add (.shr (.var "m1") 21) (.shl (.var "m2") 11)),
   .decl "qhi" (.add (.shr (.var "m2") 21) (.shl (.var "m3") 11)),
   .decl "st" (isZeroExpr (.var "m0")
     (isZeroExpr (.and (.var "m1") (.lit 0xFFFFF)) (.lit 0) (.lit 1)) (.lit 1)),
   .decl "inc" (isZeroExpr (.and (.shr (.var "m1") 20) (.lit 1)) (.lit 0)
     (isZeroExpr (.var "st") (.and (.var "qlo") (.lit 1)) (.lit 1))),
   .decl "rlo" (.add (.var "qlo") (.var "inc")),
   .decl "rhi" (.add (.var "qhi") (.select .lt (.var "rlo") (.var "inc") (.lit 1) (.lit 0))),
   .decl "ex" (.add (.add (.add (.and (.shr (.var "a_hi") 20) (.lit 0x7FF))
     (.and (.shr (.var "b_hi") 20) (.lit 0x7FF))) (.var "nb")) (.lit 0xFFFFFC00))]

/-- The two result words: the upper word (exponent, upper word of the significand and sign,
added), and the lower word. -/
def mulResults : List Expr := [
  .add (.add (.shl (.var "ex") 20) (.var "rhi"))
    (.shl (.add (.shr (.var "a_hi") 31) (.shr (.var "b_hi") 31)) 31),
  .var "rlo"]

/-- The product of two binary64 bit patterns in the domain, each as its upper and lower word:
the upper and the lower word of the product. -/
def mulProg : ArrayProgram :=
  ⟨mulParams, sigDecls ++ ((mul2Decls ++ wordDecls) ++ roundDecls), mulResults⟩

/-- The declarations of the significands, from the parameters. -/
theorem exec_sigDecls (a_hi a_lo b_hi b_lo : BitVec 32) :
    execStmts (paramEnv mulParams [a_hi, a_lo, b_hi, b_lo]) sigDecls =
      some (("b1", true, (b_hi &&& (0xFFFFF : BitVec 32)) + (0x100000 : BitVec 32)) ::
        ("b0", true, b_lo) ::
        ("a1", true, (a_hi &&& (0xFFFFF : BitVec 32)) + (0x100000 : BitVec 32)) ::
        ("a0", true, a_lo) :: paramEnv mulParams [a_hi, a_lo, b_hi, b_lo]) := by
  simp [sigDecls, mulParams, execStmts, Stmt.exec, Expr.eval, paramEnv, Env.lookup]

/-- From an environment where `a0`, `a1`, `b0`, `b1` hold four words, the declarations of
`ExactRational.mul2Prog` and the four words of the product leave the four limbs of
`ExactRational.mul2Words` in `w0` to `w3`, and `a_hi` and `b_hi` as they were. -/
theorem exec_product (e0 : Env) (a_hi b_hi x0 x1 y0 y1 : BitVec 32)
    (ha : e0.lookup "a_hi" = some (false, a_hi)) (hb : e0.lookup "b_hi" = some (false, b_hi)) :
    ∃ rest : Env,
      execStmts (("b1", true, y1) :: ("b0", true, y0) :: ("a1", true, x1) :: ("a0", true, x0) :: e0)
          (mul2Decls ++ wordDecls) =
        some (("w3", true, (mul2Words x0 x1 y0 y1).getD 3 0) ::
          ("w2", true, (mul2Words x0 x1 y0 y1).getD 2 0) ::
          ("w1", true, (mul2Words x0 x1 y0 y1).getD 1 0) ::
          ("w0", true, (mul2Words x0 x1 y0 y1).getD 0 0) :: rest) ∧
      rest.lookup "a_hi" = some (false, a_hi) ∧ rest.lookup "b_hi" = some (false, b_hi) := by
  simp [wordDecls, mul2Decls, execStmts, Stmt.exec, Expr.eval,
    Env.lookup, carryExpr, CmpOp.apply, eval_mulHiExpr, mul2Words, carry, ha, hb]
  -- Under Lean v4.36.0 `simp` stops at the existential, with words that it does not close as
  -- equal to themselves; they are closed by `rfl` (or `congr`), the environment is the witness
  -- and its lookups are closed by `simp`.
  apply Exists.intro
  and_intros
  all_goals first | (simp [Env.lookup, ha, hb]; done) | rfl | congr

/-- From an environment where `w0` to `w3` hold four words and `a_hi` and `b_hi` the upper
words of the operands, the other declarations and the results give the two words that
`mulWords` forms from the rounding of those four words. -/
theorem exec_roundDecls (rest : Env) (a_hi b_hi p0 p1 p2 p3 : BitVec 32)
    (ha : rest.lookup "a_hi" = some (false, a_hi)) (hb : rest.lookup "b_hi" = some (false, b_hi)) :
    (execStmts (("w3", true, p3) :: ("w2", true, p2) :: ("w1", true, p1) :: ("w0", true, p0) :: rest)
        roundDecls).bind (fun env => mulResults.mapM (·.eval env)) =
      some [((((a_hi >>> 20) &&& (0x7FF : BitVec 32)) + ((b_hi >>> 20) &&& (0x7FF : BitVec 32)) +
            (roundWords p3 p2 p1 p0).2.2 + (0xFFFFFC00 : BitVec 32)) <<< 20) +
          (roundWords p3 p2 p1 p0).1 + (((a_hi >>> 31) + (b_hi >>> 31)) <<< 31),
        (roundWords p3 p2 p1 p0).2.1] := by
  simp [roundDecls, mulResults, isZeroExpr, execStmts, Stmt.exec, Expr.eval, Env.lookup, ha, hb,
    CmpOp.apply, roundWords, roundNorm, eqSel, ltSel]
  -- Under Lean v4.36.0 `simp` leaves a word that it does not close as equal to itself.
  first | rfl | congr

/-- `mulProg` returns the two words of `mulWords`, on every list of 4 arguments. -/
theorem mulProg_eval (a_hi a_lo b_hi b_lo : BitVec 32) :
    mulProg.eval [a_hi, a_lo, b_hi, b_lo] =
      some [(mulWords a_hi a_lo b_hi b_lo).1, (mulWords a_hi a_lo b_hi b_lo).2] := by
  have ha : (paramEnv mulParams [a_hi, a_lo, b_hi, b_lo]).lookup "a_hi" = some (false, a_hi) := by
    simp [mulParams, paramEnv, Env.lookup]
  have hb : (paramEnv mulParams [a_hi, a_lo, b_hi, b_lo]).lookup "b_hi" = some (false, b_hi) := by
    simp [mulParams, paramEnv, Env.lookup]
  obtain ⟨rest, hexec, ha', hb'⟩ := exec_product _ a_hi b_hi a_lo
    ((a_hi &&& (0xFFFFF : BitVec 32)) + (0x100000 : BitVec 32)) b_lo
    ((b_hi &&& (0xFFFFF : BitVec 32)) + (0x100000 : BitVec 32)) ha hb
  have hnd : mulParams.Nodup ∧ [a_hi, a_lo, b_hi, b_lo].length = mulParams.length :=
    ⟨by decide, rfl⟩
  show (if mulParams.Nodup ∧ [a_hi, a_lo, b_hi, b_lo].length = mulParams.length then
      (execStmts (paramEnv mulParams [a_hi, a_lo, b_hi, b_lo])
        (sigDecls ++ ((mul2Decls ++ wordDecls) ++ roundDecls))).bind
        (fun env => mulResults.mapM (·.eval env))
    else none) = _
  rw [if_pos hnd, execStmts_append, exec_sigDecls, Option.bind_some, execStmts_append, hexec,
    Option.bind_some, exec_roundDecls rest a_hi b_hi _ _ _ _ ha' hb']
  rfl

/-! ## Lowerings -/

theorem mulProg_checked : mulProg.checked = true := by decide +kernel

def rustFn : Rust.ArrayFnDef := mulProg.toRust "mul_f64_words"
def wgslFn : Wgsl.ArrayFnDef := mulProg.toWgsl "mul_f64_words"

/-- The program passes the IR check, so its Rust and its WGSL AST return what the program
returns on every list of arguments (`Ir.ArrayProgram.toRust?_eval`,
`Ir.ArrayProgram.toWgsl?_eval`), and the WGSL AST has no arithmetic on const-expressions
(`Ir.ArrayProgram.toWgsl?_noConstArith`). -/
theorem targets_eval (args : List (BitVec 32)) :
    rustFn.eval args = mulProg.eval args ∧ wgslFn.eval args = mulProg.eval args ∧
      wgslFn.noConstArith = true :=
  ⟨mulProg.toRust?_eval _ _ (by unfold ArrayProgram.toRust?; rw [if_pos mulProg_checked]; rfl) args,
    mulProg.toWgsl?_eval _ _ (by unfold ArrayProgram.toWgsl?; rw [if_pos mulProg_checked]; rfl) args,
    mulProg.toWgsl?_noConstArith _ _
      (by unfold ArrayProgram.toWgsl?; rw [if_pos mulProg_checked]; rfl)⟩

/-- End to end, for the ASTs that are printed: on operands in the domain, the Rust AST and the
WGSL AST, called on the two halves of each operand, return the same two words, and these two
words joined are the encoding of the model's binary64 product, rounded to nearest with ties to
even. -/
theorem targets_agree {a b : BitVec 64} (h : InDomain a b) :
    ∃ r_hi r_lo : BitVec 32,
      rustFn.eval [hi a, lo a, hi b, lo b] = some [r_hi, r_lo] ∧
      wgslFn.eval [hi a, lo a, hi b, lo b] = some [r_hi, r_lo] ∧
      (r_hi ++ r_lo).toNat = BinaryFormat.encode BinaryFormat.binary64
        (BinaryFormat.mul BinaryFormat.binary64 .nearestEven (dec a) (dec b)) :=
  ⟨_, _, by rw [(targets_eval _).1, mulProg_eval], by rw [(targets_eval _).2.1, mulProg_eval],
    mulBits_agrees h⟩

end LimbFloat
