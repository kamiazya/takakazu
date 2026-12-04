import IntegerSqrt.Model
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The square root of a `u32` in the IR

`isqrtProgram` is the digit recurrence of `IntegerSqrt.isqrtBits` over `u32` words, as a program
of the evidentc IR with one constant-bound loop of 16 iterations:

```
r = 0; bit = 32768
for _k in 0..16 { t = r + bit; r = if n < t * t { r } else { t }; bit = bit >> 1 }
```

There is no division and no branch (the choice is a `select`). No operation wraps on any input:
the candidate `t = r + bit` is at most `65535`, so `t * t ≤ 4294836225 < 2^32`; `(r + 1)²`,
which is `2^32` for `n ≥ 65535²`, is never computed. `isqrtProgram_eval` proves that the program
returns `isqrt n` on every word `n`, `u32::MAX` included, and `isqrtProgram_spec` states the
result by its specification `r² ≤ n < (r + 1)²` over the natural numbers. The lowering theorems
of evidentc carry both to the Rust and WGSL ASTs (`isqrtRust_eval`, `isqrtWgsl_eval`).

`isqrtProgramOf steps` is the same program with another iteration count, for the negative
control with 15 iterations (`IntegerSqrt.Controls`).
-/

namespace IntegerSqrt

open Evidentc Evidentc.Ir

/-- One step on words: the candidate `r + b` replaces `r` unless its square is above `n`. -/
def stepWord (n b r : BitVec 32) : BitVec 32 := if n.ult ((r + b) * (r + b)) then r else r + b

/-- The words `(bit, r)` after `m` iterations. -/
def wordIter (n : BitVec 32) : Nat → BitVec 32 × BitVec 32
  | 0 => (32768, 0)
  | m + 1 => ((wordIter n m).1 >>> 1, stepWord n (wordIter n m).1 (wordIter n m).2)

/-- After `m ≤ 16` iterations: `bit` is `2^(15 - m)` (`0` after the last), the partial root
leaves room for the remaining bits, and the remaining steps of the recurrence on natural
numbers end where 16 steps from `0` end. Nothing wraps on the way. -/
theorem wordIter_inv (n : BitVec 32) : ∀ m, m ≤ 16 →
    (wordIter n m).1.toNat = 2 ^ (16 - m) / 2 ∧ (wordIter n m).2.toNat + 2 ^ (16 - m) ≤ 65536 ∧
      isqrtBits n.toNat (16 - m) (wordIter n m).2.toNat = isqrtBits n.toNat 16 0
  | 0, _ => by simp [wordIter]
  | m + 1, hm => by
    obtain ⟨hb, hr, hi⟩ := wordIter_inv n m (by omega)
    simp only [wordIter]
    generalize (wordIter n m).1 = b at hb hr hi ⊢
    generalize (wordIter n m).2 = r at hb hr hi ⊢
    obtain ⟨j, hj⟩ : ∃ j, 16 - m = j + 1 := ⟨15 - m, by omega⟩
    have hj' : 16 - (m + 1) = j := by omega
    rw [hj] at hb hr hi
    rw [hj']
    have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    rw [hp] at hb hr
    have hb' : b.toNat = 2 ^ j := by omega
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hsum : (r + b).toNat = r.toNat + 2 ^ j := by rw [BitVec.toNat_add, hb']; omega
    have hsq : ((r + b) * (r + b)).toNat = (r.toNat + 2 ^ j) * (r.toNat + 2 ^ j) := by
      rw [BitVec.toNat_mul, hsum]
      apply Nat.mod_eq_of_lt
      calc (r.toNat + 2 ^ j) * (r.toNat + 2 ^ j) ≤ 65535 * 65535 :=
            Nat.mul_le_mul (by omega) (by omega)
        _ < 2 ^ 32 := by decide
    refine ⟨?_, ?_, ?_⟩
    · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hb']
    · unfold stepWord
      split <;> omega
    · rw [← hi, isqrtBits]
      congr 1
      simp only [stepWord, BitVec.ult_eq_decide, hsq, decide_eq_true_eq]
      by_cases h : n.toNat < (r.toNat + 2 ^ j) * (r.toNat + 2 ^ j)
      · rw [if_pos h, if_neg (by omega)]
      · rw [if_neg h, if_pos (by omega), hsum]

/-- 16 iterations leave the square root, as a number. -/
theorem wordIter_toNat (n : BitVec 32) : (wordIter n 16).2.toNat = isqrt n.toNat := by
  have h := (wordIter_inv n 16 (Nat.le_refl 16)).2.2
  rw [isqrtBits_u32 n.toNat n.isLt] at h
  exact h

/-! ## The program -/

/-- The body of the loop: `t = r + bit; r = if n < t * t { r } else { t }; bit = bit >> 1`. It
reads the radicand as the variable `n`. -/
def isqrtBody : List Stmt := [
  .decl "t" (.add (.var "r") (.var "bit")),
  .assign "r" (.select .lt (.var "n") (.mul (.var "t") (.var "t")) (.var "r") (.var "t")),
  .assign "bit" (.shr (.var "bit") 1)]

/-- The declarations before the loop: the partial root and the bit. -/
def isqrtInit : List Stmt := [.decl "r" (.lit 0), .decl "bit" (.lit 32768)]

/-- The program with `steps` iterations. -/
def isqrtProgramOf (steps : Nat) : Program where
  params := ["n"]
  body := isqrtInit ++ [.loop "_k" steps isqrtBody]
  result := .var "r"

/-- The square root of a `u32`: 16 iterations. -/
def isqrtProgram : Program := isqrtProgramOf 16

theorem isqrtProgram_checked : isqrtProgram.checked = true := by decide

/-- One iteration of the loop, on an environment whose innermost bindings are `bit` and `r` and
in which `n` is bound further out. -/
theorem isqrt_iter (E : Env) (mu : Bool) (n b r : BitVec 32) (hE : E.lookup "n" = some (mu, n))
    (k : Nat) :
    loopIter "_k" isqrtBody k (("bit", true, b) :: ("r", true, r) :: E) =
      some (("bit", true, b >>> 1) :: ("r", true, stepWord n b r) :: E) := by
  simp [loopIter, isqrtBody, execStmts, Stmt.exec, Expr.eval, Env.lookup, Env.set, hE, stepWord,
    CmpOp.apply, dropScope]
  rw [show E.length + 2 - E.length = 2 by omega]
  rfl

/-- `m` iterations of the loop leave `wordIter n m`. -/
theorem isqrt_loop (E : Env) (mu : Bool) (n : BitVec 32) (hE : E.lookup "n" = some (mu, n)) :
    ∀ m, forRange (loopIter "_k" isqrtBody) m (("bit", true, 32768) :: ("r", true, 0) :: E) =
      some (("bit", true, (wordIter n m).1) :: ("r", true, (wordIter n m).2) :: E)
  | 0 => rfl
  | m + 1 => by
    rw [forRange_succ, isqrt_loop E mu n hE m, Option.some_bind, isqrt_iter E mu n _ _ hE m]
    rfl

/-- The program with `steps` iterations returns the partial root after `steps` iterations. -/
theorem isqrtProgramOf_eval (steps : Nat) (n : BitVec 32) :
    (isqrtProgramOf steps).eval [n] = some (wordIter n steps).2 := by
  have hl : forRange (fun k e => (execStmts (("_k", false, BitVec.ofNat 32 k) :: e) isqrtBody).map
      (dropScope e)) steps [("bit", true, 32768), ("r", true, 0), ("n", false, n)] = _ :=
    isqrt_loop [("n", false, n)] false n (by simp [Env.lookup]) steps
  simp [Program.eval, isqrtProgramOf, isqrtInit, execStmts, Stmt.exec, paramEnv, Expr.eval,
    Env.lookup]
  simp only [BitVec.ofNat_eq_ofNat] at hl
  rw [hl]
  rfl

/-- **The program returns the integer square root of every `u32`**, `u32::MAX` included. -/
theorem isqrtProgram_eval (n : BitVec 32) :
    isqrtProgram.eval [n] = some (BitVec.ofNat 32 (isqrt n.toNat)) := by
  rw [isqrtProgram, isqrtProgramOf_eval, ← wordIter_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The same by the specification, over the natural numbers: the result `r` has
`r² ≤ n < (r + 1)²`, and `r ≤ 65535`. -/
theorem isqrtProgram_spec (n : BitVec 32) :
    ∃ r, isqrtProgram.eval [n] = some r ∧ r.toNat * r.toNat ≤ n.toNat ∧
      n.toNat < (r.toNat + 1) * (r.toNat + 1) ∧ r.toNat ≤ 65535 := by
  refine ⟨(wordIter n 16).2, isqrtProgramOf_eval 16 n, ?_⟩
  rw [wordIter_toNat]
  have := isqrt_u32_lt n.toNat n.isLt
  exact ⟨(isqrt_spec _).1, (isqrt_spec _).2, by omega⟩

/-! ## Rust and WGSL -/

def isqrtFnName : String := "isqrt_u32"

def isqrtRust : Rust.U32FnDef := isqrtProgram.toRust isqrtFnName
def isqrtWgsl : Wgsl.U32FnDef := isqrtProgram.toWgsl isqrtFnName

theorem isqrtProgram_toRust? : isqrtProgram.toRust? isqrtFnName = .ok isqrtRust := by
  unfold Ir.Program.toRust?; rw [if_pos isqrtProgram_checked]; rfl

theorem isqrtProgram_toWgsl? : isqrtProgram.toWgsl? isqrtFnName = .ok isqrtWgsl := by
  unfold Ir.Program.toWgsl?; rw [if_pos isqrtProgram_checked]; rfl

/-- The Rust AST returns the integer square root of every `u32`. -/
theorem isqrtRust_eval (n : BitVec 32) :
    isqrtRust.eval [n] = some (BitVec.ofNat 32 (isqrt n.toNat)) := by
  rw [isqrtProgram.toRust?_eval isqrtFnName isqrtRust isqrtProgram_toRust?, isqrtProgram_eval]

/-- The WGSL AST returns the integer square root of every `u32`. -/
theorem isqrtWgsl_eval (n : BitVec 32) :
    isqrtWgsl.eval [n] = some (BitVec.ofNat 32 (isqrt n.toNat)) := by
  rw [isqrtProgram.toWgsl?_eval isqrtFnName isqrtWgsl isqrtProgram_toWgsl?, isqrtProgram_eval]

/-- No `+` or `*` of the WGSL AST is a const-expression. -/
theorem isqrtWgsl_noConstArith : isqrtWgsl.noConstArith = true :=
  isqrtProgram.toWgsl?_noConstArith isqrtFnName isqrtWgsl isqrtProgram_toWgsl?

end IntegerSqrt
