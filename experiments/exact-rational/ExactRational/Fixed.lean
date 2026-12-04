import ExactRational.Limbs
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# Instances with a fixed number of limbs, as programs of the evidentc IR

The operations of `ExactRational.Limbs` are recursions over lists of any length. A target
without a heap and without loops of unknown length (WGSL) cannot run them; it can run an
instance for a fixed number of limbs, written out. This module gives two such instances as
programs of the evidentc IR over `u32` parameters, one program per limb of the result, since
an IR program returns one word:

* `add4`: the sum of two numbers of 4 limbs, as 4 limbs (`add4_0` ... `add4_3`) and the final
  carry (`add4_carry`, `0` or `1`), which reports that the sum does not fit 4 limbs;
* `mul2`: the product of two numbers of 2 limbs, as 4 limbs (`mul2_0` ... `mul2_3`). The
  product of two numbers below `2^64` is below `2^128`, so it always fits and there is nothing
  to report.

`add4_eval` and `mul2_eval` prove that, on every argument list, the programs return the limbs
of the model: `Limbs.addC` on the two lists of 4 limbs, and a list of 4 limbs whose number is
the product (`toNat_mul2Words`), so that its normal form is `Limbs.mul` of the two lists
(`norm_mul2Words`). The lowering theorems of evidentc (`Ir.Program.toRust?_eval`,
`Ir.Program.toWgsl?_eval`) carry this to the Rust and WGSL ASTs (`rust_eval`, `wgsl_eval`).

The carry of a sum is the comparison `x + y < x` (`Evidentc.Ir.U64.carryExpr`) and the upper
word of a product is built from 16-bit halves (`Evidentc.Ir.U64.mulHiExpr`), both from the
shared library with their proofs (`Evidentc.Ir.U64.eval_mulHiExpr`).
-/

namespace ExactRational

open Evidentc Evidentc.Ir Evidentc.Ir.U64 Limbs

/-! ## `add4` -/

def add4Params : List String := ["a0", "a1", "a2", "a3", "b0", "b1", "b2", "b3"]

/-- The carries, in the order of use: `c1`, the carry of `a0 + b0` into limb `1`; then, for
each further limb `i`, `u_i`, the carry of `a_i + b_i`, and the carry into limb `i + 1`,
`c_{i+1} = u_i + carry (a_i + b_i) c_i` (at most one of the two is `1`). -/
def add4Decls : List Stmt := [
  .decl "c1" (carryExpr (.var "a0") (.var "b0")),
  .decl "u1" (carryExpr (.var "a1") (.var "b1")),
  .decl "c2" (.add (.var "u1") (carryExpr (.add (.var "a1") (.var "b1")) (.var "c1"))),
  .decl "u2" (carryExpr (.var "a2") (.var "b2")),
  .decl "c3" (.add (.var "u2") (carryExpr (.add (.var "a2") (.var "b2")) (.var "c2"))),
  .decl "u3" (carryExpr (.var "a3") (.var "b3")),
  .decl "c4" (.add (.var "u3") (carryExpr (.add (.var "a3") (.var "b3")) (.var "c3")))]

/-- One program per limb of the sum, each with the carries it needs, and the final carry. -/
def add4Fns : List (String × Program) := [
  ("add4_0", ⟨add4Params, [],
    .add (.var "a0") (.var "b0")⟩),
  ("add4_1", ⟨add4Params, (add4Decls.take 1),
    .add (.add (.var "a1") (.var "b1")) (.var "c1")⟩),
  ("add4_2", ⟨add4Params, (add4Decls.take 3),
    .add (.add (.var "a2") (.var "b2")) (.var "c2")⟩),
  ("add4_3", ⟨add4Params, (add4Decls.take 5),
    .add (.add (.var "a3") (.var "b3")) (.var "c3")⟩),
  ("add4_carry", ⟨add4Params, add4Decls,
    .var "c4"⟩)]

/-- The five limbs that the programs of `add4` return, over words. -/
def add4Words (a0 a1 a2 a3 b0 b1 b2 b3 : Limb) : List Limb :=
  let c1 := carry a0 b0
  let c2 := carry a1 b1 + carry (a1 + b1) c1
  let c3 := carry a2 b2 + carry (a2 + b2) c2
  let c4 := carry a3 b3 + carry (a3 + b3) c3
  [a0 + b0, a1 + b1 + c1, a2 + b2 + c2, a3 + b3 + c3, c4]

theorem carry_zero (x : Limb) : carry x 0#32 = 0#32 := by
  have h : ¬ ((x + 0#32).ult x = true) := by
    rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_add]
    have := x.isLt; have : (0#32 : Limb).toNat = 0 := rfl
    omega
  rw [carry, if_neg h]; rfl

/-- The words of `add4` are the model's sum with a carry (`Limbs.addC`). -/
theorem add4Words_eq (a0 a1 a2 a3 b0 b1 b2 b3 : Limb) :
    add4Words a0 a1 a2 a3 b0 b1 b2 b3 = addC [a0, a1, a2, a3] [b0, b1, b2, b3] 0 := by
  simp [add4Words, addC, addCarry, carry_zero]

/-- The five programs of `add4` return, in order, the five limbs of the model's sum with a
carry (`Limbs.addC`), on every argument list. -/
theorem add4_eval (a0 a1 a2 a3 b0 b1 b2 b3 : Limb) :
    add4Fns.map (fun f => f.2.eval [a0, a1, a2, a3, b0, b1, b2, b3]) =
      (addC [a0, a1, a2, a3] [b0, b1, b2, b3] 0).map some := by
  rw [← add4Words_eq]
  simp [add4Fns, add4Decls, add4Params, Program.eval, execStmts, Stmt.exec, Expr.eval, paramEnv,
    Env.lookup, carryExpr, CmpOp.apply, add4Words, carry]

/-! ## `mul2` -/

def mul2Params : List String := ["a0", "a1", "b0", "b1"]

/-- The declarations of the product, in the order of use: the rows `a · b0 = (a0 * b0, p1, p2)`
and `a · b1 = (q0, q1, q2)`, and the carries of the sum of the first row, shifted down one
limb, and the second. -/
def mul2Decls : List Stmt := [
  .decl "k1" (mulHiExpr (.var "a0") (.var "b0")),
  .decl "p1" (.add (.mul (.var "a1") (.var "b0")) (.var "k1")),
  .decl "q0" (.mul (.var "a0") (.var "b1")),
  .decl "p2" (.add (mulHiExpr (.var "a1") (.var "b0")) (carryExpr (.mul (.var "a1") (.var "b0")) (.var "k1"))),
  .decl "j1" (mulHiExpr (.var "a0") (.var "b1")),
  .decl "q1" (.add (.mul (.var "a1") (.var "b1")) (.var "j1")),
  .decl "c1" (carryExpr (.var "p1") (.var "q0")),
  .decl "t2" (.add (.var "p2") (.var "q1")),
  .decl "q2" (.add (mulHiExpr (.var "a1") (.var "b1")) (carryExpr (.mul (.var "a1") (.var "b1")) (.var "j1"))),
  .decl "d2" (carryExpr (.var "p2") (.var "q1")),
  .decl "c2" (.add (.var "d2") (carryExpr (.var "t2") (.var "c1")))]

def mul2Fns : List (String × Program) := [
  ("mul2_0", ⟨mul2Params, [],
    .mul (.var "a0") (.var "b0")⟩),
  ("mul2_1", ⟨mul2Params, (mul2Decls.take 3),
    .add (.var "p1") (.var "q0")⟩),
  ("mul2_2", ⟨mul2Params, (mul2Decls.take 8),
    .add (.var "t2") (.var "c1")⟩),
  ("mul2_3", ⟨mul2Params, mul2Decls,
    .add (.var "q2") (.var "c2")⟩)]

/-- The four limbs that the programs of `mul2` return, over words. -/
def mul2Words (a0 a1 b0 b1 : Limb) : List Limb :=
  let k1 := mulHi a0 b0
  let p1 := a1 * b0 + k1
  let p2 := mulHi a1 b0 + carry (a1 * b0) k1
  let q0 := a0 * b1
  let j1 := mulHi a0 b1
  let q1 := a1 * b1 + j1
  let q2 := mulHi a1 b1 + carry (a1 * b1) j1
  let c1 := carry p1 q0
  let t2 := p2 + q1
  let c2 := carry p2 q1 + carry t2 c1
  [a0 * b0, p1 + q0, t2 + c1, q2 + c2]

/-- The four programs of `mul2` return, in order, the limbs `mul2Words`, on every argument
list. -/
theorem mul2_eval (a0 a1 b0 b1 : Limb) :
    mul2Fns.map (fun f => f.2.eval [a0, a1, b0, b1]) = (mul2Words a0 a1 b0 b1).map some := by
  simp [mul2Fns, mul2Decls, mul2Params, Program.eval, execStmts, Stmt.exec, Expr.eval,
    paramEnv, Env.lookup, carryExpr, CmpOp.apply, eval_mulHiExpr, mul2Words, carry]

/-- The limbs of `mul2` are the product: the product of two numbers of 2 limbs, exactly, in 4
limbs. -/
theorem toNat_mul2Words (a0 a1 b0 b1 : Limb) :
    toNat (mul2Words a0 a1 b0 b1) = toNat [a0, a1] * toNat [b0, b1] := by
  -- the rows, by the model's multiplication by a limb
  have r0 : mulLimb [a0, a1] b0 0 =
      [a0 * b0, a1 * b0 + mulHi a0 b0, mulHi a1 b0 + carry (a1 * b0) (mulHi a0 b0)] := by
    simp [mulLimb, carry_zero]
  have r1 : mulLimb [a0, a1] b1 0 =
      [a0 * b1, a1 * b1 + mulHi a0 b1, mulHi a1 b1 + carry (a1 * b1) (mulHi a0 b1)] := by
    simp [mulLimb, carry_zero]
  have h0 := toNat_mulLimb [a0, a1] b0 0
  have h1 := toNat_mulLimb [a0, a1] b1 0
  rw [r0] at h0
  rw [r1] at h1
  -- the sum of the upper limbs of the first row and the second row
  generalize hp1 : a1 * b0 + mulHi a0 b0 = p1 at *
  generalize hp2 : mulHi a1 b0 + carry (a1 * b0) (mulHi a0 b0) = p2 at *
  generalize hq0 : a0 * b1 = q0 at *
  generalize hq1 : a1 * b1 + mulHi a0 b1 = q1 at *
  generalize hq2 : mulHi a1 b1 + carry (a1 * b1) (mulHi a0 b1) = q2 at *
  have hs := toNat_addC [p1, p2] [q0, q1, q2] 0 (by decide)
  have es : addC [p1, p2] [q0, q1, q2] 0 =
      [p1 + q0, p2 + q1 + carry p1 q0, q2 + (carry p2 q1 + carry (p2 + q1) (carry p1 q0)),
        carry q2 (carry p2 q1 + carry (p2 + q1) (carry p1 q0))] := by
    simp [addC, addCarry, carry_zero]
  rw [es] at hs
  have hw : mul2Words a0 a1 b0 b1 =
      [a0 * b0, p1 + q0, p2 + q1 + carry p1 q0,
        q2 + (carry p2 q1 + carry (p2 + q1) (carry p1 q0))] := by
    simp only [mul2Words, hp1, hp2, hq0, hq1, hq2]
  rw [hw]
  -- the last carry is zero: the product is below 2^128
  have hA : toNat [a0, a1] < 2 ^ 64 := toNat_lt [a0, a1]
  have hB : toNat [b0, b1] < 2 ^ 64 := toNat_lt [b0, b1]
  have hAB := Nat.mul_lt_mul_of_lt_of_lt hA hB
  have hprod : toNat [a0, a1] * toNat [b0, b1] =
      toNat [a0, a1] * b0.toNat + 2 ^ 32 * (toNat [a0, a1] * b1.toNat) := by
    simp only [toNat_cons, toNat_nil, Nat.mul_add, Nat.mul_zero, Nat.add_zero, Nat.mul_left_comm]
  have := (a0 * b0).isLt; have := (p1 + q0).isLt; have := (p2 + q1 + carry p1 q0).isLt
  have := (q2 + (carry p2 q1 + carry (p2 + q1) (carry p1 q0))).isLt
  have := p1.isLt; have := p2.isLt; have := q0.isLt; have := q1.isLt; have := q2.isLt
  rw [hprod]
  rw [hprod] at hAB
  generalize toNat [a0, a1] * b0.toNat = X at *
  generalize toNat [a0, a1] * b1.toNat = Y at *
  simp only [toNat_cons, toNat_nil, toNat_zero] at h0 h1 hs ⊢
  simp only [Nat.reducePow, Nat.reduceMul] at *
  omega

/-- The normal form of the limbs of `mul2` is the model's product. -/
theorem norm_mul2Words (a0 a1 b0 b1 : Limb) :
    norm (mul2Words a0 a1 b0 b1) = Limbs.mul [a0, a1] [b0, b1] := by
  rw [← norm_norm (mul2Words a0 a1 b0 b1), Limbs.mul]
  apply norm_eq_of_toNat_eq
  rw [toNat_norm, toNat_mul2Words, toNat_mulRows]

/-! ## Lowerings -/

def fixedFns : List (String × Program) := add4Fns ++ mul2Fns

theorem programs_checked : fixedFns.all (fun f => f.2.checked) = true := by decide +kernel

def rustOf (name : String) (p : Program) : Rust.U32FnDef := p.toRust name
def wgslOf (name : String) (p : Program) : Wgsl.U32FnDef := p.toWgsl name

/-- For a checked program, the Rust AST returns what the program returns on every list of
arguments (`Ir.Program.toRust?_eval`). -/
theorem rust_eval (name : String) (p : Program) (h : p.checked = true) (args : List (BitVec 32)) :
    (rustOf name p).eval args = p.eval args :=
  p.toRust?_eval name _ (by unfold Program.toRust?; rw [if_pos h]; rfl) args

theorem wgsl_eval (name : String) (p : Program) (h : p.checked = true) (args : List (BitVec 32)) :
    (wgslOf name p).eval args = p.eval args :=
  p.toWgsl?_eval name _ (by unfold Program.toWgsl?; rw [if_pos h]; rfl) args

theorem wgsl_noConstArith (name : String) (p : Program) (h : p.checked = true) :
    (wgslOf name p).noConstArith = true :=
  p.toWgsl?_noConstArith name _ (by unfold Program.toWgsl?; rw [if_pos h]; rfl)

end ExactRational
