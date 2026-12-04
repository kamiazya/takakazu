import MonoidScan.Instances
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The scan of a block of four words as an IR program, for each instance

The IR of the evidentc library has no type variable and no operation parameter
(`Evidentc/Ir.lean`), so the operation cannot stay a parameter inside a program. It stays a
parameter one level up: `scanProgram` is a Lean function from an `Instance`, an operation on
32-bit words together with its expression in the IR and the proof that the expression
evaluates to the operation, to an `ArrayProgram`. `scanProgram_eval` is proven once for every
`Instance`: the program returns the states of the abstract sequential scan `MonoidScan.scan`
of its four words from its state word. The instance is resolved when the function is applied,
before lowering; each application is an ordinary program of the existing IR, and the existing
lowerings turn it into one concrete Rust function and one concrete WGSL function
(`scanRust_eval`, `scanWgsl_eval`, for every instance whose program is checked).

Instances: `xorInst` (`^`), `addInst` (`+` modulo 2³²) and the control `subInst`. The IR has
no subtraction, so `subInst` writes `a - b` as `a + ~b + 1`, with the proof that it is the
subtraction modulo 2³² (`subInst.expr_eval`, from `BitVec.sub_toAdd` and
`BitVec.neg_eq_not_add`).

The law is separate evidence: a `LawfulInstance` is an `Instance` with proofs of associativity
and of the right identity. `lawfulInstances` lists `xorLawful` and `addLawful`, and no
`LawfulInstance` has the operation of `subInst` (`sub_not_lawful`). The generator reaches the
Rust side through the names of these instances only (`lawfulInstances_names`). `program_blocked` is the
law-dependent statement on the programs and takes a `LawfulInstance`: the second block run from
the incoming state combined with the summary of the first block (the last word of the program
from the identity) returns the states of the sequential scan over both blocks. For `subInst`
that statement fails on the control input (`sub_program_control`).

None of the proofs uses `bv_decide`, so none trusts the compiler (`Lean.ofReduceBool`).
-/

namespace MonoidScan

open Evidentc Evidentc.Ir

/-- An operation on 32-bit words with an identity candidate `e`, its name in emitted code, and
its expression in the IR, which evaluates to the operation. No law is part of it. -/
structure Instance where
  name : String
  op : BitVec 32 → BitVec 32 → BitVec 32
  e : BitVec 32
  expr : Expr → Expr → Expr
  expr_eval : ∀ (env : Env) (a b : Expr) (x y : BitVec 32),
    a.eval env = some x → b.eval env = some y → (expr a b).eval env = some (op x y)

/-- An instance with the two laws that `scanBlocked_eq_scan` needs. -/
structure LawfulInstance extends Instance where
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  right_id : ∀ a, op a e = a

/-- The scan of a block of four words from the state word `s`: the four states, the last of
which is the outgoing state. -/
def scanProgram (I : Instance) : ArrayProgram where
  params := ["s", "x0", "x1", "x2", "x3"]
  body := [
    .decl "y0" (I.expr (.var "s") (.var "x0")),
    .decl "y1" (I.expr (.var "y0") (.var "x1")),
    .decl "y2" (I.expr (.var "y1") (.var "x2")),
    .decl "y3" (I.expr (.var "y2") (.var "x3"))]
  results := [.var "y0", .var "y1", .var "y2", .var "y3"]

/-- For every instance, the program returns the states of the abstract sequential scan of its
four words from its state word. -/
theorem scanProgram_eval (I : Instance) (s x0 x1 x2 x3 : BitVec 32) :
    (scanProgram I).eval [s, x0, x1, x2, x3] = some (scan I.op s [x0, x1, x2, x3]).1 := by
  have h0 := I.expr_eval (paramEnv ["s", "x0", "x1", "x2", "x3"] [s, x0, x1, x2, x3])
    (.var "s") (.var "x0") s x0 rfl rfl
  have h1 := I.expr_eval (("y0", true, I.op s x0) ::
    paramEnv ["s", "x0", "x1", "x2", "x3"] [s, x0, x1, x2, x3])
    (.var "y0") (.var "x1") (I.op s x0) x1 rfl rfl
  have h2 := I.expr_eval (("y1", true, I.op (I.op s x0) x1) :: ("y0", true, I.op s x0) ::
    paramEnv ["s", "x0", "x1", "x2", "x3"] [s, x0, x1, x2, x3])
    (.var "y1") (.var "x2") (I.op (I.op s x0) x1) x2 rfl rfl
  have h3 := I.expr_eval (("y2", true, I.op (I.op (I.op s x0) x1) x2) ::
    ("y1", true, I.op (I.op s x0) x1) :: ("y0", true, I.op s x0) ::
    paramEnv ["s", "x0", "x1", "x2", "x3"] [s, x0, x1, x2, x3])
    (.var "y2") (.var "x3") (I.op (I.op (I.op s x0) x1) x2) x3 rfl rfl
  rw [ArrayProgram.eval,
    if_pos ⟨(by decide : ["s", "x0", "x1", "x2", "x3"].Nodup), rfl⟩]
  simp only [scanProgram, execStmts, Stmt.exec, h0, h1, h2, h3, Option.bind_eq_bind,
    Option.some_bind, Option.pure_def]
  rfl

/-- The summary of a block is the last word of the program from the identity candidate. -/
theorem scanProgram_summary (I : Instance) (x0 x1 x2 x3 : BitVec 32) :
    ((scanProgram I).eval [I.e, x0, x1, x2, x3]).map (·[3]?) =
      some (some (summary I.op I.e [x0, x1, x2, x3])) := by
  rw [scanProgram_eval]
  rfl

/-- The law-dependent statement on the programs, for a lawful instance: if the program returns
`w₀` on the first block from `s`, `[m₀, m₁, m₂, m₃]` on the first block from the identity, and
`w₁` on the second block from `op s m₃`, then `w₀ ++ w₁` are the states of the sequential scan
of the eight words from `s`. The second call does not use `w₀`. -/
theorem program_blocked (L : LawfulInstance) (s a0 a1 a2 a3 b0 b1 b2 b3 m0 m1 m2 m3 : BitVec 32)
    (w₀ w₁ : List (BitVec 32))
    (h₀ : (scanProgram L.toInstance).eval [s, a0, a1, a2, a3] = some w₀)
    (hm : (scanProgram L.toInstance).eval [L.e, a0, a1, a2, a3] = some [m0, m1, m2, m3])
    (h₁ : (scanProgram L.toInstance).eval [L.op s m3, b0, b1, b2, b3] = some w₁) :
    w₀ ++ w₁ = (scan L.op s [a0, a1, a2, a3, b0, b1, b2, b3]).1 := by
  rw [scanProgram_eval] at h₀ hm h₁
  have hs : m3 = summary L.op L.e [a0, a1, a2, a3] := by
    simp only [scan, Option.some.injEq, List.cons.injEq, and_true] at hm
    exact hm.2.2.2.symm
  have h := congrArg Prod.fst (scanBlocked_eq_scan L.op L.e L.assoc L.right_id s
    [[a0, a1, a2, a3], [b0, b1, b2, b3]])
  simp only [scanBlocked, List.append_nil, ← hs] at h
  cases h₀
  cases h₁
  exact h

/-! ## Instances -/

/-- Xor. -/
def xorInst : Instance where
  name := "xor"
  op := xor32
  e := 0
  expr := .xor
  expr_eval := fun env a b x y ha hb => by simp [Expr.eval, ha, hb, xor32]

/-- Addition modulo 2³². -/
def addInst : Instance where
  name := "wrapping_add"
  op := add32
  e := 0
  expr := .add
  expr_eval := fun env a b x y ha hb => by simp [Expr.eval, ha, hb, add32]

/-- The control: subtraction modulo 2³², written `a + ~b + 1` (the IR has no subtraction). -/
def subInst : Instance where
  name := "wrapping_sub"
  op := sub32
  e := 0
  expr := fun a b => .add (.add a (.not b)) (.lit 1)
  expr_eval := fun env a b x y ha hb => by
    simp only [Expr.eval, ha, hb, Option.bind_eq_bind, Option.some_bind, Option.pure_def,
      Option.some.injEq]
    rw [sub32, BitVec.sub_toAdd, BitVec.neg_eq_not_add, BitVec.add_assoc]
    rfl

/-- Xor with its laws. -/
def xorLawful : LawfulInstance where
  toInstance := xorInst
  assoc := Std.Associative.assoc (op := xor32)
  right_id := Std.LawfulRightIdentity.right_id (op := xor32)

/-- Addition modulo 2³² with its laws. -/
def addLawful : LawfulInstance where
  toInstance := addInst
  assoc := Std.Associative.assoc (op := add32)
  right_id := Std.LawfulRightIdentity.right_id (op := add32)

/-- Every instance that a program is emitted for. -/
def instances : List Instance := [xorInst, addInst, subInst]

/-- The instances with the laws: the only ones the generator marks as lawful in Rust. -/
def lawfulInstances : List LawfulInstance := [xorLawful, addLawful]

/-- The names of the lawful instances, which are all that the generator uses to choose the
Rust type that it marks as lawful: `xor` and `wrapping_add`. -/
theorem lawfulInstances_names : lawfulInstances.map (·.name) = ["xor", "wrapping_add"] := rfl

/-- No lawful instance has the operation of the control. -/
theorem sub_not_lawful : ¬ ∃ L : LawfulInstance, L.op = subInst.op := fun ⟨L, h⟩ =>
  sub32_no_associative ⟨fun a b c => by
    have := L.assoc a b c
    rw [h] at this
    exact this⟩

theorem xor_checked : (scanProgram xorInst).checked = true := by decide
theorem add_checked : (scanProgram addInst).checked = true := by decide
theorem sub_checked : (scanProgram subInst).checked = true := by decide

/-- The control on the programs, on the incoming state 100 and the blocks `[1, 2, 3, 4]` and
`[5, 6, 7, 8]`: the program of subtraction returns the sequential states when the second call
starts from the last word of the first (90), and other states when it starts from the incoming
state combined with the summary of the first block (`100 - (2³² - 10) = 110`). -/
theorem sub_program_control :
    (scanProgram subInst).eval [100, 1, 2, 3, 4] = some [99, 97, 94, 90] ∧
    (scanProgram subInst).eval [90, 5, 6, 7, 8] = some [85, 79, 72, 64] ∧
    (scanProgram subInst).eval [0, 1, 2, 3, 4] =
      some [0xFFFFFFFF, 0xFFFFFFFD, 0xFFFFFFFA, 0xFFFFFFF6] ∧
    sub32 100 0xFFFFFFF6 = 110 ∧
    (scanProgram subInst).eval [110, 5, 6, 7, 8] = some [105, 99, 92, 84] := by
  simp only [scanProgram_eval]
  decide

/-! ## Lowering -/

/-- The name of the emitted function of an instance. -/
def fnName (I : Instance) : String := "scan4_" ++ I.name

/-- The Rust AST of the scan of a block, for an instance. -/
def scanRust (I : Instance) : Rust.ArrayFnDef := (scanProgram I).toRust (fnName I)

/-- The WGSL AST of the scan of a block, for an instance. -/
def scanWgsl (I : Instance) : Wgsl.ArrayFnDef := (scanProgram I).toWgsl (fnName I)

/-- The checked Rust lowering succeeds on every instance whose program is checked. -/
theorem scanProgram_toRust? (I : Instance) (h : (scanProgram I).checked = true) :
    (scanProgram I).toRust? (fnName I) = .ok (scanRust I) := by
  unfold Ir.ArrayProgram.toRust?
  rw [if_pos h]
  rfl

/-- The checked WGSL lowering succeeds on every instance whose program is checked. -/
theorem scanProgram_toWgsl? (I : Instance) (h : (scanProgram I).checked = true) :
    (scanProgram I).toWgsl? (fnName I) = .ok (scanWgsl I) := by
  unfold Ir.ArrayProgram.toWgsl?
  rw [if_pos h]
  rfl

/-- For every instance whose program is checked, the Rust AST returns the states of the
abstract sequential scan, on every five words. -/
theorem scanRust_eval (I : Instance) (h : (scanProgram I).checked = true)
    (s x0 x1 x2 x3 : BitVec 32) :
    (scanRust I).eval [s, x0, x1, x2, x3] = some (scan I.op s [x0, x1, x2, x3]).1 := by
  rw [scanRust, (scanProgram I).toRust_eval (fnName I) h, scanProgram_eval]

/-- For every instance whose program is checked, the WGSL AST returns the states of the
abstract sequential scan, on every five words. -/
theorem scanWgsl_eval (I : Instance) (h : (scanProgram I).checked = true)
    (s x0 x1 x2 x3 : BitVec 32) :
    (scanWgsl I).eval [s, x0, x1, x2, x3] = some (scan I.op s [x0, x1, x2, x3]).1 := by
  rw [scanWgsl, (scanProgram I).toWgsl_eval (fnName I) h, scanProgram_eval]

/-- Every `+` and `*` of the WGSL AST has an operand that reads a variable, so none is a
const-expression. -/
theorem scanWgsl_noConstArith (I : Instance) (h : (scanProgram I).checked = true) :
    (scanWgsl I).noConstArith = true :=
  (scanProgram I).toWgsl_noConstArith (fnName I) h

end MonoidScan
