/-!
# A straight-line IR over several `u32` variables

A program has named `u32` parameters, a body of statements and a result expression. A
statement declares a new mutable variable (`decl`) or assigns to one (`assign`). An
expression is a variable, a 32-bit literal, `a ^ b`, `a << k` or `a >> k` (logical), the
wrapping sum `a + b` and product `a * b` (modulo `2^32`), or `a` rotated left by `k`,
where the shift and rotation amount `k` is a constant. There are no branches and no loops.
Masking and bit tests are written with shifts: `(x << k) >> k` keeps the low `32 - k`
bits, and `(x << j) >> 31` is bit `31 - j`.

The semantics is `BitVec 32`, with an environment like the one of the target ASTs
(`Evidentc.Rust.Env`, `Evidentc.Wgsl.Env`): a list of bindings (name, whether it is
mutable, value), innermost first. Reading a variable reads the innermost binding with
that name; an assignment needs a mutable binding; parameters are immutable. A program
whose parameter names are not distinct, or a call with the wrong number of arguments, has
no value. The IR does not bound the shift and rotation amounts; `Program.checked` does,
and the target lowerings are checked with it.

This module depends on Lean core only.
-/

namespace Evidentc.Ir

inductive Expr where
  | var (name : String)
  | lit (v : BitVec 32)
  | xor (a b : Expr)
  /-- `a << k` -/
  | shl (a : Expr) (k : Nat)
  /-- `a >> k`, the logical (unsigned) right shift. -/
  | shr (a : Expr) (k : Nat)
  /-- `a + b` modulo `2^32`. -/
  | add (a b : Expr)
  /-- `a * b` modulo `2^32`. -/
  | mul (a b : Expr)
  /-- `a` rotated left by `k` bits. -/
  | rotl (a : Expr) (k : Nat)
  deriving Repr, DecidableEq

inductive Stmt where
  /-- Declare a new mutable variable. -/
  | decl (name : String) (init : Expr)
  /-- Assign to a mutable variable. -/
  | assign (name : String) (rhs : Expr)
  deriving Repr, DecidableEq

structure Program where
  params : List String
  body : List Stmt
  result : Expr
  deriving Repr, DecidableEq

/-! ## Semantics -/

/-- A binding: name, whether it is mutable, and its value. The head is innermost. -/
abbrev Env := List (String × Bool × BitVec 32)

def Env.lookup : Env → String → Option (Bool × BitVec 32)
  | [], _ => none
  | (m, mu, v) :: rest, n => if m = n then some (mu, v) else Env.lookup rest n

/-- Overwrite the innermost binding of `n`. -/
def Env.set : Env → String → BitVec 32 → Env
  | [], _, _ => []
  | (m, mu, v) :: rest, n, w => if m = n then (m, mu, w) :: rest else (m, mu, v) :: Env.set rest n w

def Expr.eval (env : Env) : Expr → Option (BitVec 32)
  | .var n => (env.lookup n).map (·.2)
  | .lit v => some v
  | .xor a b => do pure ((← a.eval env) ^^^ (← b.eval env))
  | .shl a k => do pure ((← a.eval env) <<< k)
  | .shr a k => do pure ((← a.eval env) >>> k)
  | .add a b => do pure ((← a.eval env) + (← b.eval env))
  | .mul a b => do pure ((← a.eval env) * (← b.eval env))
  | .rotl a k => do pure ((← a.eval env).rotateLeft k)

def Stmt.exec (env : Env) : Stmt → Option Env
  | .decl n e => do pure ((n, true, ← e.eval env) :: env)
  | .assign n rhs => do
    let (mu, _) ← env.lookup n
    if mu then
      let w ← rhs.eval env
      pure (env.set n w)
    else none

def execStmts (env : Env) : List Stmt → Option Env
  | [] => some env
  | s :: ss => do execStmts (← s.exec env) ss

/-- Running two lists of statements one after the other. -/
theorem execStmts_append (env : Env) (l₁ l₂ : List Stmt) :
    execStmts env (l₁ ++ l₂) = (execStmts env l₁).bind (execStmts · l₂) := by
  induction l₁ generalizing env with
  | nil => rfl
  | cons s l₁ ih =>
    simp only [List.cons_append, execStmts, Option.bind_eq_bind]
    cases Stmt.exec env s with
    | none => rfl
    | some env' => exact ih env'

/-- The environment at the start of the body: each parameter bound, immutably, to its
argument. -/
def paramEnv (params : List String) (args : List (BitVec 32)) : Env :=
  (params.zip args).map fun (n, v) => (n, false, v)

/-- The value the program returns on `args`. -/
def Program.eval (p : Program) (args : List (BitVec 32)) : Option (BitVec 32) :=
  if p.params.Nodup ∧ args.length = p.params.length then do
    let env ← execStmts (paramEnv p.params args) p.body
    p.result.eval env
  else none

/-! ## The check before lowering -/

/-- The expression reads a variable. -/
def Expr.hasVar : Expr → Bool
  | .var _ => true
  | .lit _ => false
  | .xor a b | .add a b | .mul a b => a.hasVar || b.hasVar
  | .shl a _ | .shr a _ | .rotl a _ => a.hasVar

/-- Every shift amount is below 32, every rotation amount is between 1 and 31, and the left
operand of every shift, rotation, `+` and `*` reads a variable.

The bounds are what the lowering proofs need: Rust and WGSL reject a constant shift of 32
or more on `u32`, and the WGSL lowering writes a rotation by `k` with a shift by `32 - k`.
A left operand that reads a variable keeps every shift, `+` and `*` out of WGSL's
const-expressions, whose extra rules on shifted-out bits and on overflow the WGSL AST
semantics does not give a value (see `Evidentc.Wgsl`); for a rotation, `+` and `*` it is
also the receiver of a Rust method call, whose type must be `u32` rather than an integer
literal of unknown type (see `Evidentc.Rust`). -/
def Expr.checked : Expr → Bool
  | .var _ | .lit _ => true
  | .xor a b => a.checked && b.checked
  | .shl a k | .shr a k => decide (k < 32) && a.hasVar && a.checked
  | .add a b | .mul a b => a.hasVar && a.checked && b.checked
  | .rotl a k => decide (0 < k) && decide (k < 32) && a.hasVar && a.checked

def Stmt.expr : Stmt → Expr
  | .decl _ e | .assign _ e => e

def Program.checked (p : Program) : Bool :=
  p.body.all (·.expr.checked) && p.result.checked

/-- The error of the checked lowerings on a program that is not checked. -/
def Program.uncheckedMessage : String :=
  "a shift amount is 32 or more, a rotation amount is 0 or 32 or more, or a shift, " ++
  "rotation, + or * has no variable in its left operand"

/-- A shift amount below 32, as a 32-bit literal, has its own value; used by the lowering
proofs. -/
theorem shiftAmount (k : Nat) (h : k < 32) : (BitVec.ofNat 32 k).toNat = k := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

/-- A rotation left by `k < 32` is the xor of the two shifts that WGSL writes it with: the
bits of `x <<< k` and of `x >>> (32 - k)` do not overlap. -/
theorem rotateLeft_eq_xor (x : BitVec 32) (k : Nat) (h : k < 32) :
    x.rotateLeft k = (x <<< k) ^^^ (x >>> (32 - k)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hk : k % 32 = k := Nat.mod_eq_of_lt h
  simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hk, hi, decide_true, Bool.true_and]
  by_cases hik : i < k
  · simp [hik]
  · simp [hik, BitVec.getLsbD_ge x (32 - k + i) (by omega)]

#guard (Program.mk ["a", "b"] [.decl "y" (.var "a"), .assign "y" (.xor (.var "y") (.var "b"))]
  (.var "y")).eval [5, 3] = some 6
#guard (Program.mk ["a"] [.assign "a" (.var "a")] (.var "a")).eval [5] = none
#guard (Program.mk ["a", "a"] [] (.var "a")).eval [5, 3] = none
#guard (Program.mk ["a"] [] (.shl (.var "a") 32)).checked = false
#guard (Program.mk ["a"] [] (.shl (.lit 1) 3)).checked = false
#guard (Program.mk ["a"] [] (.shr (.shl (.var "a") 16) 24)).checked = true
#guard (Program.mk ["a", "b"] [] (.add (.rotl (.add (.var "a") (.var "b")) 7) (.var "a"))).eval
  [0x80000000, 0x80000001] = some 0x80000080
#guard (Program.mk ["a"] [] (.mul (.var "a") (.lit 0x10000))).eval [0x10001] = some 0x10000
#guard (Program.mk ["a"] [] (.rotl (.var "a") 31)).eval [3] = some 0x80000001
#guard (Program.mk ["a"] [] (.mul (.rotl (.mul (.var "a") (.lit 5)) 7) (.lit 9))).checked = true
#guard (Program.mk ["a"] [] (.add (.lit 1) (.var "a"))).checked = false
#guard (Program.mk ["a"] [] (.mul (.var "a") (.mul (.lit 2) (.lit 3)))).checked = false
#guard (Program.mk ["a"] [] (.rotl (.var "a") 0)).checked = false
#guard (Program.mk ["a"] [] (.rotl (.var "a") 32)).checked = false

end Evidentc.Ir
