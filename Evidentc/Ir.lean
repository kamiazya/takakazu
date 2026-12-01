import Evidentc.Target.Binary32
import Evidentc.Target.WgslPredeclared

/-!
# A straight-line IR over several `u32` variables, with `f32` results

A program has named `u32` parameters, a body of statements and a result expression. A
statement declares a new mutable variable (`decl`) or assigns to one (`assign`). An
expression is a variable, a 32-bit literal, `a ^ b`, `a << k` or `a >> k` (logical), the
wrapping sum `a + b` and product `a * b` (modulo `2^32`), `a` rotated left by `k`, where the
shift and rotation amount `k` is a constant, the remainder `a % b` of unsigned division by a
divisor that is proven non-zero (`Expr.nonZero`), or `select op a b t f`, which is `t` if
the unsigned comparison `a op b` (`==` or `<`, `CmpOp`) holds and `f` otherwise. A
`select` evaluates all four operands and has no branch: it is a value chosen by a
comparison, which is how a fallback taken on a condition is written. There are no
branches and no loops.
Masking and bit tests are written with shifts: `(x << k) >> k` keeps the low `32 - k`
bits, and `(x << j) >> 31` is bit `31 - j`.

The semantics is `BitVec 32`, with an environment like the one of the target ASTs
(`Evidentc.Rust.Env`, `Evidentc.Wgsl.Env`): a list of bindings (name, whether it is
mutable, value), innermost first. Reading a variable reads the innermost binding with
that name; an assignment needs a mutable binding; parameters are immutable. A program
whose parameter names are not distinct, or a call with the wrong number of arguments, has
no value. The IR does not bound the shift and rotation amounts; `Program.checked` does,
and the target lowerings are checked with it.

## Several result words

A program with several result words (`ArrayProgram`) has a list of result expressions in
place of one, and returns the list of their values (`ArrayProgram.eval`;
`ArrayProgram.length_eval`: as many words as results). Shared subexpressions are computed
once in the body, and the results read the variables. A state-update function is such a
program whose parameters and results are the words of the state, in the same order; it can
also be lowered to an update in place (`ArrayProgram.inPlaceChecked`).

## `f32`

A program with an `f32` result (`F32Program`) has typed parameters (`Ty`: `u32` or
`f32`), a body of `u32` statements as above, a list of `f32` declarations, and an `f32`
result expression (`FExpr`): an `f32` variable, a decimal literal `m / 10 ^ e`, `a + b`,
`a - b`, `a * b`, `a / b`, the conversion of a `u32` expression to `f32`, or `x ^ n`, an
`f32` variable `x` raised to a constant natural number `n`. An `f32`
variable is an `f32` parameter or a declaration. A declaration `(n, e)` binds `n`,
immutably, to the value of `e`, which reads the `u32` variables after the statements, the
`f32` parameters and the earlier declarations. The semantics evaluates each declaration once
(`execFDecls`), and every read of `n` reads that one value, so a subexpression that is
used several times can be computed once. `u32` values and `f32` values live in separate
environments; `u32` statements cannot read or assign `f32` variables, and `f32` variables
cannot be assigned.

The semantics of the `f32` part is stated for every `Binary32Ops` (`F32Program.evalWith`).
`F32Program.eval` is the IR's semantics: the instance `Binary32.rne`, a finite model of
IEEE 754 binary32 with round-to-nearest-even on bit patterns, where every operation and
every literal is rounded once. Not ℝ: a theorem about `F32Program.eval` is about binary32
results, including rounding, overflow to infinity, NaN and signed zeros.
`F32Program.checked` is the check before lowering (see there).

## Powers

`x ^ n`, for an `f32` variable `x` and a constant natural number `n`, is not one operation
with its own rounding: it means a fixed tree of `*` (`powSq`, exponentiation by squaring,
read from the most significant bit): `x ^ 1 = x`, `x ^ (2k) = x ^ k * x ^ k` and
`x ^ (2k + 1) = x ^ (2k) * x` (`powSq_succ_succ`), so `x ^ 4 = (x * x) * (x * x)` and
`x ^ 5 = ((x * x) * (x * x)) * x`, each product rounded once. `FExpr.powTree x n` is that
tree as an expression without powers (`FExpr.powTree_four`, ...), and a power has the value of
its tree over every binary32 interface (`FExpr.pow_evalWith_powTree`; for `x ^ 4`,
`FExpr.pow_four_evalWith`). The Rust and WGSL lowerings of a power are the lowerings of its
tree (`Ir.FExpr.toRust_pow`, `Ir.FExpr.toWgsl_pow`), so both targets round the same products
as the IR; neither Rust's `f32::powi`, whose precision the standard library leaves
unspecified, nor WGSL's `pow` is used. `F32Program.checked` admits `2 ≤ n ≤ 16` only: `x ^ 0`
and `x ^ 1` are written `1.0` and `x`, and the printed tree has `n` leaves. A power of an
arbitrary expression is written with a declaration: `let y = e; y ^ n`.

This module depends on Lean core only.
-/

namespace Evidentc.Ir

/-- A comparison of two `u32` values, as unsigned integers. `a != b`, `a <= b`, `a > b` and
`a >= b` are written with these and the order of the operands or of the two values of a
`select`. -/
inductive CmpOp where
  /-- `a == b` -/
  | eq
  /-- `a < b`, unsigned. -/
  | lt
  deriving Repr, DecidableEq

def CmpOp.apply : CmpOp → BitVec 32 → BitVec 32 → Bool
  | .eq, a, b => a == b
  | .lt, a, b => a.ult b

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
  /-- `a % b`, the remainder of the unsigned division of `a` by `b`. `Expr.checked` requires
  `b` to be non-zero (`Expr.nonZero`). -/
  | rem (a b : Expr)
  /-- `t` if `a op b` holds, and `f` otherwise. All four operands are evaluated; there is no
  branch. -/
  | select (op : CmpOp) (a b t f : Expr)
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
  | .rem a b => do pure ((← a.eval env) % (← b.eval env))
  | .select op a b t f => do
    let x ← a.eval env
    let y ← b.eval env
    let vt ← t.eval env
    let vf ← f.eval env
    pure (if op.apply x y then vt else vf)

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

/-- The expression reads a variable, where a `select` counts only its two values `t` and
`f`, not its comparison: in Rust, the type of `if c { t } else { f }` is the type of its
values, so a `select` of two literals has the type of an unsuffixed integer literal, like
a literal (see `Evidentc.Rust`). -/
def Expr.hasVar : Expr → Bool
  | .var _ => true
  | .lit _ => false
  | .xor a b | .add a b | .mul a b | .rem a b => a.hasVar || b.hasVar
  | .shl a _ | .shr a _ | .rotl a _ => a.hasVar
  | .select _ _ _ t f => t.hasVar || f.hasVar

/-- The expression is non-zero wherever it has a value (`Expr.nonZero_eval`): a literal other
than `0`; a `select` whose two values are non-zero; or the guard
`select .eq a (.lit 0) t a`, that is `if a == 0 then t else a`, with `t` non-zero, where `a`
is any expression. This is the condition on the divisor of `%`. -/
def Expr.nonZero : Expr → Bool
  | .lit v => v != 0
  | .select op a b t f => t.nonZero && (f.nonZero || (op == .eq && b == .lit 0 && f == a))
  | _ => false

/-- The names that the statements declare, in order. -/
def declNames : List Stmt → List String
  | [] => []
  | .decl n _ :: ss => n :: declNames ss
  | .assign _ _ :: ss => declNames ss

/-- Every shift amount is below 32, every rotation amount is between 1 and 31, the left
operand of every shift, rotation, `+` and `*` reads a variable, and the divisor of every `%`
is non-zero (`Expr.nonZero`). `Program.checked` also requires that no parameter or declared
name is a predeclared identifier of WGSL (`Wgsl.predeclared`), as `ArrayProgram.checked`
does: the printed functions name the predeclared `u32` and `select`, which such a name would
shadow (§ 5 Declaration and Scope).

The bounds are what the lowering proofs need: Rust and WGSL reject a constant shift of 32
or more on `u32`, and the WGSL lowering writes a rotation by `k` with a shift by `32 - k`.
A left operand that reads a variable keeps every shift, `+` and `*` out of WGSL's
const-expressions, whose extra rules on shifted-out bits and on overflow the WGSL AST
semantics does not give a value (see `Evidentc.Wgsl`); for a rotation, `+` and `*` it is
also the receiver of a Rust method call, whose type must be `u32` rather than an integer
literal of unknown type (see `Evidentc.Rust`). The divisor rule is for both targets: in
Rust, `a % 0` panics, and a constant divisor of `0` is rejected by rustc; in WGSL, `a % 0u`
is a shader-creation error when the divisor is a const-expression, and `0` otherwise (§ 8.8
Arithmetic Expressions of the WGSL specification). The target semantics give `%` by zero no
value, and the IR gives it `a` (`BitVec.umod`), so the lowering theorems use the rule
through `Expr.nonZero_eval`. -/
def Expr.checked : Expr → Bool
  | .var _ | .lit _ => true
  | .xor a b => a.checked && b.checked
  | .shl a k | .shr a k => decide (k < 32) && a.hasVar && a.checked
  | .add a b | .mul a b => a.hasVar && a.checked && b.checked
  | .rotl a k => decide (0 < k) && decide (k < 32) && a.hasVar && a.checked
  | .rem a b => b.nonZero && a.checked && b.checked
  | .select _ a b t f => a.checked && b.checked && t.checked && f.checked

def Stmt.expr : Stmt → Expr
  | .decl _ e | .assign _ e => e

def Program.checked (p : Program) : Bool :=
  p.body.all (·.expr.checked) && p.result.checked &&
    (p.params ++ declNames p.body).all (!Wgsl.predeclared.contains ·)

/-- The parts of `Program.checked` that the lowering proofs use, as propositions. -/
theorem Program.checked_parts {p : Program} (h : p.checked = true) :
    (∀ s ∈ p.body, s.expr.checked = true) ∧ p.result.checked = true := by
  simp only [Program.checked, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1

/-- The error of the checked lowerings on a program that is not checked. -/
def Program.uncheckedMessage : String :=
  "a shift amount is 32 or more, a rotation amount is 0 or 32 or more, a shift, " ++
  "rotation, + or * has no variable in its left operand, or the divisor of a % is not " ++
  "a non-zero literal, a select of two non-zero values, or a guard if a == 0 then t else a, " ++
  "or a parameter or declared name is a predeclared WGSL identifier"

/-- Where a non-zero expression has a value, the value is not `0`. -/
theorem Expr.nonZero_eval (env : Env) :
    ∀ (e : Expr) (v : BitVec 32), e.nonZero = true → e.eval env = some v → v ≠ 0
  | .lit w, v, h, he => by
    simp only [Expr.nonZero, bne_iff_ne, ne_eq] at h
    simp only [Expr.eval, Option.some.injEq] at he
    exact he ▸ h
  | .select op a b t f, v, h, he => by
    simp only [Expr.nonZero, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨x, hx, y, hy, vt, ht, vf, hf, rfl⟩ := he
    by_cases hc : op.apply x y = true
    · rw [if_pos hc]
      exact Expr.nonZero_eval env t vt h.1 ht
    · rw [if_neg hc]
      rcases h.2 with hfz | ⟨⟨rfl, rfl⟩, rfl⟩
      · exact Expr.nonZero_eval env f vf hfz hf
      · rw [hx, Option.some.injEq] at hf
        subst hf
        simp only [Expr.eval, Option.some.injEq] at hy
        subst hy
        simpa [CmpOp.apply] using hc
  | .var _, _, h, _ | .xor _ _, _, h, _ | .shl _ _, _, h, _ | .shr _ _, _, h, _
  | .add _ _, _, h, _ | .mul _ _, _, h, _ | .rotl _ _, _, h, _ | .rem _ _, _, h, _ => by
    simp [Expr.nonZero] at h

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
-- `%`: the divisor must be non-zero; `%` by zero has the value of `BitVec.umod`.
#guard (Program.mk ["a", "b"] [] (.rem (.var "a") (.lit 7))).eval [100, 0] = some 2
#guard (Program.mk ["a", "b"] [] (.rem (.var "a") (.lit 7))).checked = true
#guard (Program.mk ["a", "b"] [] (.rem (.var "a") (.lit 0))).checked = false
#guard (Program.mk ["a", "b"] [] (.rem (.var "a") (.var "b"))).checked = false
#guard (Program.mk ["a", "b"] [] (.rem (.var "a") (.var "b"))).eval [5, 0] = some 5
-- The guard `if b == 0 then 1 else b` is non-zero.
#guard (Program.mk ["a", "b"] [] (.rem (.var "a") (.select .eq (.var "b") (.lit 0) (.lit 1) (.var "b")))).checked
#guard (Program.mk ["a", "b"] [] (.rem (.var "a") (.select .eq (.var "b") (.lit 0) (.lit 1) (.var "b")))).eval
  [100, 7] = some 2
#guard (Program.mk ["a", "b"] [] (.rem (.var "a") (.select .eq (.var "b") (.lit 0) (.lit 1) (.var "b")))).eval
  [100, 0] = some 0
-- Not a guard: the comparison is with 1, or the value when the comparison fails is not `b`.
#guard (Program.mk ["a", "b"] [] (.rem (.var "a") (.select .eq (.var "b") (.lit 1) (.lit 1) (.var "b")))).checked
  = false
#guard (Program.mk ["a", "b"] [] (.rem (.var "a") (.select .eq (.var "b") (.lit 0) (.lit 1) (.var "a")))).checked
  = false
#guard (Program.mk ["a", "b"] [] (.rem (.var "a") (.select .lt (.var "b") (.lit 0) (.lit 1) (.var "b")))).checked
  = false
-- `select`: unsigned comparison.
#guard (Program.mk ["a", "b"] [] (.select .lt (.var "a") (.var "b") (.lit 1) (.lit 0))).eval
  [0xFFFFFFFF, 1] = some 0
#guard (Program.mk ["a", "b"] [] (.select .lt (.var "a") (.var "b") (.lit 1) (.lit 0))).eval [1, 2] = some 1
#guard (Program.mk ["a", "b"] [] (.select .eq (.var "a") (.var "b") (.var "a") (.lit 9))).eval [3, 3] = some 3
-- A `select` of two literals is not a variable operand of `+`.
#guard (Program.mk ["a", "b"] [] (.add (.select .lt (.var "a") (.var "b") (.lit 1) (.lit 0)) (.var "a"))).checked
  = false
#guard (Program.mk ["a", "b"] [] (.add (.select .lt (.var "a") (.var "b") (.var "a") (.lit 0)) (.var "a"))).checked
-- Predeclared WGSL identifiers: a parameter `select` would shadow the built-in that a `select`
-- is printed with.
#guard (Program.mk ["select", "b"] [] (.select .lt (.var "select") (.var "b") (.lit 1) (.lit 0))).eval
  [1, 2] = some 1
#guard (Program.mk ["select", "b"] [] (.select .lt (.var "select") (.var "b") (.lit 1) (.lit 0))).checked
  = false
#guard (Program.mk ["a"] [.decl "u32" (.var "a")] (.var "u32")).checked = false

/-! ## Several result words

A program with several result words (`ArrayProgram`) has named `u32` parameters and a body
of statements as `Program`, and a list of result expressions in place of one: it returns
the list of their values, evaluated in order after the body. The targets return the words
as a fixed-size array, `[u32; N]` in Rust and `array<u32, N>` in WGSL, where `N` is the
number of results (`Evidentc.Ir.RustLower`, `Evidentc.Ir.WgslLower`).

A state-update function is such a program whose parameters are the words of the state and
whose results are the words of the next state, in the same order. It can also be lowered to
an update in place, where the words are read from the state array and the results are
stored back into it: `&mut [u32; N]` in Rust, `ptr<function, array<u32, N>>` in WGSL.
`ArrayProgram.inPlaceChecked` is the check before that lowering. -/

structure ArrayProgram where
  params : List String
  body : List Stmt
  results : List Expr
  deriving Repr, DecidableEq

/-- The words the program returns on `args`, one for each result expression, in order. -/
def ArrayProgram.eval (p : ArrayProgram) (args : List (BitVec 32)) : Option (List (BitVec 32)) :=
  if p.params.Nodup ∧ args.length = p.params.length then do
    let env ← execStmts (paramEnv p.params args) p.body
    p.results.mapM (·.eval env)
  else none

/-- `List.mapM` in `Option` keeps the length. (Lean core has `List.mapM_cons` and its
siblings in `Init.Data.List.Monadic`, but no statement about the length of the result.) -/
theorem length_of_mapM_eq_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → r.length = l.length
  | [], r, h => by
    simp only [List.mapM_nil] at h
    cases h
    rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons] at h
    cases hf : f a with
    | none => simp [hf] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hf, hl] at h
      | some bs =>
        simp only [hf, hl, Option.bind_eq_bind, Option.some_bind, Option.pure_def,
          Option.some.injEq] at h
        subst h
        simp [length_of_mapM_eq_some f l bs hl]

/-- A program returns as many words as it has results. -/
theorem ArrayProgram.length_eval (p : ArrayProgram) (args : List (BitVec 32)) (ws : List (BitVec 32))
    (h : p.eval args = some ws) : ws.length = p.results.length := by
  unfold ArrayProgram.eval at h
  split at h
  · cases he : execStmts (paramEnv p.params args) p.body with
    | none => simp [he] at h
    | some env =>
      simp only [he, Option.bind_eq_bind, Option.some_bind] at h
      exact length_of_mapM_eq_some _ _ _ h
  · cases h

/-- Every statement and every result is checked (`Expr.checked`), there is at least one
result, the names that the body declares are distinct and none is a parameter, and no
parameter or declared name is a predeclared identifier of WGSL (`Wgsl.predeclared`).

WGSL needs these rules: an array type has at least one element (§ 6.2.9 Array Types of the
WGSL specification); a second declaration of a name in the function's scope, including one
with the name of a parameter, is a shader-creation error; and the printed functions name the
predeclared `array` and `u32` in their bodies, which a parameter or declaration with that
name would shadow (§ 5 Declaration and Scope; see `Evidentc.Target.WgslPredeclared`). The
rule rejects every predeclared name, not only these two. The semantics of the IR and of the
WGSL AST give such a program a value; the rule is about the printed text. -/
def ArrayProgram.checked (p : ArrayProgram) : Bool :=
  p.body.all (·.expr.checked) && p.results.all (·.checked) && !p.results.isEmpty &&
    decide (declNames p.body).Nodup && (declNames p.body).all (!p.params.contains ·) &&
    (p.params ++ declNames p.body).all (!Wgsl.predeclared.contains ·)

/-- The parts of `ArrayProgram.checked`, as propositions. -/
theorem ArrayProgram.checked_parts {p : ArrayProgram} (h : p.checked = true) :
    (∀ s ∈ p.body, s.expr.checked = true) ∧ (∀ e ∈ p.results, e.checked = true) ∧
      p.results ≠ [] ∧ (declNames p.body).Nodup ∧ (∀ n ∈ declNames p.body, n ∉ p.params) := by
  simp only [ArrayProgram.checked, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, fun n hn hp => ?_⟩
  have := h.1.2 n hn
  simp [hp] at this

/-- The error of the checked lowerings on an `ArrayProgram` that is not checked. -/
def ArrayProgram.uncheckedMessage : String :=
  Program.uncheckedMessage ++ ", or there is no result, or the body declares a name twice " ++
  "or declares the name of a parameter, or a parameter or declared name is a predeclared " ++
  "WGSL identifier"

/-- The check before the in-place lowering, where `state` is the name of the state array:
the program is checked, it has as many results as parameters (the words read from the
state and the words stored back), `state` is neither a parameter nor declared by the
body, so that every read and the store of the state reach the array, and `state` is not a
predeclared identifier of WGSL (as the names in `ArrayProgram.checked`: the stored value is
printed as `array<u32, N>(...)` in the scope of the parameter `state`). -/
def ArrayProgram.inPlaceChecked (p : ArrayProgram) (state : String) : Bool :=
  p.checked && p.results.length == p.params.length && !p.params.contains state &&
    !(declNames p.body).contains state && !Wgsl.predeclared.contains state

/-- The parts of `ArrayProgram.inPlaceChecked`, as propositions. -/
theorem ArrayProgram.inPlaceChecked_parts {p : ArrayProgram} {state : String}
    (h : p.inPlaceChecked state = true) :
    p.checked = true ∧ p.results.length = p.params.length ∧ state ∉ p.params ∧
      state ∉ declNames p.body := by
  simp only [ArrayProgram.inPlaceChecked, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, fun hs => ?_, fun hs => ?_⟩
  · have := h.1.1.2
    simp [hs] at this
  · have := h.1.2
    simp [hs] at this

/-- The error of the checked in-place lowerings. -/
def ArrayProgram.inPlaceUncheckedMessage : String :=
  ArrayProgram.uncheckedMessage ++ ", or the number of results is not the number of " ++
  "parameters, or the state name is a parameter, is declared by the body or is a " ++
  "predeclared WGSL identifier"

#guard (ArrayProgram.mk ["a", "b"] [.decl "y" (.xor (.var "a") (.var "b"))]
  [.var "y", .rotl (.var "a") 1]).eval [5, 3] = some [6, 10]
#guard (ArrayProgram.mk ["a"] [] [.var "a"]).eval [5, 3] = none
#guard (ArrayProgram.mk ["a"] [] [.var "a", .var "b"]).eval [5] = none
#guard (ArrayProgram.mk ["a"] [] [.var "a"]).checked = true
#guard (ArrayProgram.mk ["a"] [] []).checked = false
#guard (ArrayProgram.mk ["a"] [] [.shl (.var "a") 32]).checked = false
#guard (ArrayProgram.mk ["a"] [.decl "a" (.var "a")] [.var "a"]).checked = false
#guard (ArrayProgram.mk ["a"] [.decl "y" (.var "a"), .decl "y" (.var "a")] [.var "y"]).checked = false
#guard (ArrayProgram.mk ["a", "b"] [] [.var "b", .var "a"]).inPlaceChecked "state" = true
#guard (ArrayProgram.mk ["a", "b"] [] [.var "b"]).inPlaceChecked "state" = false
#guard (ArrayProgram.mk ["a", "state"] [] [.var "a", .var "a"]).inPlaceChecked "state" = false
#guard (ArrayProgram.mk ["a"] [.decl "state" (.var "a")] [.var "state"]).inPlaceChecked "state" = false
-- Predeclared WGSL identifiers: the IR gives a value, but `array<u32, 1>(array)` would call
-- the parameter.
#guard (ArrayProgram.mk ["array"] [] [.var "array"]).eval [5] = some [5]
#guard (ArrayProgram.mk ["array"] [] [.var "array"]).checked = false
#guard (ArrayProgram.mk ["a"] [.decl "array" (.var "a")] [.var "array"]).checked = false
#guard (ArrayProgram.mk ["ptr"] [] [.var "ptr"]).checked = false
#guard (ArrayProgram.mk ["a"] [.decl "u32" (.var "a")] [.var "u32"]).checked = false
#guard (ArrayProgram.mk ["a"] [] [.var "a"]).inPlaceChecked "array" = false

/-! ## `f32` -/

/-- `powSq` with an explicit bound `fuel` on the recursion depth; `powSq` passes `n`, which is
enough. (Structural recursion on `fuel`, so that the kernel reduces it on literals.) -/
def powSq.go {α : Type} (mul : α → α → α) (one x : α) : Nat → Nat → α
  | 0, _ => one
  | _ + 1, 0 => one
  | _ + 1, 1 => x
  | fuel + 1, n + 2 =>
    if (n + 2) % 2 = 0 then
      mul (powSq.go mul one x fuel ((n + 2) / 2)) (powSq.go mul one x fuel ((n + 2) / 2))
    else mul (powSq.go mul one x fuel (n + 1)) x

/-- `x ^ n` as a tree of `mul`, by squaring, read from the most significant bit of `n`:
`x ^ 0 = one`, `x ^ 1 = x`, `x ^ (2k) = mul (x ^ k) (x ^ k)` for `k ≥ 1`, and
`x ^ (2k + 1) = mul (x ^ (2k)) x` for `k ≥ 1` (`powSq_succ_succ`). Over expressions it
builds the tree; over values it evaluates it.

Mathlib has `npowRec` (`x ^ (n + 1) = x ^ n * x`), `npowRec'` (the same without the
factor `1`) and `npowBinRec` (by squaring, from the least significant bit, starting from
`1`); none is this tree, and Evidentc depends on Lean core only. -/
def powSq {α : Type} (mul : α → α → α) (one x : α) (n : Nat) : α :=
  powSq.go mul one x n n

/-- The recursion depth does not matter once it is at least the exponent. -/
theorem powSq.go_fuel {α : Type} (mul : α → α → α) (one x : α) :
    ∀ f₁ f₂ n, n ≤ f₁ → n ≤ f₂ → powSq.go mul one x f₁ n = powSq.go mul one x f₂ n
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, n, h, _ => by cases Nat.le_zero.mp h; rfl
  | _ + 1, 0, n, _, h => by cases Nat.le_zero.mp h; rfl
  | _ + 1, _ + 1, 0, _, _ => rfl
  | _ + 1, _ + 1, 1, _, _ => rfl
  | f₁ + 1, f₂ + 1, n + 2, h₁, h₂ => by
    simp only [powSq.go]
    rw [powSq.go_fuel mul one x f₁ f₂ ((n + 2) / 2) (by omega) (by omega),
      powSq.go_fuel mul one x f₁ f₂ (n + 1) (by omega) (by omega)]

theorem powSq_zero {α : Type} (mul : α → α → α) (one x : α) : powSq mul one x 0 = one := rfl

theorem powSq_one {α : Type} (mul : α → α → α) (one x : α) : powSq mul one x 1 = x := rfl

/-- The tree of `powSq`, one level: squaring for an even exponent, one more factor `x` on the
right for an odd one. -/
theorem powSq_succ_succ {α : Type} (mul : α → α → α) (one x : α) (n : Nat) :
    powSq mul one x (n + 2) =
      if (n + 2) % 2 = 0 then
        mul (powSq mul one x ((n + 2) / 2)) (powSq mul one x ((n + 2) / 2))
      else mul (powSq mul one x (n + 1)) x := by
  simp only [powSq, powSq.go]
  rw [powSq.go_fuel mul one x (n + 1) ((n + 2) / 2) ((n + 2) / 2) (by omega) (by omega),
    powSq.go_fuel mul one x (n + 1) (n + 1) (n + 1) (by omega) (by omega)]

/-- A property of `x` that every `mul` keeps holds of `x ^ n` for `n ≥ 1`, whose tree does not
contain `one`. -/
theorem powSq_induction {α : Type} (mul : α → α → α) (one x : α) (P : α → Prop) (hx : P x)
    (hmul : ∀ a b, P a → P b → P (mul a b)) (n : Nat) (hn : 1 ≤ n) : P (powSq mul one x n) := by
  suffices ∀ fuel n, 1 ≤ n → n ≤ fuel → P (powSq.go mul one x fuel n) from this n n hn (Nat.le_refl n)
  intro fuel
  induction fuel with
  | zero => intro n h₁ h₂; omega
  | succ fuel ih =>
    intro n h₁ h₂
    match n, h₁ with
    | 1, _ => exact hx
    | n + 2, _ =>
      simp only [powSq.go]
      split
      · exact hmul _ _ (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))
      · exact hmul _ _ (ih _ (by omega) (by omega)) hx

/-- A map `f` that takes `mul` to `mul'` on the products of the tree (those of values with
the property `P`, which `x` has and `mul` keeps) takes `x ^ n` to `f x ^ n`, the same tree. -/
theorem powSq_map {α β : Type} (mul : α → α → α) (mul' : β → β → β) (f : α → β) (one x : α)
    (P : α → Prop) (hx : P x) (hmul : ∀ a b, P a → P b → P (mul a b))
    (hf : ∀ a b, P a → P b → f (mul a b) = mul' (f a) (f b)) (n : Nat) :
    f (powSq mul one x n) = powSq mul' (f one) (f x) n := by
  suffices ∀ fuel n, n ≤ fuel →
      f (powSq.go mul one x fuel n) = powSq.go mul' (f one) (f x) fuel n from
    this n n (Nat.le_refl n)
  intro fuel
  induction fuel with
  | zero => intro n _; rfl
  | succ fuel ih =>
    intro n hn
    match n with
    | 0 | 1 => rfl
    | n + 2 =>
      have hP : ∀ k, 1 ≤ k → k ≤ fuel → P (powSq.go mul one x fuel k) := fun k h₁ h₂ => by
        have := powSq_induction mul one x P hx hmul k h₁
        rwa [powSq, powSq.go_fuel mul one x k fuel k (Nat.le_refl k) h₂] at this
      simp only [powSq.go]
      split
      · rw [hf _ _ (hP _ (by omega) (by omega)) (hP _ (by omega) (by omega)), ih _ (by omega)]
      · rw [hf _ _ (hP _ (by omega) (by omega)) hx, ih _ (by omega)]

/-- The product of two optional values, `none` if either is `none`. -/
def optMul {F : Type} (mul : F → F → F) (a b : Option F) : Option F := do
  pure (mul (← a) (← b))

/-- The tree over optional values: `none` if `x` is `none` (and `n ≥ 1`), else the tree over
the value. -/
theorem powSq_optMul {F : Type} (mul : F → F → F) (one : F) (x : Option F) (n : Nat)
    (hn : 1 ≤ n) :
    powSq (optMul mul) (some one) x n = x.map (powSq mul one · n) := by
  cases x with
  | none =>
    exact powSq_induction (optMul mul) (some one) none (· = none) rfl
      (fun a b ha _ => by simp [optMul, ha]) n hn
  | some v =>
    exact (powSq_map mul (optMul mul) some one v (fun _ => True) trivial (fun _ _ _ _ => trivial)
      (fun _ _ _ _ => rfl) n).symm

inductive Ty where
  | u32
  | f32
  deriving Repr, DecidableEq

/-- An `f32` expression. -/
inductive FExpr where
  /-- An `f32` parameter or declaration. -/
  | var (name : String)
  /-- The decimal `m / 10 ^ e`, written with `e` digits after the decimal point and rounded
  to `f32` once. -/
  | lit (m e : Nat)
  | add (a b : FExpr)
  | sub (a b : FExpr)
  | mul (a b : FExpr)
  | div (a b : FExpr)
  /-- The `u32` value of `a` converted to `f32`. -/
  | ofU32 (a : Expr)
  /-- `x ^ n` for the `f32` variable `x`: the tree of `*` of `powSq`, each product rounded
  once. -/
  | pow (x : String) (n : Nat)
  deriving Repr, DecidableEq

structure F32Program where
  params : List (String × Ty)
  body : List Stmt
  /-- `f32` declarations `(name, init)`, in order, after the `u32` statements. -/
  decls : List (String × FExpr)
  result : FExpr
  deriving Repr, DecidableEq

/-- The explicit product tree of `x ^ n`, an expression without powers: the tree of `powSq`
with `*` at each node, the variable `x` at each leaf, and the literal `1.0` for `n = 0`.
`x ^ n` means this tree (`FExpr.pow_evalWith_powTree`), and both lowerings print it
(`Ir.FExpr.toRust_pow`, `Ir.FExpr.toWgsl_pow`). -/
def FExpr.powTree (x : String) (n : Nat) : FExpr :=
  powSq .mul (.lit 1 0) (.var x) n

theorem FExpr.powTree_two (x : String) : FExpr.powTree x 2 = .mul (.var x) (.var x) := rfl

theorem FExpr.powTree_three (x : String) :
    FExpr.powTree x 3 = .mul (.mul (.var x) (.var x)) (.var x) := rfl

/-- `x ^ 4 = (x * x) * (x * x)`: three products, the square computed twice. -/
theorem FExpr.powTree_four (x : String) :
    FExpr.powTree x 4 = .mul (.mul (.var x) (.var x)) (.mul (.var x) (.var x)) := rfl

theorem FExpr.powTree_five (x : String) :
    FExpr.powTree x 5 = .mul (.mul (.mul (.var x) (.var x)) (.mul (.var x) (.var x))) (.var x) :=
  rfl

section F32

variable {F : Type} (ops : Binary32Ops F)

/-- The value of an `f32` expression: `env` holds the `u32` variables, `fenv` the `f32`
variables, the head innermost. -/
def FExpr.evalWith (env : Env) (fenv : List (String × F)) : FExpr → Option F
  | .var n => fenv.lookup n
  | .lit m e => some (ops.ofDecimal m e)
  | .add a b => do pure (ops.add (← a.evalWith env fenv) (← b.evalWith env fenv))
  | .sub a b => do pure (ops.sub (← a.evalWith env fenv) (← b.evalWith env fenv))
  | .mul a b => do pure (ops.mul (← a.evalWith env fenv) (← b.evalWith env fenv))
  | .div a b => do pure (ops.div (← a.evalWith env fenv) (← b.evalWith env fenv))
  | .ofU32 a => do pure (ops.ofU32 (← a.eval env))
  | .pow x n => do pure (powSq ops.mul (ops.ofDecimal 1 0) (← fenv.lookup x) n)

/-- The environments at the start of the body: each `u32` parameter bound, immutably, to
its argument (`.inl`), and each `f32` parameter to its argument (`.inr`). An argument of
the wrong type, or a different number of arguments, has none. -/
def bindParams : List (String × Ty) → List (BitVec 32 ⊕ F) → Option (Env × List (String × F))
  | [], [] => some ([], [])
  | (n, .u32) :: ps, .inl v :: as => do
    let (env, fenv) ← bindParams ps as
    pure ((n, false, v) :: env, fenv)
  | (n, .f32) :: ps, .inr x :: as => do
    let (env, fenv) ← bindParams ps as
    pure (env, (n, x) :: fenv)
  | _, _ => none

/-- Run the `f32` declarations: each initializer is evaluated once, and its value is bound
in front of `fenv`, where the later declarations and the result read it. -/
def execFDecls (env : Env) : List (String × FExpr) → List (String × F) → Option (List (String × F))
  | [], fenv => some fenv
  | (n, e) :: ds, fenv => do execFDecls env ds ((n, ← e.evalWith ops env fenv) :: fenv)

/-- The value the program returns on `args`, over the binary32 interface `ops`. -/
def F32Program.evalWith (p : F32Program) (args : List (BitVec 32 ⊕ F)) : Option F :=
  if (p.params.map (·.1)).Nodup then do
    let (env, fenv) ← bindParams p.params args
    let env ← execStmts env p.body
    let fenv ← execFDecls ops env p.decls fenv
    p.result.evalWith ops env fenv
  else none

/-- A power means its explicit product tree, over every binary32 interface: for `n ≥ 1`,
`x ^ n` has the value of `FExpr.powTree x n`, with each product rounded once by `ops.mul`.
(`x ^ 0` is `1.0` once `x` is bound; `FExpr.checked` admits `2 ≤ n ≤ 16` only.) -/
theorem FExpr.pow_evalWith_powTree (env : Env) (fenv : List (String × F)) (x : String)
    (n : Nat) (hn : 1 ≤ n) :
    (FExpr.pow x n).evalWith ops env fenv = (FExpr.powTree x n).evalWith ops env fenv := by
  have hone : (FExpr.lit 1 0).evalWith ops env fenv = some (ops.ofDecimal 1 0) := rfl
  rw [FExpr.powTree, powSq_map _ (optMul ops.mul) (FExpr.evalWith ops env fenv) _ _
    (fun _ => True) trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ => rfl), hone,
    powSq_optMul _ _ _ _ hn]
  simp only [FExpr.evalWith]
  cases fenv.lookup x <;> rfl

/-- The value of `x ^ 4` over every binary32 interface: `(x * x) * (x * x)`, three roundings
by `ops.mul`; none if `x` is unbound. -/
theorem FExpr.pow_four_evalWith (env : Env) (fenv : List (String × F)) (x : String) :
    (FExpr.pow x 4).evalWith ops env fenv =
      (fenv.lookup x).map fun v => ops.mul (ops.mul v v) (ops.mul v v) := by
  simp only [FExpr.evalWith]
  cases fenv.lookup x <;> rfl

end F32

/-- The value the program returns on `args` (`u32` arguments and `f32` bit patterns), in
IEEE 754 binary32 with round-to-nearest-even (`Binary32.rne`). -/
def F32Program.eval (p : F32Program) (args : List (BitVec 32 ⊕ BitVec 32)) : Option (BitVec 32) :=
  p.evalWith Binary32.rne args

/-- The expression reads a variable: an `f32` parameter, or a `u32` variable in a
conversion. -/
def FExpr.hasVar : FExpr → Bool
  | .var _ => true
  | .lit _ _ => false
  | .add a b | .sub a b | .mul a b | .div a b => a.hasVar || b.hasVar
  | .ofU32 a => a.hasVar
  | .pow _ n => n != 0

/-- Every literal is `Binary32.literalOk`; every `+`, `-`, `*` and `/` has an operand that
reads a variable; the operand of every conversion reads a variable and is
`Expr.checked`; the exponent of every power is between 2 and 16.

The literal bound keeps every literal finite in every rounding direction and within the
20 significant digits that WGSL keeps. The rule on operands keeps every `f32` operation and
conversion out of WGSL's const-expressions, which WGSL evaluates before the shader runs,
in `AbstractFloat` (binary64) when every operand is a literal, and where an overflow is a
shader-creation error; it also keeps the operand of a conversion from being an integer
literal, whose type Rust infers as `i32`. The tree of a power with `n ≥ 1` reads `x` at each
leaf, so each of its products reads a variable too; `x ^ 0` and `x ^ 1` are written `1.0`
and `x` instead, and the bound 16 bounds the printed tree, which has `n` leaves. -/
def FExpr.checked : FExpr → Bool
  | .var _ => true
  | .lit m e => Binary32.literalOk m e
  | .add a b | .sub a b | .mul a b | .div a b => (a.hasVar || b.hasVar) && a.checked && b.checked
  | .ofU32 a => a.hasVar && a.checked
  | .pow _ n => decide (2 ≤ n) && decide (n ≤ 16)

/-- The names of the `f32` parameters. -/
def F32Program.f32Params (p : F32Program) : List String :=
  (p.params.filter (·.2 == .f32)).map (·.1)

def Stmt.name : Stmt → String
  | .decl n _ | .assign n _ => n

/-- The names of the `f32` declarations. -/
def F32Program.declNames (p : F32Program) : List String :=
  p.decls.map (·.1)

/-- The names of the `f32` declarations are distinct, and none is the name of a parameter or
of a `u32` statement. -/
def F32Program.declNamesFresh (p : F32Program) : Bool :=
  decide p.declNames.Nodup &&
    p.declNames.all fun n => !(p.params.map (·.1)).contains n && !(p.body.map (·.name)).contains n

/-- The expression reads the `f32` variable `n`. -/
def FExpr.reads (n : String) : FExpr → Bool
  | .var m => m == n
  | .lit _ _ | .ofU32 _ => false
  | .add a b | .sub a b | .mul a b | .div a b => a.reads n || b.reads n
  | .pow m k => m == n && k != 0

/-- Every declaration of `ds` is read by a later declaration or by the result `r`. -/
def declsRead (r : FExpr) : List (String × FExpr) → Bool
  | [] => true
  | (n, _) :: ds => (ds.any (·.2.reads n) || r.reads n) && declsRead r ds

/-- Every `f32` declaration is read by a later declaration or by the result. -/
def F32Program.declsUsed (p : F32Program) : Bool :=
  declsRead p.result p.decls

/-- Every statement is checked (`Expr.checked`), no statement names an `f32` parameter,
every declaration and the result are `FExpr.checked`, the declaration names are fresh
(`declNamesFresh`), and every declaration is read by a later declaration or by the result
(`declsUsed`).

The rules on names are for Rust and WGSL, where names of both types share one scope, unlike
the IR, where the environments are separate: a `u32` declaration with the name of an `f32`
parameter, or an `f32` declaration with the name of a `u32` variable, would shadow it there.
WGSL also rejects a second declaration of a name in the function's scope, which a
declaration with the name of a parameter or of another declaration would be (naga 30.0.2
reports a redefinition for both).

The rule on reads is for Rust: a `let` that nothing reads draws rustc's `unused_variables`
lint, which `-D warnings` makes an error. Parameters and `u32` statements that nothing reads
draw the same lint and are not rejected here. -/
def F32Program.checked (p : F32Program) : Bool :=
  (p.body.all (fun s => s.expr.checked && !p.f32Params.contains s.name) &&
    p.decls.all (·.2.checked) && p.declNamesFresh && p.declsUsed && p.result.checked) &&
    (p.params.map (·.1) ++ Ir.declNames p.body ++ p.declNames).all (!Wgsl.predeclared.contains ·)

theorem F32Program.checked_body {p : F32Program} (h : p.checked = true) :
    ∀ s ∈ p.body, s.expr.checked = true := fun s hs => by
  simp only [F32Program.checked, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.1.1.1.1 s hs
  simp only [Bool.and_eq_true] at this
  exact this.1

theorem F32Program.checked_decls {p : F32Program} (h : p.checked = true) :
    ∀ d ∈ p.decls, d.2.checked = true := by
  simp only [F32Program.checked, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.1.1.1.2

theorem F32Program.checked_result {p : F32Program} (h : p.checked = true) :
    p.result.checked = true := by
  simp only [F32Program.checked, Bool.and_eq_true] at h
  exact h.1.2

/-- The error of the checked lowerings on an `F32Program` that is not checked. -/
def F32Program.uncheckedMessage : String :=
  Program.uncheckedMessage ++ ", or an f32 literal has more than 20 digits or exceeds the " ++
  "largest finite f32, or an f32 +, -, *, / has no variable in either operand, or a " ++
  "conversion to f32 has no variable, or the exponent of a power is not between 2 and 16, " ++
  "or a statement names an f32 parameter, or an f32 " ++
  "declaration names a parameter, a u32 statement or another f32 declaration, or an f32 " ++
  "declaration is read by neither a later declaration nor the result"

#guard (F32Program.mk [("x", .u32)] [] [] (.mul (.ofU32 (.shr (.var "x") 8)) (.lit 59604644775390625 24))).eval
  [.inl 0xFFFFFFFF] = some 0x3F7FFFFF
#guard (F32Program.mk [("w", .f32)] [] [] (.div (.var "w") (.lit 10000 1))).eval [.inr 0x447A0000] =
  some 0x3F800000
#guard (F32Program.mk [("w", .f32)] [] [] (.add (.var "w") (.lit 1 1))).eval [.inl 0] = none
#guard (F32Program.mk [("w", .f32), ("w", .u32)] [] [] (.var "w")).eval [.inr 0, .inl 0] = none
#guard (F32Program.mk [("a", .f32), ("b", .f32)] [] [] (.sub (.var "a") (.var "b"))).eval
  [.inr 0x3F800000, .inr 0x3F800000] = some 0
#guard (F32Program.mk [("w", .f32)] [] [] (.mul (.lit 2 0) (.lit 3 0))).checked = false
#guard (F32Program.mk [("w", .f32)] [] [] (.mul (.var "w") (.lit (10 ^ 20) 0))).checked = false
#guard (F32Program.mk [("w", .f32)] [.decl "w" (.lit 0)] [] (.var "w")).checked = false
#guard (F32Program.mk [("x", .u32)] [] [] (.ofU32 (.lit 5))).checked = false
#guard (F32Program.mk [("x", .u32)] [.decl "y" (.var "x")] [] (.ofU32 (.var "y"))).checked = true
-- f32 declarations: `x = w / 1000` once, then `x * x`; a declaration reads earlier ones.
#guard (F32Program.mk [("w", .f32)] [] [("x", .div (.var "w") (.lit 10000 1))]
  (.mul (.var "x") (.var "x"))).eval [.inr 0x447A0000] = some 0x3F800000
#guard (F32Program.mk [("w", .f32)] [] [("x", .div (.var "w") (.lit 10000 1)),
  ("y", .mul (.var "x") (.var "x"))] (.mul (.var "y") (.var "w"))).eval [.inr 0x447A0000] =
  some 0x447A0000
#guard (F32Program.mk [("w", .f32)] [] [("x", .div (.var "w") (.lit 10000 1)),
  ("y", .mul (.var "x") (.var "x"))] (.mul (.var "y") (.var "w"))).checked = true
-- A declaration cannot read a later one.
#guard (F32Program.mk [("w", .f32)] [] [("y", .mul (.var "x") (.var "w")),
  ("x", .var "w")] (.var "y")).eval [.inr 0x447A0000] = none
-- Declaration names: not a parameter, not a u32 statement, not another declaration.
#guard (F32Program.mk [("w", .f32)] [] [("w", .mul (.var "w") (.var "w"))] (.var "w")).checked = false
#guard (F32Program.mk [("a", .u32), ("w", .f32)] [] [("a", .var "w")] (.var "a")).checked = false
#guard (F32Program.mk [("a", .u32), ("w", .f32)] [.decl "t" (.var "a")] [("t", .var "w")]
  (.var "t")).checked = false
#guard (F32Program.mk [("w", .f32)] [] [("x", .var "w"), ("x", .var "w")] (.var "x")).checked = false
-- Every declaration is read by a later declaration or by the result.
#guard (F32Program.mk [("w", .f32)] [] [("x", .div (.var "w") (.lit 10000 1))]
  (.mul (.var "w") (.var "w"))).checked = false
#guard (F32Program.mk [("w", .f32)] [] [("x", .div (.var "w") (.lit 10000 1)),
  ("y", .mul (.var "x") (.var "x"))] (.mul (.var "x") (.var "w"))).checked = false
-- A declaration is checked like the result (here it is read, so only its check fails).
#guard (F32Program.mk [("w", .f32)] [] [("x", .mul (.lit 2 0) (.lit 3 0))]
  (.mul (.var "x") (.var "w"))).checked = false
#guard (F32Program.mk [("w", .f32)] [] [("x", .mul (.lit 2 0) (.var "w"))]
  (.mul (.var "x") (.var "w"))).checked = true
-- Predeclared WGSL identifiers are refused as names of parameters and declarations.
#guard (F32Program.mk [("f32", .f32)] [] [] (.var "f32")).checked = false
#guard (F32Program.mk [("w", .f32)] [] [("select", .var "w")] (.var "select")).checked = false
-- Powers: the tree of `powSq`.
#guard powSq (fun a b => s!"({a} * {b})") "1" "x" 4 = "((x * x) * (x * x))"
#guard powSq (fun a b => s!"({a} * {b})") "1" "x" 5 = "(((x * x) * (x * x)) * x)"
#guard powSq (fun a b => s!"({a} * {b})") "1" "x" 7 = "((((x * x) * x) * ((x * x) * x)) * x)"
#guard powSq (fun a b => s!"({a} * {b})") "1" "x" 1 = "x"
#guard powSq (fun a b => s!"({a} * {b})") "1" "x" 0 = "1"
-- `x ^ 4` is `(x * x) * (x * x)` in binary32: 1.1 ^ 4 (0x3F8CCCCD), as the explicit tree.
#guard (F32Program.mk [("x", .f32)] [] [] (.pow "x" 4)).eval [.inr 0x3F8CCCCD] =
  (F32Program.mk [("x", .f32)] [] [] (.mul (.mul (.var "x") (.var "x"))
    (.mul (.var "x") (.var "x")))).eval [.inr 0x3F8CCCCD]
#guard (F32Program.mk [("x", .f32)] [] [] (.pow "x" 3)).eval [.inr 0x40000000] = some 0x41000000
#guard (F32Program.mk [("x", .f32)] [] [] (.pow "y" 3)).eval [.inr 0x40000000] = none
#guard (F32Program.mk [("x", .f32)] [] [] (.pow "x" 2)).checked = true
#guard (F32Program.mk [("x", .f32)] [] [] (.pow "x" 16)).checked = true
#guard (F32Program.mk [("x", .f32)] [] [] (.pow "x" 1)).checked = false
#guard (F32Program.mk [("x", .f32)] [] [] (.pow "x" 0)).checked = false
#guard (F32Program.mk [("x", .f32)] [] [] (.pow "x" 17)).checked = false
-- A declaration read only by a power is read.
#guard (F32Program.mk [("w", .f32)] [] [("y", .div (.var "w") (.lit 10000 1))]
  (.pow "y" 4)).checked = true

end Evidentc.Ir
