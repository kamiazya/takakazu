import Evidentc.Target.Binary32
import Evidentc.Target.Identifier
import Evidentc.Target.Loop

/-!
# An IR over several `u32` variables, with constant-bound loops and `f32` results

A program has named `u32` parameters, a body of statements and a result expression. A
statement declares a new mutable variable (`decl`), assigns to one (`assign`), or runs a
list of statements a constant number of times (`loop`, see below). An
expression is a variable, a 32-bit literal, the bitwise `a ^ b`, `a & b`, `a | b` and the
complement `not a`, `a << k` or `a >> k` (logical), the
wrapping sum `a + b`, difference `a - b` and product `a * b` (modulo `2^32`), `a` rotated
left by `k`, where the shift and rotation amount `k` is a constant, the shifts `a << b` and `a >> b` (`shlBy`,
`shrBy`) by an expression `b` that is proven below `32` (`Expr.below32`), the quotient `a / b`
and the remainder `a % b` of unsigned division by a
divisor that is proven non-zero (`Expr.nonZero`), or `select op a b t f`, which is `t` if
the unsigned comparison `a op b` (`==` or `<`, `CmpOp`) holds and `f` otherwise. A
`select` evaluates all four operands and has no branch: it is a value chosen by a
comparison, which is how a fallback taken on a condition is written. There are no
branches, and the only loop is the constant-bound `loop`.
Masks and bit tests are written with `&`, `|` and `not`, or with shifts: `(x << k) >> k` keeps
the low `32 - k` bits, and `(x << j) >> 31` is bit `31 - j`.

The semantics is `BitVec 32`, with an environment like the one of the target ASTs
(`Evidentc.Rust.Env`, `Evidentc.Wgsl.Env`): a list of bindings (name, whether it is
mutable, value), innermost first. Reading a variable reads the innermost binding with
that name; an assignment needs a mutable binding; parameters are immutable. A program
whose parameter names are not distinct, or a call with the wrong number of arguments, has
no value. The IR does not bound the shift and rotation amounts, nor exclude a divisor of
`0` (it gives `a <<< b` and `a >>> b` the value `0` for `b ≥ 32`, and `a / 0` the value `0`
and `a % 0` the value `a`, as `BitVec` does); `Program.checked` excludes all of these, and
the target lowerings are checked with it.

## Proven bounds

The checks admit an operation whose operand must be bounded only where the bound follows from
the syntax of the operand, by a rule proven sound:

* the divisor of `/` and `%` is non-zero (`Expr.nonZero`, proven by `Expr.nonZero_eval`): a
  non-zero literal, a `select` of two non-zero values, or the guard `if a == 0 { t } else { a }`
  with `t` non-zero;
* the amount of a shift by an expression is below `32` (`Expr.below32`, proven by
  `Expr.below32_eval`): a literal below `32`, `a & b` with `a` or `b` below `32` (so `k & 31`),
  `a % m` with a literal `0 < m ≤ 32` (so `k % 32`), or a `select` of two values below `32`.

Rust panics in a debug build on a shift of `32` or more (and rustc rejects a constant one),
and WGSL takes a shift amount that is not a const-expression modulo `32`; under the bound
both agree with the IR.

## Loops

`loop i n body` is `for i in 0..n { body }` with `n` a literal: the body runs `n` times, the
`k`-th time (from `0`) with `i` bound, immutably, to the `u32` value `k`, and each time on the
variables as the previous time left them. There is no `break`, `continue` or early return, so
`n` is the number of iterations, and the semantics (`forRange`, structural recursion on `n`)
terminates by construction. The body reads the counter like any variable; it cannot assign
it (the binding is immutable, so an assignment has no value). The names that the body
declares are dropped at the end of each iteration (block scope, `dropScope`); the body
updates the variables declared before the loop by assignment, which persists. A loop is a
statement like the others, so a state-update program (`ArrayProgram`, in place or not) may
contain loops that update its variables, and loops may be nested. A counter that the body does
not read is best named with a leading `_` (as `_k`): rustc's `unused_variables` lint, which
`-D warnings` makes an error, reports an unread `for` pattern; the check does not reject it, as
it does not reject unread parameters (it rejects unread declarations and assignments,
`valuesRead`).

`Stmt.checked` bounds the counter: `n < 2^32`, so that `n` is a `u32` literal in both targets
and the counter, whose values are `0` to `n - 1`, is a `u32` that never wraps. It also
rejects a body that declares the counter's name: WGSL keeps such a declaration apart from the
counter that the loop increments only by renaming it (§ 9.4.4 For Statement), and the WGSL AST
semantics gives it no value, so that the printed code does not depend on that renaming. `Evidentc.Ir.Loop` proves that a loop whose body consists of assignments
(`assignsOnly`) is its body unrolled `n` times (`Ir.Stmt.exec_loop_unroll`), so that a loop-free
program and the theorems about it can stand in for such a loop; a body with declarations or
nested loops has the per-iteration forms (`exec_loop`, `exec_loop_succ`) instead.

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
`a - b`, `a * b`, `a / b`, the negation `-a`, the square root `√a`, the integer part `trunc a` (truncated toward
zero), `floor a` (rounded toward negative infinity), the conversion of a `u32` expression to `f32`, `x ^ n`, an `f32` variable `x` raised to
a constant natural number `n`, the `f32` value whose bit pattern is a word `w` (`FWord`):
an `f32` variable converted to `u32` (truncated toward zero), shifted left by constants, the
biased exponent field of an `f32` variable as an `f32` integer (`exponentField x`), or
`selectLt a b t f`, which is `t` if `a < b` and `f` otherwise (see Comparison below). An
`f32` variable is an `f32` parameter or a declaration. A declaration `(n, e)` binds `n`,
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

## Comparison

The one `f32` comparison is `a < b`, and its one use is the choice `selectLt a b t f` of one of
two `f32` values, which evaluates all four operands, as the `u32` `select` does. Over every
binary32 interface it is `Binary32Ops.lt`; in `Binary32.rne` it is IEEE 754 compareQuietLess
(`Binary32.lt`): false when either operand is a NaN (`Binary32.lt_of_isNaN_left`,
`Binary32.lt_of_isNaN_right`), false on two zeros of either sign (`Binary32.lt_zero_zero`), and
otherwise the order of the values, with `-∞` below and `+∞` above every finite value
(`Binary32.neg_inf_lt_of_isFinite`, `Binary32.lt_inf_of_isFinite`). The chosen value is returned
unchanged, NaN, infinity or signed zero, so nothing is rounded. `a > b` is `b < a`. `a ≤ b`
and `a ≥ b` written by exchanging the operands and the two values (`selectLt b a f t`) differ
from IEEE 754 compareQuietLessEqual where an operand is a NaN: they choose `t` there.
`FExpr.selectLe a b t f` gives compareQuietLessEqual (`Binary32.le`, `FExpr.selectLe_rne`),
with two more `selectLt` that choose `f` when an operand is a NaN, and `FExpr.step` is WGSL's
`step` written with it. `min`, `max` and `clamp` are
not primitives: they are `selectLt` (`FExpr.min`, `FExpr.max`, `FExpr.clamp`, whose values are
`FExpr.min_evalWith`, `FExpr.max_evalWith`, `FExpr.clamp_evalWith`), with `min` and `max` as
WGSL defines them through `<`, and both lowerings print that comparison and choice, not a
built-in function of the target. The built-ins differ from each other and from these on a
NaN, on two zeros of different signs and, for WGSL's `clamp`, when `lo > hi` (see
`FExpr.min`); printing the comparison keeps the result the model's, within the scope that the
target semantics state for `<` (`Evidentc/Target/Rust.lean`, `Evidentc/Target/Wgsl.lean`).
`FExpr.maxNum` and `FExpr.minNum` (the larger and the smaller operand, or the other operand when
one is a NaN) are `selectLt` too: `max` and `min` inside `FExpr.nanOr`, a test for a NaN by two
comparisons with literals (`FExpr.maxNum_rne`, `FExpr.minNum_rne`).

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
  /-- `a & b`, bitwise and. -/
  | and (a b : Expr)
  /-- `a | b`, bitwise or. -/
  | or (a b : Expr)
  /-- The bitwise complement of `a` (`!a` in Rust, `~a` in WGSL); the lowerings write it as
  `a ^ 0xFFFFFFFF` (`Ir.not_eq_xor_allOnes`). -/
  | not (a : Expr)
  /-- `a << k` -/
  | shl (a : Expr) (k : Nat)
  /-- `a >> k`, the logical (unsigned) right shift. -/
  | shr (a : Expr) (k : Nat)
  /-- `a + b` modulo `2^32`. -/
  | add (a b : Expr)
  /-- `a - b` modulo `2^32` (wrapping). -/
  | sub (a b : Expr)
  /-- `a * b` modulo `2^32`. -/
  | mul (a b : Expr)
  /-- `a` rotated left by `k` bits. -/
  | rotl (a : Expr) (k : Nat)
  /-- `a % b`, the remainder of the unsigned division of `a` by `b`. `Expr.checked` requires
  `b` to be non-zero (`Expr.nonZero`). -/
  | rem (a b : Expr)
  /-- `a / b`, the quotient of the unsigned division of `a` by `b` (rounded toward zero).
  `Expr.checked` requires `b` to be non-zero (`Expr.nonZero`), as for `%`, and `a` to read a
  variable. -/
  | div (a b : Expr)
  /-- `a << b`, where the amount `b` is an expression. The IR gives `a <<< b.toNat`, which is
  `0` for `b ≥ 32`; `Expr.checked` requires `b < 32` (`Expr.below32`). -/
  | shlBy (a b : Expr)
  /-- `a >> b`, the logical right shift by the expression `b`; the IR gives `a >>> b.toNat`,
  and `Expr.checked` requires `b < 32` (`Expr.below32`). -/
  | shrBy (a b : Expr)
  /-- `t` if `a op b` holds, and `f` otherwise. All four operands are evaluated; there is no
  branch. -/
  | select (op : CmpOp) (a b t f : Expr)
  deriving Repr, DecidableEq

inductive Stmt where
  /-- Declare a new mutable variable. -/
  | decl (name : String) (init : Expr)
  /-- Assign to a mutable variable. -/
  | assign (name : String) (rhs : Expr)
  /-- `for var in 0..count { body }`: run `body` `count` times, with `var` bound, immutably, to
  `0`, `1`, ..., `count - 1`; the names that `body` declares are dropped after each run. -/
  | loop (var : String) (count : Nat) (body : List Stmt)
  deriving Repr

/- `deriving DecidableEq` does not handle the nested occurrence `List Stmt` in Lean v4.19.0
("default handlers have not been implemented yet"), so the instance is written out, by
structural recursion. -/
mutual
/-- Decidable equality of statements. -/
def Stmt.decEq : (a b : Stmt) → Decidable (a = b)
  | .decl n e, .decl n' e' =>
    if h : n = n' ∧ e = e' then isTrue (by rw [h.1, h.2])
    else isFalse (by intro h'; cases h'; exact h ⟨rfl, rfl⟩)
  | .assign n e, .assign n' e' =>
    if h : n = n' ∧ e = e' then isTrue (by rw [h.1, h.2])
    else isFalse (by intro h'; cases h'; exact h ⟨rfl, rfl⟩)
  | .loop i n b, .loop i' n' b' =>
    match Stmt.decEqList b b' with
    | isTrue hb =>
      if h : i = i' ∧ n = n' then isTrue (by rw [h.1, h.2, hb])
      else isFalse (by intro h'; cases h'; exact h ⟨rfl, rfl⟩)
    | isFalse hb => isFalse (by intro h'; cases h'; exact hb rfl)
  | .decl .., .assign .. | .decl .., .loop .. | .assign .., .decl .. | .assign .., .loop ..
  | .loop .., .decl .. | .loop .., .assign .. => isFalse (by intro h; cases h)
/-- Decidable equality of lists of statements. -/
def Stmt.decEqList : (a b : List Stmt) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)
  | s :: ss, t :: ts =>
    match Stmt.decEq s t, Stmt.decEqList ss ts with
    | isTrue h₁, isTrue h₂ => isTrue (by rw [h₁, h₂])
    | isFalse h₁, _ => isFalse (by intro h; cases h; exact h₁ rfl)
    | _, isFalse h₂ => isFalse (by intro h; cases h; exact h₂ rfl)
end

instance : DecidableEq Stmt := Stmt.decEq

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
  | .and a b => do pure ((← a.eval env) &&& (← b.eval env))
  | .or a b => do pure ((← a.eval env) ||| (← b.eval env))
  | .not a => do pure (~~~(← a.eval env))
  | .shl a k => do pure ((← a.eval env) <<< k)
  | .shr a k => do pure ((← a.eval env) >>> k)
  | .add a b => do pure ((← a.eval env) + (← b.eval env))
  | .sub a b => do pure ((← a.eval env) - (← b.eval env))
  | .mul a b => do pure ((← a.eval env) * (← b.eval env))
  | .rotl a k => do pure ((← a.eval env).rotateLeft k)
  | .rem a b => do pure ((← a.eval env) % (← b.eval env))
  | .div a b => do pure ((← a.eval env) / (← b.eval env))
  | .shlBy a b => do pure ((← a.eval env) <<< (← b.eval env).toNat)
  | .shrBy a b => do pure ((← a.eval env) >>> (← b.eval env).toNat)
  | .select op a b t f => do
    let x ← a.eval env
    let y ← b.eval env
    let vt ← t.eval env
    let vf ← f.eval env
    pure (if op.apply x y then vt else vf)

mutual
/-- A loop runs `loopIter i body k` for `k = 0, ..., count - 1` (`forRange`; `Stmt.exec_loop`). -/
def Stmt.exec (env : Env) : Stmt → Option Env
  | .decl n e => do pure ((n, true, ← e.eval env) :: env)
  | .assign n rhs => do
    let (mu, _) ← env.lookup n
    if mu then
      let w ← rhs.eval env
      pure (env.set n w)
    else none
  | .loop i n body =>
    forRange (fun k e => (execStmts ((i, false, BitVec.ofNat 32 k) :: e) body).map (dropScope e))
      n env

def execStmts (env : Env) : List Stmt → Option Env
  | [] => some env
  | s :: ss => do execStmts (← s.exec env) ss
end

/-- One iteration of `loop i n body`, the `k`-th: `body` with `i` bound to `k`, then the
bindings it declared (and that of `i`) dropped. -/
def loopIter (i : String) (body : List Stmt) (k : Nat) (env : Env) : Option Env :=
  (execStmts ((i, false, BitVec.ofNat 32 k) :: env) body).map (dropScope env)

/-- A loop runs its iterations one after the other. -/
theorem Stmt.exec_loop (env : Env) (i : String) (n : Nat) (body : List Stmt) :
    (Stmt.loop i n body).exec env = forRange (loopIter i body) n env := by
  simp only [Stmt.exec]; rfl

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
  | .xor a b | .and a b | .or a b | .add a b | .sub a b | .mul a b | .rem a b | .div a b
  | .shlBy a b | .shrBy a b => a.hasVar || b.hasVar
  | .not a | .shl a _ | .shr a _ | .rotl a _ => a.hasVar
  | .select _ _ _ t f => t.hasVar || f.hasVar

/-- The expression is non-zero wherever it has a value (`Expr.nonZero_eval`): a literal other
than `0`; a `select` whose two values are non-zero; or the guard
`select .eq a (.lit 0) t a`, that is `if a == 0 then t else a`, with `t` non-zero, where `a`
is any expression. This is the condition on the divisor of `%`. -/
def Expr.nonZero : Expr → Bool
  | .lit v => v != 0
  | .select op a b t f => t.nonZero && (f.nonZero || (op == .eq && b == .lit 0 && f == a))
  | _ => false

/-- The expression is below `32` wherever it has a value (`Expr.below32_eval`): a literal
below `32`; `a & b` where `a` or `b` is below `32` (the and of two words is at most each of
them); `a % m` for a literal `m` with `0 < m ≤ 32`; or a `select` whose two values are below
`32`. This is the condition on the amount of a shift by an expression (`shlBy`, `shrBy`): so
`k & 31`, `k % 32` and `select .lt k (.lit 8) (.lit 3) (.lit 0)` are admitted amounts (the
comparison is not used), and a variable on its own is not. -/
def Expr.below32 : Expr → Bool
  | .lit v => decide (v.toNat < 32)
  | .and a b => a.below32 || b.below32
  | .rem _ (.lit m) => decide (0 < m.toNat) && decide (m.toNat ≤ 32)
  | .select _ _ _ t f => t.below32 && f.below32
  | _ => false

mutual
/-- The names that the statement declares: a declared variable, or the counter of a loop
and the names its body declares. -/
def Stmt.declNames : Stmt → List String
  | .decl n _ => [n]
  | .assign _ _ => []
  | .loop i _ body => i :: declNames body

/-- The names that the statements declare, in order, including those inside loops (which
are in an inner scope). -/
def declNames : List Stmt → List String
  | [] => []
  | .decl n _ :: ss => n :: declNames ss
  | .assign _ _ :: ss => declNames ss
  | .loop i c body :: ss => (Stmt.loop i c body).declNames ++ declNames ss
end

/- `decl` and `assign` recurse on the rest directly, as before loops were added, so that `decide`
on a long body does not nest an append per statement (which reaches the maximum recursion depth
of the elaborator). -/

/-- Every shift amount is below 32, every rotation amount is between 1 and 31, the left
operand of every shift (also by an expression), rotation, `+`, `*` and `/` reads a variable,
the divisor of every `/` and `%` is non-zero (`Expr.nonZero`), the amount of every shift by an
expression is below `32` (`Expr.below32`), and no comparison `a < b` of a `select` has the literal `0` as
`b` or the literal `2^32 - 1` as `a`. `Program.checked` also requires that every parameter and
declared name is `Target.validName`, as `ArrayProgram.checked` does: a lower snake case ASCII
identifier that is not a keyword or reserved word of Rust or WGSL, so that the printed name
parses as an identifier in both (`Evidentc.Target.Identifier`), and not a predeclared
identifier of WGSL (`Wgsl.predeclared`): a printed `select` names the predeclared `select`,
which such a name would shadow (§ 5 Declaration and Scope). The rule rejects the whole
predeclared list, not only the names whose shadowing breaks the printed code;
`Evidentc.Target.WgslPredeclared` gives the reasons. Both also require that every declaration
and assignment writes a value that may be read (`Program.valuesRead`, `ArrayProgram.valuesRead`;
see `valuesRead`), for rustc's `unused_variables` and `unused_assignments` lints; parameters
and loop counters that nothing reads are not rejected. Both (and `F32Program.checked`, for
its `u32` statements) also require that the names the body declares (loop counters and the
names declared in loop bodies included) are distinct and that none is a parameter: WGSL
rejects a second declaration of a name in the same scope, including one with the name of a
parameter (naga 30.0.2 reports a redefinition for `let x = a; var x = x ^ 1u;`), where Rust
accepts the shadowing. The rule also rejects a declaration in a loop body with the name of an
earlier declaration, which WGSL accepts in the inner scope; the IR gives every such program a
value, and the rule is about the printed text. Both (and `F32Program.checked`) also require
that every name that the body or a result reads is in scope and that every assignment assigns
a mutable variable in scope, whether or not the statement runs (`Ir.inScope`; see Scope below).

The bounds are what the lowering proofs need: Rust and WGSL reject a constant shift of 32
or more on `u32`, and the WGSL lowering writes a rotation by `k` with a shift by `32 - k`.
A shift by an expression of `32` or more panics in a debug build of Rust and is taken modulo
`32` by WGSL; the target semantics give it no value, and the lowering theorems use the bound
through `Expr.below32_eval`.
A left operand that reads a variable keeps every shift, `+`, `-` and `*` out of WGSL's
const-expressions, whose extra rules on shifted-out bits and on overflow the WGSL AST
semantics does not give a value (see `Evidentc.Wgsl`); for a rotation, `+`, `-` and `*` it is
also the receiver of a Rust method call, whose type must be `u32` rather than an integer
literal of unknown type (see `Evidentc.Rust`). The divisor rule is for both targets: in
Rust, `a % 0` and `a / 0` panic, and a constant divisor of `0` is rejected by rustc; in WGSL,
`a % 0u` and `a / 0u` are a shader-creation error when the divisor is a const-expression, and
`0` and `a` otherwise (§ 8.8 Arithmetic Expressions of the WGSL specification). The target
semantics give `%` and `/` by zero no value, and the IR gives them `a` and `0`
(`BitVec.umod`, `BitVec.udiv`), so the lowering theorems use the rule through
`Expr.nonZero_eval`. The left operand of `/` reads a variable so that no `/` is a WGSL
const-expression, which the WGSL AST semantics gives no value (as for `+` and `*`). The rule on comparisons is for Rust: such a comparison is
always false, and rustc's `unused_comparisons` lint ("comparison is useless due to type
limits"), which `-D warnings` makes an error, reports it (rustc 1.97.1); the `select` is its
second value. -/
def Expr.checked : Expr → Bool
  | .var _ | .lit _ => true
  | .xor a b | .and a b | .or a b => a.checked && b.checked
  | .not a => a.checked
  | .shl a k | .shr a k => decide (k < 32) && a.hasVar && a.checked
  | .add a b | .sub a b | .mul a b => a.hasVar && a.checked && b.checked
  | .rotl a k => decide (0 < k) && decide (k < 32) && a.hasVar && a.checked
  | .rem a b => b.nonZero && a.checked && b.checked
  | .div a b => b.nonZero && a.hasVar && a.checked && b.checked
  | .shlBy a b | .shrBy a b => b.below32 && a.hasVar && a.checked && b.checked
  | .select op a b t f => a.checked && b.checked && t.checked && f.checked &&
    !(op == .lt && (b == .lit 0 || a == .lit 0xFFFFFFFF))

mutual
/-- The expression of a declaration or an assignment is `Expr.checked`; a loop has a count
below `2^32`, a body that does not declare the counter's name, and a checked body.

The count is printed as a `u32` literal in both targets (`32u32` in Rust, `32u` in WGSL),
which must be below `2^32`, and the counter takes the values `0` to `count - 1` as a `u32`.
In WGSL the counter is a `var` that the loop increments; the semantics of the WGSL AST gives a
body that declares its name no value (see `Evidentc.Wgsl`), so the check rejects it. -/
def Stmt.checked : Stmt → Bool
  | .decl _ e | .assign _ e => e.checked
  | .loop i n body => decide (n < 2 ^ 32) && !(declNames body).contains i && stmtsChecked body

/-- Every statement is `Stmt.checked`. -/
def stmtsChecked : List Stmt → Bool
  | [] => true
  | s :: ss => s.checked && stmtsChecked ss
end

theorem stmtsChecked_iff (ss : List Stmt) :
    stmtsChecked ss = true ↔ ∀ s ∈ ss, s.checked = true := by
  induction ss with
  | nil => simp [stmtsChecked]
  | cons s ss ih => simp [stmtsChecked, ih]

/-! ## Which bindings are assigned, and which values are read

Two analyses of the statements, both by name and aware of shadowing: a declaration of `n`
hides the earlier binding of `n` for the rest of its block, and the counter of a loop hides
it in the body.

* `assigned n ss`: some statement of `ss` assigns the binding of `n` that is in scope before
  `ss`, including in a loop body, which may run several times. The lowerings print a
  declaration that no later statement of its block assigns as an immutable binding (`let` in
  Rust and WGSL; `Evidentc.Ir.Let`), so that rustc's `unused_mut` lint has nothing to report.
* `live n k ss`: the value that the binding of `n` in scope before `ss` holds may be read:
  `ss` reads it before it assigns `n` or declares `n` again, or `ss` does neither and `k`,
  which says whether the value is read after `ss`. A loop may run zero times, and its body
  may run again after it ends, as rustc's liveness analysis assumes; the count is not
  consulted. `valuesRead` requires that the value of every declaration and every assignment
  may be read in this sense: otherwise rustc reports an unread variable (`unused_variables`)
  or an unread assignment (`unused_assignments`), which `-D warnings` makes an error. That
  An assignment of a variable to itself (`x = x`) is also rejected: rustc reports it
  (`self_assignment`). That
  the analysis reports everything rustc reports is tested on the emitted code (rustc with
  `-D warnings`), not proven; it does not model rustc. -/

/-- The expression reads the variable `n`. -/
def Expr.reads (n : String) : Expr → Bool
  | .var m => m == n
  | .lit _ => false
  | .xor a b | .and a b | .or a b | .add a b | .sub a b | .mul a b | .rem a b | .div a b
  | .shlBy a b | .shrBy a b => a.reads n || b.reads n
  | .not a | .shl a _ | .shr a _ | .rotl a _ => a.reads n
  | .select _ a b t f => a.reads n || b.reads n || t.reads n || f.reads n

mutual
/-- The statement assigns the binding of `n` that is in scope before it: it is an assignment
to `n`, or a loop whose counter is not `n` and whose body assigns that binding. -/
def Stmt.assigns (n : String) : Stmt → Bool
  | .decl _ _ => false
  | .assign m _ => m == n
  | .loop i _ body => i != n && assigned n body

/-- The statements assign the binding of `n` that is in scope before them, before a
declaration of `n` among them hides it. -/
def assigned (n : String) : List Stmt → Bool
  | [] => false
  | .decl m _ :: ss => m != n && assigned n ss
  | .assign m _ :: ss => m == n || assigned n ss
  | .loop i c body :: ss => (Stmt.loop i c body).assigns n || assigned n ss
end

mutual
/-- The value of the binding of `n` in scope before the statement may be read: by the
statement, or, if the statement neither assigns nor declares `n`, after it (`k`). A loop
reads it if its body reads it before assigning or declaring `n`; it may run zero times. -/
def Stmt.live (n : String) (k : Bool) : Stmt → Bool
  | .decl m e | .assign m e => e.reads n || (m != n && k)
  | .loop i _ body => (i != n && live n false body) || k

/-- The value of the binding of `n` in scope before the statements may be read: by one of
them before `n` is assigned or declared again, or, if neither happens, after them (`k`). -/
def live (n : String) (k : Bool) : List Stmt → Bool
  | [] => k
  | s :: ss => s.live n (live n k ss)
end

mutual
/-- The value that the statement writes may be read, where `after m` says whether the value
of the binding of `m` in scope after the statement may be read. In a loop, the body is
checked with its own block: a name that the body declares (or its counter) is dropped at the
end of the body, and a name declared before the loop is read after the body by the next
iteration or after the loop. -/
def Stmt.valuesRead (after : String → Bool) : Stmt → Bool
  | .decl m _ => after m
  | .assign m e => after m && e != .var m
  | .loop i _ body =>
    valuesRead (fun m => (i != m && live m false body) || after m) (fun _ => false) [i] body

/-- The value of every declaration and assignment in the block `ss` may be read (`live`).
`outer m` says whether the value of a binding of `m` from before the block may be read after
it, `inner m` the same for a binding that the block declares, and `locals` lists the names
the block has declared so far. -/
def valuesRead (outer inner : String → Bool) (locals : List String) : List Stmt → Bool
  | [] => true
  | .decl m e :: ss =>
    (Stmt.decl m e).valuesRead (fun n => live n (if (m :: locals).contains n then inner n else outer n) ss) &&
      valuesRead outer inner (m :: locals) ss
  | .assign m e :: ss =>
    (Stmt.assign m e).valuesRead (fun n => live n (if locals.contains n then inner n else outer n) ss) &&
      valuesRead outer inner locals ss
  | .loop i c body :: ss =>
    (Stmt.loop i c body).valuesRead
        (fun n => live n (if locals.contains n then inner n else outer n) ss) &&
      valuesRead outer inner locals ss
end

/-! ## Scope

Every check of the IR also requires that every name that a statement or a result reads is in
scope where it is read, and that every assignment assigns a mutable variable in scope. The
analysis is syntactic: it does not depend on whether a statement runs, so a statement in a
loop of count `0`, which the IR never runs, is analysed like any other. The IR's semantics
gives a read of an unbound name, or an assignment to a parameter or a loop counter, no value
only when the statement runs; the printed code is rejected either way (rustc 1.97.1: E0425
for a name that is not in scope, E0384 for an assignment to an immutable binding; naga 30.0.2:
no definition in scope, an invalid left-hand side of an assignment).

In scope are the parameters, the names that the earlier statements of the enclosing blocks
declare, and the counters of the enclosing loops; the names that a loop body declares are
not in scope after it, nor is its counter. The mutable variables in scope are the declared
ones (`decl`) that no counter (or load, in an indexed program) of the same name hides. -/

/-- Every variable that the expression reads is in `vars`. -/
def Expr.within (vars : List String) : Expr → Bool
  | .var n => vars.contains n
  | .lit _ => true
  | .xor a b | .and a b | .or a b | .add a b | .sub a b | .mul a b | .rem a b | .div a b
  | .shlBy a b | .shrBy a b => a.within vars && b.within vars
  | .not a | .shl a _ | .shr a _ | .rotl a _ => a.within vars
  | .select _ a b t f => a.within vars && b.within vars && t.within vars && f.within vars

mutual
/-- The statement reads only names in `vars` and assigns only names in `muts`, the mutable
variables in scope; a loop body is analysed with its counter in scope, and not mutable. -/
def Stmt.inScope (vars muts : List String) : Stmt → Bool
  | .decl _ e => e.within vars
  | .assign n e => muts.contains n && e.within vars
  | .loop i _ body => inScope (i :: vars) (muts.filter (· != i)) (fun _ => true) body

/-- The statements are `Stmt.inScope`, each with the names that the earlier ones declare in
scope (and mutable), and `after` holds of the names in scope after them. -/
def inScope (vars muts : List String) (after : List String → Bool) : List Stmt → Bool
  | [] => after vars
  | s :: ss => s.inScope vars muts && match s with
    | .decl n _ => inScope (n :: vars) (n :: muts) after ss
    | _ => inScope vars muts after ss
end

/-- Every declaration and assignment of the body writes a value that may be read, by a later
statement or by the result. -/
def Program.valuesRead (p : Program) : Bool :=
  Ir.valuesRead p.result.reads p.result.reads [] p.body

/-- The check before lowering (the section of that name). The declared names are compared with
each other and with the parameters through their codes (`Target.nameCode`, `Target.wordIn`),
which `decide +kernel` compares more cheaply than strings; `Program.checked_eq` states it with
`String` equality. -/
def Program.checked (p : Program) : Bool :=
  stmtsChecked p.body && p.result.checked &&
    (p.params ++ declNames p.body).all Target.validName && p.valuesRead &&
    decide ((declNames p.body).map Target.nameCode).Nodup &&
    (declNames p.body).all (!Target.wordIn p.params ·) &&
    Ir.inScope p.params [] (fun vs => p.result.within vs) p.body

theorem Program.checked_eq (p : Program) :
    p.checked = (stmtsChecked p.body && p.result.checked &&
      (p.params ++ declNames p.body).all Target.validName && p.valuesRead &&
      decide (declNames p.body).Nodup && (declNames p.body).all (!p.params.contains ·) &&
      Ir.inScope p.params [] (fun vs => p.result.within vs) p.body) := by
  simp only [Program.checked, Target.nodup_map_nameCode, Target.wordIn, Target.codeMem_nameCode]

/-- The parts of `Program.checked` that the lowering proofs use, as propositions. -/
theorem Program.checked_parts {p : Program} (h : p.checked = true) :
    stmtsChecked p.body = true ∧ p.result.checked = true := by
  rw [Program.checked_eq] at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1

/-- The error of the checked lowerings on a program that is not checked. -/
def Program.uncheckedMessage : String :=
  "a shift amount is 32 or more, a rotation amount is 0 or 32 or more, a shift, " ++
  "rotation, +, -, * or / has no variable in its left operand, or the divisor of a / or % is not " ++
  "a non-zero literal, a select of two non-zero values, or a guard if a == 0 then t else a, " ++
  "or the amount of a shift by an expression is not a literal below 32, an & with an operand " ++
  "below 32, a % by a literal from 1 to 32, or a select of two amounts below 32, " ++
  "or a comparison a < b has the literal 0 as b or the literal 2^32 - 1 as a, " ++
  "or a loop count is 2^32 or more, or a loop body declares the loop's counter, " ++
  "or a parameter or declared name is not a lower snake case ASCII identifier, or is a " ++
  "keyword or reserved word of Rust or WGSL, or is a predeclared WGSL identifier, " ++
  "or a declaration or an assignment writes a value that no later statement or result reads, " ++
  "or the body declares a name twice or declares the name of a parameter, " ++
  "or a statement or a result reads a name that is not in scope, or a statement assigns a " ++
  "name that is not a mutable variable in scope (a parameter, a loop counter or an " ++
  "undeclared name), even where the statement never runs"

/-- Where a non-zero expression has a value, the value is not `0`. -/
theorem Expr.nonZero_eval (env : Env) :
    ∀ (e : Expr) (v : BitVec 32), e.nonZero = true → e.eval env = some v → v ≠ 0
  | .lit w, v, h, he => by
    simp only [Expr.nonZero, bne_iff_ne, ne_eq] at h
    simp only [Expr.eval, Option.some.injEq] at he
    exact he ▸ h
  | .select op a b t f, v, h, he => by
    simp only [Expr.nonZero, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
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
  | .var _, _, h, _ | .xor _ _, _, h, _ | .and _ _, _, h, _ | .or _ _, _, h, _
  | .not _, _, h, _ | .shl _ _, _, h, _ | .shr _ _, _, h, _
  | .add _ _, _, h, _ | .sub _ _, _, h, _ | .mul _ _, _, h, _ | .rotl _ _, _, h, _ | .rem _ _, _, h, _
  | .div _ _, _, h, _ | .shlBy _ _, _, h, _ | .shrBy _ _, _, h, _ => by
    simp [Expr.nonZero] at h

/-- Where an expression that is `Expr.below32` has a value, the value is below `32`. -/
theorem Expr.below32_eval (env : Env) :
    ∀ (e : Expr) (v : BitVec 32), e.below32 = true → e.eval env = some v → v.toNat < 32
  | .lit w, v, h, he => by
    simp only [Expr.below32, decide_eq_true_eq] at h
    simp only [Expr.eval, Option.some.injEq] at he
    exact he ▸ h
  | .and a b, v, h, he => by
    simp only [Expr.below32, Bool.or_eq_true] at h
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨x, hx, y, hy, rfl⟩ := he
    rw [BitVec.toNat_and]
    rcases h with ha | hb
    · exact Nat.lt_of_le_of_lt Nat.and_le_left (Expr.below32_eval env a x ha hx)
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (Expr.below32_eval env b y hb hy)
  | .rem a (.lit m), v, h, he => by
    simp only [Expr.below32, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Option.bind_some] at he
    obtain ⟨x, _, rfl⟩ := he
    rw [BitVec.toNat_umod]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ h.1) h.2
  | .select op a b t f, v, h, he => by
    simp only [Expr.below32, Bool.and_eq_true] at h
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨x, _, y, _, vt, ht, vf, hf, rfl⟩ := he
    split
    · exact Expr.below32_eval env t vt h.1 ht
    · exact Expr.below32_eval env f vf h.2 hf
  | .rem _ (.var _), _, h, _ | .rem _ (.xor _ _), _, h, _ | .rem _ (.and _ _), _, h, _
  | .rem _ (.or _ _), _, h, _ | .rem _ (.not _), _, h, _ | .rem _ (.shl _ _), _, h, _
  | .rem _ (.shr _ _), _, h, _ | .rem _ (.add _ _), _, h, _ | .rem _ (.sub _ _), _, h, _ | .rem _ (.mul _ _), _, h, _
  | .rem _ (.rotl _ _), _, h, _ | .rem _ (.rem _ _), _, h, _ | .rem _ (.div _ _), _, h, _
  | .rem _ (.shlBy _ _), _, h, _ | .rem _ (.shrBy _ _), _, h, _
  | .rem _ (.select _ _ _ _ _), _, h, _
  | .var _, _, h, _ | .xor _ _, _, h, _ | .or _ _, _, h, _ | .not _, _, h, _
  | .shl _ _, _, h, _ | .shr _ _, _, h, _ | .add _ _, _, h, _ | .sub _ _, _, h, _ | .mul _ _, _, h, _
  | .rotl _ _, _, h, _ | .div _ _, _, h, _ | .shlBy _ _, _, h, _ | .shrBy _ _, _, h, _ => by
    simp [Expr.below32] at h

/-- A shift amount below 32, as a 32-bit literal, has its own value; used by the lowering
proofs. -/
theorem shiftAmount (k : Nat) (h : k < 32) : (BitVec.ofNat 32 k).toNat = k := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

/-- The complement is the xor with the literal `0xFFFFFFFF`, which is how both lowerings write
`Expr.not` (`BitVec.xor_allOnes` of Lean core). -/
theorem not_eq_xor_allOnes (x : BitVec 32) : ~~~x = x ^^^ 0xFFFFFFFF := by
  have h : (0xFFFFFFFF : BitVec 32) = BitVec.allOnes 32 := by decide
  rw [h, BitVec.xor_allOnes]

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
  · simp [hik, BitVec.getLsbD_of_ge x (32 - k + i) (by omega)]

#guard (Program.mk ["a", "b"] [.decl "y" (.var "a"), .assign "y" (.xor (.var "y") (.var "b"))]
  (.var "y")).eval [5, 3] = some 6
#guard (Program.mk ["a"] [.assign "a" (.var "a")] (.var "a")).eval [5] = none
-- Bitwise and, or and complement, on literals too (no rule on their operands).
#guard (Program.mk ["a", "b"] [] (.and (.var "a") (.var "b"))).eval [0xF0F0, 0xFF00] = some 0xF000
#guard (Program.mk ["a", "b"] [] (.or (.var "a") (.var "b"))).eval [0xF0F0, 0xFF00] = some 0xFFF0
#guard (Program.mk ["a"] [] (.not (.var "a"))).eval [0x0000FFFF] = some 0xFFFF0000
#guard (Program.mk ["a"] [] (.or (.and (.lit 6) (.lit 3)) (.not (.var "a")))).checked
#guard (Program.mk ["a"] [] (.and (.var "a") (.shl (.lit 1) 3))).checked = false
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
-- `a - b` wraps modulo `2^32`, and its left operand reads a variable, as for `+` and `*`.
#guard (Program.mk ["a", "b"] [] (.sub (.var "a") (.var "b"))).eval [3, 5] = some 0xFFFFFFFE
#guard (Program.mk ["a", "b"] [] (.sub (.var "a") (.var "b"))).checked = true
#guard (Program.mk ["a"] [] (.sub (.lit 0) (.var "a"))).checked = false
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
-- `/`: the divisor must be non-zero and the dividend must read a variable; `/` by zero has
-- the value of `BitVec.udiv`.
#guard (Program.mk ["a", "b"] [] (.div (.var "a") (.lit 7))).eval [100, 0] = some 14
#guard (Program.mk ["a", "b"] [] (.div (.var "a") (.lit 7))).checked
#guard (Program.mk ["a", "b"] [] (.div (.var "a") (.lit 0))).checked = false
#guard (Program.mk ["a", "b"] [] (.div (.var "a") (.var "b"))).checked = false
#guard (Program.mk ["a", "b"] [] (.div (.var "a") (.var "b"))).eval [5, 0] = some 0
#guard (Program.mk ["a", "b"] [] (.div (.lit 7) (.lit 2))).checked = false
#guard (Program.mk ["a", "b"] [] (.div (.var "a") (.select .eq (.var "b") (.lit 0) (.lit 1) (.var "b")))).checked
#guard (Program.mk ["a", "b"] [] (.div (.var "a") (.select .eq (.var "b") (.lit 0) (.lit 1) (.var "b")))).eval
  [100, 7] = some 14
-- Shifts by an expression: the amount must be proven below 32 (`Expr.below32`).
#guard (Program.mk ["a", "k"] [] (.shlBy (.var "a") (.and (.var "k") (.lit 31)))).eval [1, 35] = some 8
#guard (Program.mk ["a", "k"] [] (.shrBy (.var "a") (.rem (.var "k") (.lit 32)))).eval [0x80, 33] = some 0x40
#guard (Program.mk ["a", "k"] [] (.shlBy (.var "a") (.and (.var "k") (.lit 31)))).checked
#guard (Program.mk ["a", "k"] [] (.shlBy (.var "a") (.and (.lit 24) (.var "k")))).checked
#guard (Program.mk ["a", "k"] [] (.shrBy (.var "a") (.rem (.var "k") (.lit 32)))).checked
#guard (Program.mk ["a", "k"] [] (.shrBy (.var "a") (.lit 31))).checked
#guard (Program.mk ["a", "k"] []
  (.shrBy (.var "a") (.select .lt (.var "k") (.lit 8) (.var "k") (.lit 0)))).checked = false
#guard (Program.mk ["a", "k"] []
  (.shrBy (.var "a") (.select .lt (.var "k") (.lit 8) (.lit 3) (.lit 0)))).checked
-- Rejected: an unbounded amount, a literal 32, a mask that lets 32 through, `% 33`, `% 0`, and a
-- shifted operand that reads no variable. The IR gives a shift by 32 or more the value 0.
#guard (Program.mk ["a", "k"] [] (.shlBy (.var "a") (.var "k"))).checked = false
#guard (Program.mk ["a", "k"] [] (.shlBy (.var "a") (.var "k"))).eval [1, 32] = some 0
#guard (Program.mk ["a", "k"] [] (.shlBy (.var "a") (.lit 32))).checked = false
#guard (Program.mk ["a", "k"] [] (.shlBy (.var "a") (.and (.var "k") (.lit 32)))).checked = false
#guard (Program.mk ["a", "k"] [] (.shlBy (.var "a") (.rem (.var "k") (.lit 33)))).checked = false
#guard (Program.mk ["a", "k"] [] (.shlBy (.var "a") (.rem (.var "k") (.lit 0)))).checked = false
#guard (Program.mk ["a", "k"] [] (.shlBy (.lit 1) (.and (.var "k") (.lit 31)))).checked = false
-- `select`: unsigned comparison.
#guard (Program.mk ["a", "b"] [] (.select .lt (.var "a") (.var "b") (.lit 1) (.lit 0))).eval
  [0xFFFFFFFF, 1] = some 0
#guard (Program.mk ["a", "b"] [] (.select .lt (.var "a") (.var "b") (.lit 1) (.lit 0))).eval [1, 2] = some 1
#guard (Program.mk ["a", "b"] [] (.select .eq (.var "a") (.var "b") (.var "a") (.lit 9))).eval [3, 3] = some 3
-- A comparison `a < 0` or `2^32 - 1 < a` is always false; rustc -D warnings rejects it
-- (`unused_comparisons`). `a == 0`, `0 < a` and `a < 2^32 - 1` are kept.
#guard (Program.mk ["a"] [] (.select .lt (.var "a") (.lit 0) (.lit 1) (.var "a"))).eval [5] = some 5
#guard (Program.mk ["a"] [] (.select .lt (.var "a") (.lit 0) (.lit 1) (.var "a"))).checked = false
#guard (Program.mk ["a"] [] (.select .lt (.lit 0xFFFFFFFF) (.var "a") (.lit 1) (.var "a"))).checked = false
#guard (Program.mk ["a"] [] (.select .lt (.lit 0) (.var "a") (.lit 1) (.var "a"))).checked
#guard (Program.mk ["a"] [] (.select .lt (.var "a") (.lit 0xFFFFFFFF) (.lit 1) (.var "a"))).checked
#guard (Program.mk ["a"] [] (.select .eq (.var "a") (.lit 0) (.lit 1) (.var "a"))).checked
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
#guard (Program.mk ["f32"] [] (.var "f32")).checked = false
-- The whole list is rejected, also names whose shadowing leaves the printed function valid
-- (naga 30.0.2 accepts `fn f(u32: u32) -> u32 { return u32; }`): see
-- `Evidentc.Target.WgslPredeclared`.
#guard (Program.mk ["u32"] [] (.var "u32")).checked = false
#guard (Program.mk ["a"] [.decl "min" (.var "a")] (.var "min")).checked = false
#guard (Program.mk ["a"] [.decl "mn" (.var "a")] (.var "mn")).checked
-- An assignment of a variable to itself is rejected (rustc: self_assignment).
#guard (Program.mk ["a", "b"] [.decl "y" (.var "b"), .assign "y" (.var "y")] (.xor (.var "a") (.var "y"))).checked = false
-- Names that are not identifiers, or are keywords or reserved words of Rust or WGSL
-- (`Evidentc.Target.Identifier`): the IR gives a value, the printed code would not parse.
#guard (Program.mk ["let"] [] (.var "let")).eval [1] = some 1
#guard ["let", "a b", "fn", "loop", "struct", "type", "1a", "", "_", "__x", "A", "None", "δ"].all
  fun n => !(Program.mk [n] [] (.var n)).checked
#guard ["let", "a b", "in", "gen"].all
  fun n => !(Program.mk ["a"] [.decl n (.var "a")] (.var n)).checked
#guard !(Program.mk ["a"] [.decl "s" (.var "a"), .loop "loop" 2 []] (.var "s")).checked
#guard ["a", "s0", "_a", "x_1", "state"].all fun n => (Program.mk [n] [] (.var n)).checked
-- Loops: `s = a; for i in 0..4 { s = s + i }` gives `a + 0 + 1 + 2 + 3`.
#guard (Program.mk ["a"] [.decl "s" (.var "a"), .loop "i" 4 [.assign "s" (.add (.var "s") (.var "i"))]]
  (.var "s")).eval [10] = some 16
#guard (Program.mk ["a"] [.decl "s" (.var "a"), .loop "i" 4 [.assign "s" (.add (.var "s") (.var "i"))]]
  (.var "s")).checked
-- Zero iterations leave the variables as they are.
#guard (Program.mk ["a"] [.decl "s" (.var "a"), .loop "i" 0 [.assign "s" (.lit 0)]] (.var "s")).eval [7] =
  some 7
-- Block scope: `t` is declared in each iteration and is gone after the loop.
#guard (Program.mk ["a"] [.decl "s" (.var "a"),
  .loop "i" 3 [.decl "t" (.mul (.var "s") (.lit 2)), .assign "s" (.add (.var "t") (.var "i"))]]
  (.var "s")).eval [1] = some 12
#guard (Program.mk ["a"] [.loop "i" 3 [.decl "t" (.var "i")]] (.var "t")).eval [1] = none
#guard (Program.mk ["a"] [.loop "i" 3 [.decl "t" (.var "i")]] (.var "i")).eval [1] = none
-- The counter cannot be assigned.
#guard (Program.mk ["a"] [.loop "i" 3 [.assign "i" (.var "a")]] (.var "a")).eval [1] = none
-- Nested loops: `s` counts `2 * 3` iterations.
#guard (Program.mk ["a"] [.decl "s" (.lit 0),
  .loop "i" 2 [.loop "j" 3 [.assign "s" (.add (.var "s") (.lit 1))]]] (.var "s")).eval [0] = some 6
-- The check: a count below `2^32`, no declaration of the counter in the body, a checked body.
#guard (Program.mk ["a"] [.decl "s" (.var "a"), .loop "i" (2 ^ 32) [.assign "s" (.var "i")]]
  (.var "s")).checked = false
#guard (Program.mk ["a"] [.decl "s" (.var "a"), .loop "i" (2 ^ 32 - 1) [.assign "s" (.var "i")]]
  (.var "s")).checked
#guard (Program.mk ["a"] [.decl "s" (.var "a"), .loop "i" 2 [.decl "i" (.var "a"), .assign "s" (.var "i")]]
  (.var "s")).checked = false
#guard (Program.mk ["a"] [.decl "s" (.var "a"),
  .loop "i" 2 [.loop "j" 2 [.decl "i" (.var "a"), .assign "s" (.var "i")]]] (.var "s")).checked = false
#guard (Program.mk ["a"] [.decl "s" (.var "a"), .loop "i" 2 [.assign "s" (.shl (.var "s") 32)]]
  (.var "s")).checked = false
#guard (Program.mk ["a"] [.loop "select" 2 []] (.var "a")).checked = false
-- Which bindings a block assigns: also in a loop body, but not after a declaration of the same
-- name, and not in a body whose counter has that name.
#guard assigned "x" [.loop "i" 2 [.assign "x" (.var "i")]]
#guard !assigned "x" [.loop "i" 2 [.decl "x" (.var "i"), .assign "x" (.var "i")]]
#guard !assigned "x" [.loop "x" 2 [.assign "x" (.lit 0)]]
#guard !assigned "x" [.decl "x" (.lit 0), .assign "x" (.lit 1)]
#guard assigned "x" [.decl "y" (.lit 0), .assign "x" (.var "y")]
-- Every declaration and assignment writes a value that a later statement or the result may
-- read. Rejected: a declaration that nothing reads, an assignment that nothing reads, and an
-- initializer that is overwritten before it is read.
#guard (Program.mk ["a"] [.decl "t" (.var "a")] (.var "a")).checked = false
#guard (Program.mk ["a"] [.decl "t" (.var "a"), .assign "t" (.xor (.var "t") (.lit 1))] (.var "a")).checked
  = false
#guard (Program.mk ["a"] [.decl "t" (.var "a"), .assign "t" (.lit 1)] (.var "t")).checked = false
#guard (Program.mk ["a"] [.decl "t" (.var "a"), .assign "t" (.xor (.var "t") (.lit 1))] (.var "t")).checked
-- A value assigned in a loop body may be read by the next iteration or after the loop; the
-- value before the loop may be read after it, since the loop may run zero times.
#guard (Program.mk ["a"] [.decl "s" (.var "a"), .loop "i" 4 [.assign "s" (.add (.var "i") (.lit 1))]]
  (.var "s")).checked
#guard (Program.mk ["a"] [.decl "s" (.lit 0), .decl "t" (.lit 0),
  .loop "i" 2 [.assign "s" (.var "t"), .assign "t" (.var "i")]] (.var "s")).checked
-- A value assigned to a name that the body declares is dropped with it; a counter of an
-- enclosing loop is not a name of the body.
#guard (Program.mk ["a"] [.loop "i" 2 [.decl "t" (.var "i"), .assign "t" (.xor (.var "t") (.var "a"))]]
  (.var "a")).checked = false
#guard (Program.mk ["a"] [.decl "t" (.var "a"),
  .loop "i" 2 [.decl "t" (.var "i"), .assign "t" (.xor (.var "t") (.lit 1))]] (.var "t")).checked = false
-- A second declaration of a name, or a declaration with the name of a parameter: the IR gives
-- a value and Rust shadows the first binding, but WGSL rejects the printed
-- `let x = a; var x = x ^ 1u;` as a redefinition (naga 30.0.2).
#guard (Program.mk ["a"] [.decl "x" (.var "a"), .decl "x" (.xor (.var "x") (.lit 1)),
  .assign "x" (.xor (.var "x") (.var "a"))] (.var "x")).eval [6] = some 1
#guard (Program.mk ["a"] [.decl "x" (.var "a"), .decl "x" (.xor (.var "x") (.lit 1)),
  .assign "x" (.xor (.var "x") (.var "a"))] (.var "x")).checked = false
#guard (Program.mk ["a"] [.decl "y" (.var "a"), .decl "x" (.xor (.var "y") (.lit 1)),
  .assign "x" (.xor (.var "x") (.var "a"))] (.var "x")).checked
#guard (Program.mk ["a"] [.decl "a" (.xor (.var "a") (.lit 1))] (.var "a")).checked = false
#guard (Program.mk ["a"] [.decl "s" (.var "a"), .loop "a" 2 [.assign "s" (.xor (.var "s") (.lit 1))]]
  (.var "s")).checked = false
#guard (Program.mk ["a"] [.decl "s" (.var "a"), .loop "i" 2 [.assign "s" (.xor (.var "s") (.var "i"))],
  .loop "i" 2 [.assign "s" (.xor (.var "s") (.var "i"))]] (.var "s")).checked = false
-- Scope: in a loop of count 0 the IR never runs the body and gives a value, but the printed
-- code assigns a parameter (rustc E0384), reads an unbound name (E0425) or assigns the counter.
#guard (Program.mk ["a"] [.decl "s" (.var "a"), .loop "_k" 0 [.assign "a" (.xor (.var "a") (.lit 1))]]
  (.xor (.var "s") (.var "a"))).eval [3] = some 0
#guard (Program.mk ["a"] [.decl "s" (.var "a"), .loop "_k" 0 [.assign "a" (.xor (.var "a") (.lit 1))]]
  (.xor (.var "s") (.var "a"))).checked = false
#guard (Program.mk ["a"] [.decl "s" (.var "a"), .loop "_k" 0 [.assign "s" (.var "zz")]] (.var "s")).eval [3]
  = some 3
#guard (Program.mk ["a"] [.decl "s" (.var "a"), .loop "_k" 0 [.assign "s" (.var "zz")]] (.var "s")).checked
  = false
#guard (Program.mk ["a"] [.decl "s" (.var "a"), .loop "i" 0 [.assign "i" (.xor (.var "i") (.var "s"))]]
  (.var "s")).checked = false
#guard (Program.mk ["a"] [] (.xor (.var "a") (.var "zz"))).checked = false
-- A counter or a name declared in a loop body is not in scope after the loop.
#guard (Program.mk ["a"] [.decl "s" (.var "a"), .loop "i" 0 [.assign "s" (.var "i")]]
  (.xor (.var "s") (.var "i"))).checked = false
#guard (Program.mk ["a"] [.decl "s" (.var "a"), .loop "i" 2 [.decl "t" (.var "i"), .assign "s" (.var "t")],
  .assign "s" (.xor (.var "s") (.var "t"))] (.var "s")).checked = false
-- A name is read only after its declaration.
#guard (Program.mk ["a"] [.decl "s" (.var "t"), .decl "t" (.var "a")] (.xor (.var "s") (.var "t"))).checked
  = false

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
        simp only [hf, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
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
      simp only [he, Option.bind_eq_bind, Option.bind_some] at h
      exact length_of_mapM_eq_some _ _ _ h
  · cases h

/-- Every declaration and assignment of the body writes a value that may be read, by a later
statement or by a result (`Ir.valuesRead`). -/
def ArrayProgram.valuesRead (p : ArrayProgram) : Bool :=
  Ir.valuesRead (fun n => p.results.any (·.reads n)) (fun n => p.results.any (·.reads n)) [] p.body

/-- Every statement and every result is checked (`Expr.checked`), there is at least one
result, the names that the body declares are distinct and none is a parameter, and every
parameter and declared name is `Target.validName` (an identifier in Rust and WGSL, see
`Evidentc.Target.Identifier`, and not a predeclared identifier of WGSL, `Wgsl.predeclared`),
every declaration and assignment writes a value that may be read (`valuesRead`), and every
name that is read is in scope and every assignment assigns a mutable variable in scope
(`Ir.inScope`), whether or not the statement runs.

WGSL needs these rules: an array type has at least one element (§ 6.2.9 Array Types of the
WGSL specification); a second declaration of a name in the function's scope, including one
with the name of a parameter, is a shader-creation error; and the printed functions name the
predeclared `array` and `u32` in their bodies, which a parameter or declaration with that
name would shadow (§ 5 Declaration and Scope; see `Evidentc.Target.WgslPredeclared`). The
rule rejects every predeclared name, not only these two (see `Evidentc.Target.WgslPredeclared`
for why). The semantics of the IR and of the
WGSL AST give such a program a value; the rule is about the printed text.

The declared names are compared with each other and with the parameters through their codes
(`Target.nameCode`, `Target.wordIn`), which `decide +kernel` compares more cheaply than
strings; `ArrayProgram.checked_eq` states the check with `String` equality. -/
def ArrayProgram.checked (p : ArrayProgram) : Bool :=
  stmtsChecked p.body && p.results.all (·.checked) && !p.results.isEmpty &&
    decide ((declNames p.body).map Target.nameCode).Nodup &&
    (declNames p.body).all (!Target.wordIn p.params ·) &&
    (p.params ++ declNames p.body).all Target.validName && p.valuesRead &&
    Ir.inScope p.params [] (fun vs => p.results.all (·.within vs)) p.body

theorem ArrayProgram.checked_eq (p : ArrayProgram) :
    p.checked = (stmtsChecked p.body && p.results.all (·.checked) && !p.results.isEmpty &&
      decide (declNames p.body).Nodup && (declNames p.body).all (!p.params.contains ·) &&
      (p.params ++ declNames p.body).all Target.validName && p.valuesRead &&
      Ir.inScope p.params [] (fun vs => p.results.all (·.within vs)) p.body) := by
  simp only [ArrayProgram.checked, Target.nodup_map_nameCode, Target.wordIn,
    Target.codeMem_nameCode]

/-- The parts of `ArrayProgram.checked`, as propositions. -/
theorem ArrayProgram.checked_parts {p : ArrayProgram} (h : p.checked = true) :
    stmtsChecked p.body = true ∧ (∀ e ∈ p.results, e.checked = true) ∧
      p.results ≠ [] ∧ (declNames p.body).Nodup ∧ (∀ n ∈ declNames p.body, n ∉ p.params) := by
  rw [ArrayProgram.checked_eq] at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, fun n hn hp => ?_⟩
  have := h.1.1.1.2 n hn
  simp [hp] at this

/-- The error of the checked lowerings on an `ArrayProgram` that is not checked. -/
def ArrayProgram.uncheckedMessage : String :=
  Program.uncheckedMessage ++ ", or there is no result"

/-- The check before the in-place lowering, where `state` is the name of the state array:
the program is checked, it has as many results as parameters (the words read from the
state and the words stored back), `state` is neither a parameter nor declared by the
body, so that every read and the store of the state reach the array, and `state` is
`Target.validName` (as the names in `ArrayProgram.checked`: it is printed as the name of a
parameter, and the stored value is printed as `array<u32, N>(...)` in its scope). A parameter
that nothing reads is not rejected, as in `ArrayProgram.checked`; the in-place Rust function
binds it with a `let` from the state, which rustc's `unused_variables` lint reports. -/
def ArrayProgram.inPlaceChecked (p : ArrayProgram) (state : String) : Bool :=
  p.checked && p.results.length == p.params.length && !p.params.contains state &&
    !(declNames p.body).contains state && Target.validName state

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
  "parameters, or the state name is a parameter, is declared by the body, is not a lower " ++
  "snake case ASCII identifier, or is a keyword or reserved word of Rust or WGSL or a " ++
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
#guard (ArrayProgram.mk ["fn"] [] [.var "fn"]).checked = false
#guard (ArrayProgram.mk ["a"] [.decl "a b" (.var "a")] [.var "a b"]).checked = false
#guard ["struct", "type", "1a", "", "_", "__x", "S"].all
  fun n => !(ArrayProgram.mk ["a"] [] [.var "a"]).inPlaceChecked n
#guard (ArrayProgram.mk ["a"] [] [.var "a"]).inPlaceChecked "s"
-- Loop counters and the names declared in loop bodies are declared names.
#guard (ArrayProgram.mk ["a"] [.decl "s" (.var "a"), .loop "i" 2 [.assign "s" (.var "i")]]
  [.var "s"]).checked
#guard (ArrayProgram.mk ["a"] [.loop "a" 2 []] [.var "a"]).checked = false
#guard (ArrayProgram.mk ["a"] [.loop "i" 2 [], .loop "i" 2 []] [.var "a"]).checked = false
#guard (ArrayProgram.mk ["a"] [.decl "t" (.var "a"), .loop "i" 2 [.decl "t" (.var "i")]] [.var "a"]).checked
  = false
#guard (ArrayProgram.mk ["a"] [.loop "state" 2 []] [.var "a"]).inPlaceChecked "state" = false
#guard (ArrayProgram.mk ["a"] [.loop "i" 2 [.decl "state" (.var "i")]] [.var "a"]).inPlaceChecked "state"
  = false
-- Scope: a parameter is not assigned, also in a loop that never runs; a result reads names in
-- scope only.
#guard (ArrayProgram.mk ["a"] [.decl "s" (.var "a"), .loop "_k" 0 [.assign "a" (.var "s")]]
  [.var "s", .var "a"]).eval [3] = some [3, 3]
#guard (ArrayProgram.mk ["a"] [.decl "s" (.var "a"), .loop "_k" 0 [.assign "a" (.var "s")]]
  [.var "s", .var "a"]).checked = false
#guard (ArrayProgram.mk ["a"] [] [.var "a", .var "b"]).checked = false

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

/-- A `u32` word computed from an `f32` variable, inside an `f32` expression: the variable
converted to `u32` (`ofF32`, truncated toward zero; `Binary32Ops.toU32`), shifted left by
constants. Its leaves are names, so `FExpr` does not nest in it. -/
inductive FWord where
  /-- The `f32` variable `x` converted to `u32`, truncated toward zero. -/
  | ofF32 (x : String)
  /-- `w << k`. -/
  | shl (w : FWord) (k : Nat)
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
  /-- `-a`, the negation (`Binary32Ops.neg`; in `Binary32.rne`, `Binary32.neg`, the sign bit
  flipped, also of a zero and a NaN, which rounds nothing). It is not `0 - a`, which is `+0` for
  `a = +0`. A negative constant is the negation of a literal, `.neg (.lit m e)`: neither Rust nor
  WGSL has a negative literal token. -/
  | neg (a : FExpr)
  /-- The `u32` value of `a` converted to `f32`. -/
  | ofU32 (a : Expr)
  /-- `x ^ n` for the `f32` variable `x`: the tree of `*` of `powSq`, each product rounded
  once. -/
  | pow (x : String) (n : Nat)
  /-- `√a`, rounded once (intended as IEEE 754 squareRoot, which is tested, not proven; `Binary32.sqrt` in `Binary32.rne`). -/
  | sqrt (a : FExpr)
  /-- The integer part of `a`, truncated toward zero (`Binary32.trunc` in `Binary32.rne`,
  which rounds nothing). -/
  | trunc (a : FExpr)
  /-- The largest integer not above `a`, rounded toward negative infinity (`Binary32.floor` in
  `Binary32.rne`, which rounds nothing). -/
  | floor (a : FExpr)
  /-- The `f32` value whose bit pattern is the word `w` (`Binary32.ofBits` in
  `Binary32.rne`: no value unless the pattern is a normal number). -/
  | ofBits (w : FWord)
  /-- The biased exponent field of the `f32` variable `x` (bits 23 to 30 of its pattern, an
  integer from `0` to `255`), converted to `f32` (`Binary32Ops.exponentField`, then
  `Binary32Ops.ofU32`; in `Binary32.rne`, `Binary32.exponentField`: no value for an infinity or a
  NaN, whose field is `255`, so the field that has a value is from `0` to `254`; `0` for a zero or
  a subnormal; exact). For a positive normal `x` it is `⌊log₂ x⌋ + 127`; that is not proven here,
  only checked on examples by `#guard` below.
  Lowered to `((x.to_bits() >> 23u32) & 255u32) as f32` in Rust and
  `f32((bitcast<u32>(x) >> 23u) & 255u)` in WGSL. -/
  | exponentField (x : String)
  /-- `t` if `a < b`, otherwise `f` (`Binary32Ops.lt`; in `Binary32.rne`, `Binary32.lt`, IEEE 754
  compareQuietLess: false when `a` or `b` is a NaN, and false on two zeros of either sign). All
  four operands are evaluated, and the value is one of `t` and `f`, unchanged: nothing is
  rounded. `min`, `max` and `clamp` are written with it (`FExpr.min`, `FExpr.max`,
  `FExpr.clamp`). -/
  | selectLt (a b t f : FExpr)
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

/-- `min a b`: `b` if `b < a`, otherwise `a`, a `selectLt` (`FExpr.min_evalWith`). It is the
definition of `min(a, b)` in WGSL (W3C Candidate Recommendation Draft, 28 November 2026,
§ 17.5.42) with `<` read as `Binary32Ops.lt`. In `Binary32.rne` it is `a` when either operand is
a NaN (`Binary32.lt_of_isNaN_left`, `Binary32.lt_of_isNaN_right`) and on two zeros, whose signs
it keeps (`Binary32.lt_zero_zero`: `min (-0) (+0)` is `-0`, `min (+0) (-0)` is `+0`). This is
neither IEEE 754 minimum nor minimumNumber, and not Rust's `f32::min`, which returns the operand
that is not a NaN: both lowerings print the comparison and the choice, `if b < a { b } else { a }`
and `select(a, b, b < a)`, never a built-in `min`. `a` and `b` are each printed twice, so an
operand that is not a variable or a literal is better bound by a declaration first. -/
def FExpr.min (a b : FExpr) : FExpr := .selectLt b a b a

/-- `max a b`: `b` if `a < b`, otherwise `a`, a `selectLt` (`FExpr.max_evalWith`); the definition
of `max(a, b)` in WGSL (§ 17.5.41) with `<` read as `Binary32Ops.lt`. As for `FExpr.min`, in
`Binary32.rne` it is `a` when either operand is a NaN and on two zeros, and it is printed as the
comparison and the choice. -/
def FExpr.max (a b : FExpr) : FExpr := .selectLt a b b a

/-- `clamp x lo hi`: `hi` if `hi < x`, otherwise `lo` if `x < lo`, otherwise `x`
(`FExpr.clamp_evalWith`). In `Binary32.rne` this is `min (max x lo) hi` unless `hi < lo`
(`FExpr.clamp_eval_min_max`), which is one of the two values that WGSL allows its `clamp` on
floating-point types (§ 17.5.10: `min(max(e, low), high)` or the median of the three values);
Rust's `f32::clamp` panics when `lo > hi` or when a bound is a NaN, and computes the same value otherwise. A NaN `x` gives
`x`, and a NaN bound is never chosen. `x` is printed three times and `lo` and `hi` twice, so an
operand that is not a variable or a literal is better bound by a declaration first. -/
def FExpr.clamp (x lo hi : FExpr) : FExpr := .selectLt hi x hi (FExpr.max x lo)

/-- `nanOr a b r`: `b` if `a` is a NaN, otherwise `r`. It is `r` if `a < 1.0` or `0.0 < a`, and
`b` if neither: a value that is not a NaN is below `1.0` or above `+0`, and a NaN is neither
(`Binary32.lt_one_or_zero_lt`, `FExpr.nanOr_val`). Unlike `FExpr.selectLeGuard`, a literal `a`
is compared too, so `FExpr.checked` admits it only when `a` reads a variable. `a` and `r` are
each printed twice and `b` once. -/
def FExpr.nanOr (a b r : FExpr) : FExpr := .selectLt a (.lit 1 0) r (.selectLt (.lit 0 0) a r b)

/-- `maxNum a b`: `b` if `a` is a NaN (a NaN if both are), `a` if only `b` is, and otherwise
`FExpr.max a b`, so `a` on two operands that compare equal, two zeros of either sign included
(`FExpr.maxNum_rne`). It is `FExpr.max` inside `FExpr.nanOr`, for ports of Rust code that calls
`f32::max` and wants the operand that is not a NaN; not a fix of `FExpr.max`, which gives `a` on
a NaN. Which zero Rust's `f32::max` returns on two zeros of different signs is not settled here.
Both lowerings print the comparisons and the choices, never a built-in `max`. `a` is printed
six times and `b` five times, so an operand that is not a variable or a literal is better bound
by a declaration first; it is checked when `a` reads a variable (`FExpr.maxNum_checked`).
Incubated in `experiments/f32-maxnum`, archived at 0f2a0b1 (`governance/units/f32-maxnum/`). -/
def FExpr.maxNum (a b : FExpr) : FExpr := FExpr.nanOr a b (FExpr.max a b)

/-- `minNum a b`: `b` if `a` is a NaN (a NaN if both are), `a` if only `b` is, and otherwise
`FExpr.min a b` (`FExpr.minNum_rne`); `FExpr.maxNum` with `FExpr.min` for `FExpr.max`, for ports
of Rust's `f32::min`. Incubated in `experiments/f32-maxnum`, archived at 0f2a0b1. -/
def FExpr.minNum (a b : FExpr) : FExpr := FExpr.nanOr a b (FExpr.min a b)

/-- The NaN guard of `FExpr.selectLe`: for a literal `c`, just `y`, since a literal is never a
NaN (`Binary32.isNaN_ofDecimal`) and comparing two literals would not be checked; otherwise `y`
if `c < 1.0` or `0.0 < c`, and `n` if not. In `Binary32.rne` it is `y` when `c` is not a NaN and
`n` when it is (`FExpr.selectLeGuard_rne`, from `Binary32.lt_one_or_zero_lt`: a value that is
not a NaN is below `1.0` or above `+0`, and a NaN is neither). For a `c` that is not a literal,
`c` and `y` are each printed twice and `n` once. -/
def FExpr.selectLeGuard (c y n : FExpr) : FExpr :=
  match c with
  | .lit _ _ => y
  | _ => .selectLt c (.lit 1 0) y (.selectLt (.lit 0 0) c y n)

/-- `selectLe a b t f`: `t` if `a ≤ b`, otherwise `f`, where `a ≤ b` is IEEE 754
compareQuietLessEqual in `Binary32.rne` (`Binary32.le`, `FExpr.selectLe_rne`): false when either
operand is a NaN, true on two zeros of either sign. It is `f` if `b < a`, otherwise the NaN
guards (`FExpr.selectLeGuard`) of `a` and of `b` choose `t` when neither is a NaN, and `f`
otherwise; a literal operand gets no guard, as it is never a NaN. Exchanging the operands of
`selectLt` alone (`selectLt b a f t`) chooses `t` on a NaN. All four operands are evaluated.
When neither `a` nor `b` is a literal, `a` is printed three times, `b` five times, and `t` and
`f` four times each; when `b` is a literal, `a` three times and `b` once, and `t` and `f` twice
each; when `a` is a literal, `a` once, `b` three times, and `t` and `f` twice each. So an operand
that is not a variable or a literal is better bound by a declaration first. The expression is
checked when one of `a` and `b` reads a variable and each reads a variable or is a literal
(`FExpr.selectLe_checked`). -/
def FExpr.selectLe (a b t f : FExpr) : FExpr :=
  .selectLt b a f (FExpr.selectLeGuard a (FExpr.selectLeGuard b t f) f)

/-- `step edge x`: WGSL's `step(edge, x)`, `1.0` if `edge ≤ x`, otherwise `0.0`, with
`≤` the compareQuietLessEqual of `FExpr.selectLe`, so `0.0` when `edge` or `x` is a NaN
(`FExpr.step_rne`, `FExpr.step_nan`). Both lowerings print the comparisons and choices of
`FExpr.selectLe`, never WGSL's built-in `step`, whose result on a NaN is not stated here. `edge`
is printed three times and `x` five times, or, for a literal `edge`, once and three times. It is
checked when one of `edge` and `x` reads a variable and each reads a variable or is a literal
(`FExpr.step_checked`), as `step 87.0 x` is (`FExpr.step_lit_checked`). -/
def FExpr.step (edge x : FExpr) : FExpr := FExpr.selectLe edge x (.lit 1 0) (.lit 0 0)

/-- `fract a`: the fractional part `a - floor(a)`, a subtraction (`FExpr.fract_evalWith`), not an
operation of its own. In `Binary32.rne` it is `x - floor(x)` rounded once, which is defined on every
bit pattern but not always exact: a negative `x` near zero gives a difference that is not a
binary32 value, and `x` in `[-2^-25, 0)` gives `1.0`. A NaN or an infinite `x` gives a NaN, and a
finite integer `x`, `-0` included, gives `+0`. It is WGSL's definition of `fract(e)`
(`e - floor(e)`), and both lowerings print the subtraction, never WGSL's built-in `fract` or
Rust's `f32::fract`, which is `x - trunc(x)` and has the sign of `x`. `a` is printed twice, so an
operand that is not a variable is better bound by a declaration first. -/
def FExpr.fract (a : FExpr) : FExpr := .sub a (.floor a)

section F32

variable {F : Type} (ops : Binary32Ops F)

/-- The value of a word: `fenv` holds the `f32` variables. A shift by `k` is `<<< k`, which
is `0` from `k = 32` up; `FWord.checked` bounds `k` below `32`. -/
def FWord.evalWith (fenv : List (String × F)) : FWord → Option (BitVec 32)
  | .ofF32 x => do ops.toU32 (← fenv.lookup x)
  | .shl w k => do pure ((← w.evalWith fenv) <<< k)

/-- The value of an `f32` expression: `env` holds the `u32` variables, `fenv` the `f32`
variables, the head innermost. -/
def FExpr.evalWith (env : Env) (fenv : List (String × F)) : FExpr → Option F
  | .var n => fenv.lookup n
  | .lit m e => some (ops.ofDecimal m e)
  | .add a b => do pure (ops.add (← a.evalWith env fenv) (← b.evalWith env fenv))
  | .sub a b => do pure (ops.sub (← a.evalWith env fenv) (← b.evalWith env fenv))
  | .mul a b => do pure (ops.mul (← a.evalWith env fenv) (← b.evalWith env fenv))
  | .div a b => do pure (ops.div (← a.evalWith env fenv) (← b.evalWith env fenv))
  | .neg a => do pure (ops.neg (← a.evalWith env fenv))
  | .ofU32 a => do pure (ops.ofU32 (← a.eval env))
  | .pow x n => do pure (powSq ops.mul (ops.ofDecimal 1 0) (← fenv.lookup x) n)
  | .sqrt a => do pure (ops.sqrt (← a.evalWith env fenv))
  | .trunc a => do pure (ops.trunc (← a.evalWith env fenv))
  | .floor a => do pure (ops.floor (← a.evalWith env fenv))
  | .ofBits w => do ops.ofBits (← w.evalWith ops fenv)
  | .exponentField x => do pure (ops.ofU32 (← ops.exponentField (← fenv.lookup x)))
  | .selectLt a b t f => do
    let x ← a.evalWith env fenv
    let y ← b.evalWith env fenv
    let vt ← t.evalWith env fenv
    let vf ← f.evalWith env fenv
    pure (if ops.lt x y then vt else vf)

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

/-- `min a b` over every binary32 interface: `b` if `b < a`, otherwise `a`. -/
theorem FExpr.min_evalWith (env : Env) (fenv : List (String × F)) (a b : FExpr) :
    (FExpr.min a b).evalWith ops env fenv = (do
      let x ← a.evalWith ops env fenv
      let y ← b.evalWith ops env fenv
      pure (if ops.lt y x then y else x)) := by
  simp only [FExpr.min, FExpr.evalWith]
  cases a.evalWith ops env fenv <;> cases b.evalWith ops env fenv <;> rfl

/-- `fract a` over every binary32 interface: `x - floor(x)` of the value `x` of `a`. -/
theorem FExpr.fract_evalWith (env : Env) (fenv : List (String × F)) (a : FExpr) :
    (FExpr.fract a).evalWith ops env fenv =
      (do let x ← a.evalWith ops env fenv; pure (ops.sub x (ops.floor x))) := by
  simp only [FExpr.fract, FExpr.evalWith]
  cases a.evalWith ops env fenv <;> rfl

/-- `max a b` over every binary32 interface: `b` if `a < b`, otherwise `a`. -/
theorem FExpr.max_evalWith (env : Env) (fenv : List (String × F)) (a b : FExpr) :
    (FExpr.max a b).evalWith ops env fenv = (do
      let x ← a.evalWith ops env fenv
      let y ← b.evalWith ops env fenv
      pure (if ops.lt x y then y else x)) := by
  simp only [FExpr.max, FExpr.evalWith]
  cases a.evalWith ops env fenv <;> cases b.evalWith ops env fenv <;> rfl

/-- `clamp x lo hi` over every binary32 interface: `hi` if `hi < x`, otherwise `lo` if `x < lo`,
otherwise `x`. -/
theorem FExpr.clamp_evalWith (env : Env) (fenv : List (String × F)) (x lo hi : FExpr) :
    (FExpr.clamp x lo hi).evalWith ops env fenv = (do
      let v ← x.evalWith ops env fenv
      let l ← lo.evalWith ops env fenv
      let h ← hi.evalWith ops env fenv
      pure (if ops.lt h v then h else if ops.lt v l then l else v)) := by
  simp only [FExpr.clamp, FExpr.max, FExpr.evalWith]
  cases x.evalWith ops env fenv <;> cases lo.evalWith ops env fenv <;>
    cases hi.evalWith ops env fenv <;> rfl

end F32

/-- The value the program returns on `args` (`u32` arguments and `f32` bit patterns), in
IEEE 754 binary32 with round-to-nearest-even (`Binary32.rne`). -/
def F32Program.eval (p : F32Program) (args : List (BitVec 32 ⊕ BitVec 32)) : Option (BitVec 32) :=
  p.evalWith Binary32.rne args

/-- **The exponent field in `Binary32.rne`**: on every bit pattern `x` of the variable, the
conversion to `f32` of its biased exponent field `E` where `x` is finite, and no value where it is
an infinity or a NaN. Stated for a variable at the head of the `f32` environment
(`(n, x) :: fenv`) only; a variable bound further down, behind other names, is not covered. -/
theorem FExpr.exponentField_evalWith_rne (n : String) (x : BitVec 32) (env : Env)
    (fenv : List (String × BitVec 32)) :
    (FExpr.exponentField n).evalWith Binary32.rne env ((n, x) :: fenv) =
      if Binary32.isFinite x then some (Binary32.ofU32 (BitVec.ofNat 32 (Binary32.expField x)))
      else none := by
  simp only [FExpr.evalWith, List.lookup, beq_self_eq_true, Binary32.rne, Binary32.exponentField,
    Option.bind_eq_bind, Option.bind_some]
  cases Binary32.isFinite x <;> rfl

/-- **The exponent field is an exact integer**: on every finite bit pattern `x` with biased
exponent field `E` (`0 ≤ E ≤ 254`), the value of `exponentField` in `Binary32.rne` is a finite `f32`
whose value is `E` (in units of `2^-149`, `Binary32.signedUnits`); the conversion rounds nothing.
The conversions are decided by the kernel on the 256 values below `256`
(`Binary32.ofU32_exact_of_lt`), which include the 255 values of `E`. Stated, like
`exponentField_evalWith_rne`, for a variable at the head of the `f32` environment only. -/
theorem FExpr.exponentField_evalWith_rne_exact (n : String) (x : BitVec 32) (env : Env)
    (fenv : List (String × BitVec 32)) (h : Binary32.isFinite x = true) :
    ∃ z, (FExpr.exponentField n).evalWith Binary32.rne env ((n, x) :: fenv) = some z ∧
      Binary32.isFinite z = true ∧ Binary32.signedUnits z = (Binary32.expField x : Int) * 2 ^ 149 := by
  have hE : Binary32.expField x < 256 := by
    have := x.isLt; simp only [Binary32.expField]; omega
  rw [FExpr.exponentField_evalWith_rne, if_pos h]
  exact ⟨_, rfl, Binary32.ofU32_exact_of_lt _ hE⟩

/-- In `Binary32.rne`, `clamp x lo hi` is `min (max x lo) hi` whenever `hi < lo` is false (for
`lo ≤ hi`, and when a bound is a NaN), by the transitivity of `<` (`Binary32.lt_trans`). -/
theorem FExpr.clamp_eval_min_max (env : Env) (fenv : List (String × BitVec 32)) (x lo hi : FExpr)
    (h : ∀ l u, lo.evalWith Binary32.rne env fenv = some l → hi.evalWith Binary32.rne env fenv = some u →
      Binary32.lt u l = false) :
    (FExpr.clamp x lo hi).evalWith Binary32.rne env fenv =
      (FExpr.min (FExpr.max x lo) hi).evalWith Binary32.rne env fenv := by
  simp only [FExpr.clamp, FExpr.min, FExpr.max, FExpr.evalWith]
  cases hx : x.evalWith Binary32.rne env fenv <;> cases hl : lo.evalWith Binary32.rne env fenv <;>
    cases hh : hi.evalWith Binary32.rne env fenv <;> try rfl
  next v l u =>
  have hul := h l u hl hh
  show some _ = some _
  congr 1
  show (if Binary32.lt u v then u else if Binary32.lt v l then l else v) =
    (if Binary32.lt u (if Binary32.lt v l then l else v) then u
      else if Binary32.lt v l then l else v)
  by_cases hvl : Binary32.lt v l = true
  · by_cases huv : Binary32.lt u v = true
    · simp [hvl, huv, Binary32.lt_trans huv hvl] at hul ⊢
    · simp [hvl, huv, hul]
  · simp [hvl]

/-- The value of `FExpr.nanOr` on bits: `y` if `x` is a NaN, otherwise `r`. -/
theorem FExpr.nanOr_val (x y r : BitVec 32) :
    (if Binary32.lt x (Binary32.ofDecimal 1 0) then r
      else if Binary32.lt (Binary32.ofDecimal 0 0) x then r else y) =
      if Binary32.isNaN x then y else r := by
  have h1 : Binary32.ofDecimal 1 0 = 0x3F800000 := by decide +kernel
  have h0 : Binary32.ofDecimal 0 0 = 0x00000000 := by decide +kernel
  have g := Binary32.lt_one_or_zero_lt x
  rw [h1, h0]
  cases hx : Binary32.isNaN x
  · cases h₁ : Binary32.lt x 0x3F800000 <;> cases h₂ : Binary32.lt 0x00000000 x <;> simp_all
  · simp [Binary32.lt_of_isNaN_left hx, Binary32.lt_of_isNaN_right _ hx]

/-- **`maxNum a b` in `Binary32.rne`**, on every pair of bit patterns: `y` if `x` is a NaN, else
`x` if `y` is a NaN, else `y` if `x < y` and `x` if not; none when either operand has none. -/
theorem FExpr.maxNum_rne (env : Env) (fenv : List (String × BitVec 32)) (a b : FExpr) :
    (FExpr.maxNum a b).evalWith Binary32.rne env fenv = (do
      let x ← a.evalWith Binary32.rne env fenv
      let y ← b.evalWith Binary32.rne env fenv
      pure (if Binary32.isNaN x then y else if Binary32.isNaN y then x
        else if Binary32.lt x y then y else x)) := by
  simp only [FExpr.maxNum, FExpr.nanOr, FExpr.max, FExpr.evalWith]
  cases a.evalWith Binary32.rne env fenv with
  | none => rfl
  | some x =>
    cases b.evalWith Binary32.rne env fenv with
    | none => rfl
    | some y =>
      refine congrArg some ((FExpr.nanOr_val x y _).trans ?_)
      cases hx : Binary32.isNaN x <;> cases hy : Binary32.isNaN y <;>
        simp [Binary32.rne, hx, hy, Binary32.lt_of_isNaN_right]
      all_goals rfl

/-- **`minNum a b` in `Binary32.rne`**, on every pair of bit patterns: `y` if `x` is a NaN, else
`x` if `y` is a NaN, else `y` if `y < x` and `x` if not; none when either operand has none. -/
theorem FExpr.minNum_rne (env : Env) (fenv : List (String × BitVec 32)) (a b : FExpr) :
    (FExpr.minNum a b).evalWith Binary32.rne env fenv = (do
      let x ← a.evalWith Binary32.rne env fenv
      let y ← b.evalWith Binary32.rne env fenv
      pure (if Binary32.isNaN x then y else if Binary32.isNaN y then x
        else if Binary32.lt y x then y else x)) := by
  simp only [FExpr.minNum, FExpr.nanOr, FExpr.min, FExpr.evalWith]
  cases a.evalWith Binary32.rne env fenv with
  | none => rfl
  | some x =>
    cases b.evalWith Binary32.rne env fenv with
    | none => rfl
    | some y =>
      refine congrArg some ((FExpr.nanOr_val x y _).trans ?_)
      cases hx : Binary32.isNaN x <;> cases hy : Binary32.isNaN y <;>
        simp [Binary32.rne, hx, hy, Binary32.lt_of_isNaN_left]
      all_goals rfl

/-- The guard of a `c` that is not a literal is the comparison with `1.0` and `+0`. -/
theorem FExpr.selectLeGuard_of_not_lit {c : FExpr} (h : ∀ m e, c ≠ .lit m e) (y n : FExpr) :
    FExpr.selectLeGuard c y n = .selectLt c (.lit 1 0) y (.selectLt (.lit 0 0) c y n) := by
  cases c <;> first | rfl | exact absurd rfl (h _ _)

/-- The NaN guard in `Binary32.rne`: `n` if the value of `c` is a NaN, otherwise `y`, for every
`c`, a literal included. -/
theorem FExpr.selectLeGuard_rne (env : Env) (fenv : List (String × BitVec 32)) {c y n : FExpr}
    {x u v : BitVec 32} (hc : c.evalWith Binary32.rne env fenv = some x)
    (hy : y.evalWith Binary32.rne env fenv = some u)
    (hn : n.evalWith Binary32.rne env fenv = some v) :
    (FExpr.selectLeGuard c y n).evalWith Binary32.rne env fenv =
      some (if Binary32.isNaN x then v else u) := by
  by_cases hl : ∃ m e, c = .lit m e
  · obtain ⟨m, e, rfl⟩ := hl
    have hx : Binary32.ofDecimal m e = x := Option.some.inj hc
    subst hx
    simp only [Binary32.isNaN_ofDecimal, Bool.false_eq_true, if_false]
    exact hy
  · rw [FExpr.selectLeGuard_of_not_lit (fun m e h => hl ⟨m, e, h⟩)]
    have h1 : Binary32.rne.ofDecimal 1 0 = 0x3F800000 := by decide +kernel
    have h0 : Binary32.rne.ofDecimal 0 0 = 0x00000000 := by decide +kernel
    have hlt : Binary32.rne.lt = Binary32.lt := rfl
    have gx := Binary32.lt_one_or_zero_lt x
    simp only [FExpr.evalWith, hc, hy, hn, h1, h0, hlt, Option.bind_some, Option.bind_some,
      Option.pure_def, Option.some.injEq]
    cases h₂ : Binary32.lt x 0x3F800000 <;> cases h₃ : Binary32.lt 0x00000000 x <;> simp_all

/-- The NaN guard has no value when `y` has none. -/
theorem FExpr.selectLeGuard_none (env : Env) (fenv : List (String × BitVec 32)) {c y : FExpr}
    (n : FExpr) (hy : y.evalWith Binary32.rne env fenv = none) :
    (FExpr.selectLeGuard c y n).evalWith Binary32.rne env fenv = none := by
  by_cases hl : ∃ m e, c = .lit m e
  · obtain ⟨m, e, rfl⟩ := hl
    exact hy
  · rw [FExpr.selectLeGuard_of_not_lit (fun m e h => hl ⟨m, e, h⟩)]
    simp only [FExpr.evalWith, hy]
    cases c.evalWith Binary32.rne env fenv <;> rfl

/-- `selectLe a b t f` in `Binary32.rne`: `t` if `Binary32.le x y` (IEEE 754
compareQuietLessEqual) of the values `x` of `a` and `y` of `b`, otherwise `f`, on every pair of
bit patterns, NaNs and zeros included. -/
theorem FExpr.selectLe_rne (env : Env) (fenv : List (String × BitVec 32)) (a b t f : FExpr) :
    (FExpr.selectLe a b t f).evalWith Binary32.rne env fenv = (do
      let x ← a.evalWith Binary32.rne env fenv
      let y ← b.evalWith Binary32.rne env fenv
      let u ← t.evalWith Binary32.rne env fenv
      let v ← f.evalWith Binary32.rne env fenv
      pure (if Binary32.le x y then u else v)) := by
  have key : ∀ x y u v : BitVec 32,
      (if Binary32.lt y x = true then v
        else if Binary32.isNaN x = true then v else if Binary32.isNaN y = true then v else u) =
      (if Binary32.le x y = true then u else v) := by
    intro x y u v
    rw [Binary32.le_eq_not_lt]
    cases Binary32.lt y x <;> cases Binary32.isNaN x <;> cases Binary32.isNaN y <;> rfl
  simp only [FExpr.selectLe, FExpr.evalWith]
  cases ha : a.evalWith Binary32.rne env fenv <;> cases hb : b.evalWith Binary32.rne env fenv <;>
    cases ht : t.evalWith Binary32.rne env fenv <;> cases hf : f.evalWith Binary32.rne env fenv <;>
    try rfl
  all_goals first
    | (rw [FExpr.selectLeGuard_none env fenv f (FExpr.selectLeGuard_none env fenv f ht)]; rfl)
    | (rw [FExpr.selectLeGuard_rne env fenv ha (FExpr.selectLeGuard_rne env fenv hb ht hf) hf]
       exact congrArg some (key _ _ _ _))

/-- `step edge x` in `Binary32.rne`: `1.0` (`0x3F800000`) if `Binary32.le e y` of the values `e`
of `edge` and `y` of `x`, otherwise `+0` (`0x00000000`). -/
theorem FExpr.step_rne (env : Env) (fenv : List (String × BitVec 32)) (edge x : FExpr) :
    (FExpr.step edge x).evalWith Binary32.rne env fenv = (do
      let e ← edge.evalWith Binary32.rne env fenv
      let y ← x.evalWith Binary32.rne env fenv
      pure (if Binary32.le e y then 0x3F800000 else 0x00000000)) := by
  have h1 : (FExpr.lit 1 0).evalWith Binary32.rne env fenv = some 0x3F800000 := by
    show some (Binary32.rne.ofDecimal 1 0) = _
    decide +kernel
  have h0 : (FExpr.lit 0 0).evalWith Binary32.rne env fenv = some 0x00000000 := by
    show some (Binary32.rne.ofDecimal 0 0) = _
    decide +kernel
  rw [FExpr.step, FExpr.selectLe_rne, h1, h0]
  cases edge.evalWith Binary32.rne env fenv <;> cases x.evalWith Binary32.rne env fenv <;> rfl

/-- `step edge x` in `Binary32.rne` is `+0` when the value of `edge` or of `x` is a NaN. -/
theorem FExpr.step_nan (env : Env) (fenv : List (String × BitVec 32)) (edge x : FExpr)
    {e y : BitVec 32} (he : edge.evalWith Binary32.rne env fenv = some e)
    (hx : x.evalWith Binary32.rne env fenv = some y)
    (h : (Binary32.isNaN e || Binary32.isNaN y) = true) :
    (FExpr.step edge x).evalWith Binary32.rne env fenv = some 0x00000000 := by
  have hle : Binary32.le e y = false := by
    cases hn : Binary32.isNaN e
    · simp only [hn, Bool.false_or] at h
      exact Binary32.le_of_isNaN_right e h
    · exact Binary32.le_of_isNaN_left hn y
  rw [FExpr.step_rne, he, hx]
  simp [hle]

/-- **`a + -(x * k)` is `a - x * k`** in `Binary32.rne`, in every environment: the same bits on
every input, NaNs and zeros of either sign included (`Binary32.rne_add_neg_mul`; subtraction is
defined as the addition of the negation, `Binary32.subWith`). This is about round-to-nearest-even
only. It is not the rewrite of a negative coefficient `a + x * (-k)` into `a - x * k`, which keeps
the value in `Binary32.rne` except perhaps the sign of a zero, and which a directed rounding of
the product can break (rounding `x * (-k)` down is rounding `x * k` up, negated). -/
theorem FExpr.add_neg_mul_eval (env : Env) (fenv : List (String × BitVec 32)) (a x k : FExpr) :
    (FExpr.add a (.neg (.mul x k))).evalWith Binary32.rne env fenv =
      (FExpr.sub a (.mul x k)).evalWith Binary32.rne env fenv := by
  -- Not `rfl`: the kernel would compare the two sides by unfolding the arithmetic.
  simp only [FExpr.evalWith]
  cases a.evalWith Binary32.rne env fenv <;> cases x.evalWith Binary32.rne env fenv <;>
    cases k.evalWith Binary32.rne env fenv <;>
    simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def,
      Binary32.rne_add_neg_mul]

/-- The expression reads a variable: an `f32` parameter or declaration, or a `u32` variable in
a conversion. -/
def FExpr.hasVar : FExpr → Bool
  | .var _ => true
  | .lit _ _ => false
  | .add a b | .sub a b | .mul a b | .div a b => a.hasVar || b.hasVar
  | .neg a => a.hasVar
  | .ofU32 a => a.hasVar
  | .pow _ n => n != 0
  | .sqrt a | .trunc a | .floor a => a.hasVar
  | .ofBits _ | .exponentField _ => true
  | .selectLt _ _ t f => t.hasVar || f.hasVar

/-- Every shift amount is below `32`: Rust rejects a constant shift of a `u32` by `32` or
more (the deny-by-default lint `arithmetic_overflow`), and WGSL a const-expression shift
amount that is not below the bit width (§ 8.10 Bit Expressions). The left operand of the
shift is a conversion, which reads a variable, so the shift is never a const-expression. -/
def FWord.checked : FWord → Bool
  | .ofF32 _ => true
  | .shl w k => decide (k < 32) && w.checked

/-- Every literal is `Binary32.literalOk`; every `+`, `-`, `*` and `/` has an operand that
reads a variable (a negation `-a` need not: `a` is checked); the operand of every conversion reads a variable and is
`Expr.checked`; the operand of every square root, truncation and floor reads a variable; every word
is `FWord.checked` (an exponent field reads its variable, so it needs no rule); the exponent of
every power is between 2 and 16; an operand of the
comparison of every `selectLt` reads a variable.

The literal bound keeps every literal finite in every rounding direction and within the
20 significant digits that WGSL keeps. The rule on operands keeps every `f32` operation and
conversion out of WGSL's const-expressions, which WGSL evaluates before the shader runs,
in `AbstractFloat` (binary64) when every operand is a literal, and where an overflow is a
shader-creation error (`sqrt` of a literal would be one too, and Rust rejects a method call on
a literal of ambiguous float type); it also keeps the operand of a conversion from being an integer
literal, whose type Rust infers as `i32`. A negation is exempt, so that a negative constant can be
written as `-(1.5)`: it is a const-expression in WGSL when its operand is, but negation rounds
nothing and cannot overflow, in `AbstractFloat` as in `f32`, and `Binary32.literalOk` bounds the
magnitude of a literal only, so it holds for the negated value too; the conversion of the negated
`AbstractFloat` value to `f32` rounds up or down as that of the literal does, mirrored, so
`Binary32.rne` gives one of the values WGSL allows for both. A negation reads a variable exactly
when its operand does, so `sqrt(-1.5)`, a comparison of `-1.5` with a literal and a sum of two
negated literals are still rejected. The tree of a power with `n ≥ 1` reads `x` at each
leaf, so each of its products reads a variable too; `x ^ 0` and `x ^ 1` are written `1.0`
and `x` instead, and the bound 16 bounds the printed tree, which has `n` leaves. The rule on
comparisons keeps every comparison out of WGSL's const-expressions too, where it would compare
`AbstractFloat` values, and gives the literal it compares the type `f32` in Rust, where a
comparison of two literals would default to `f64`. A `selectLt` reads a variable (`hasVar`)
when one of its two values does, which in Rust is what gives it the type `f32` by itself.

An operation whose operands are all literals is therefore rejected, even where the source
it is written from has one, such as `(-0.6) - (-1.0)` in `smoothstep(-1.0, -0.6, t)` or a product
of two constant matrices. The intended way to write it is to bind one literal operand to an
`f32` declaration of the program (`F32Program.decls`) and read the declaration as a variable:
`.var` of a declaration reads a variable (`hasVar`), and both lowerings print the declaration
as a `let`, which is not a const-expression in WGSL, so the operation runs in `f32` with one
rounding, and the existing lowering theorems cover it. For example, with `t` an `f32` parameter,
the result `((-0.6) - (-1.0)) * t`, written
`.mul (.sub (.neg (.lit 6 1)) (.neg (.lit 10 1))) (.var "t")`, is rejected; with the
declaration `("lo", .neg (.lit 10 1))` and the result
`.mul (.sub (.neg (.lit 6 1)) (.var "lo")) (.var "t")` the program is checked, and the WGSL
lowering prints

```wgsl
let lo: f32 = -1.0;
return ((-0.6) - (lo)) * (t);
```

The declaration must be used (`F32Program.declsUsed`), and its name must be fresh
(`F32Program.declNamesFresh`). -/
def FExpr.checked : FExpr → Bool
  | .var _ => true
  | .lit m e => Binary32.literalOk m e
  | .add a b | .sub a b | .mul a b | .div a b => (a.hasVar || b.hasVar) && a.checked && b.checked
  | .neg a => a.checked
  | .ofU32 a => a.hasVar && a.checked
  | .pow _ n => decide (2 ≤ n) && decide (n ≤ 16)
  | .sqrt a | .trunc a | .floor a => a.hasVar && a.checked
  | .ofBits w => w.checked
  | .exponentField _ => true
  | .selectLt a b t f => (a.hasVar || b.hasVar) && a.checked && b.checked && t.checked && f.checked

/-- `maxNum a b` is checked when `a` reads a variable and `a` and `b` are checked. -/
theorem FExpr.maxNum_checked {a b : FExpr} (ha : a.hasVar = true) (hca : a.checked = true)
    (hcb : b.checked = true) : (FExpr.maxNum a b).checked = true := by
  simp [FExpr.maxNum, FExpr.nanOr, FExpr.max, FExpr.checked, FExpr.hasVar, ha, hca, hcb,
    show Binary32.literalOk 1 0 = true by decide, show Binary32.literalOk 0 0 = true by decide]

/-- `minNum a b` is checked when `a` reads a variable and `a` and `b` are checked. -/
theorem FExpr.minNum_checked {a b : FExpr} (ha : a.hasVar = true) (hca : a.checked = true)
    (hcb : b.checked = true) : (FExpr.minNum a b).checked = true := by
  simp [FExpr.minNum, FExpr.nanOr, FExpr.min, FExpr.checked, FExpr.hasVar, ha, hca, hcb,
    show Binary32.literalOk 1 0 = true by decide, show Binary32.literalOk 0 0 = true by decide]

/-- The names of the `f32` parameters. -/
def F32Program.f32Params (p : F32Program) : List String :=
  (p.params.filter (·.2 == .f32)).map (·.1)

mutual
/-- The names that the statement declares or assigns, including the counter of a loop and
the names in its body. -/
def Stmt.names : Stmt → List String
  | .decl n _ | .assign n _ => [n]
  | .loop i _ body => i :: stmtNames body

/-- The names that the statements declare or assign. -/
def stmtNames : List Stmt → List String
  | [] => []
  | .decl n _ :: ss | .assign n _ :: ss => n :: stmtNames ss
  | .loop i c body :: ss => (Stmt.loop i c body).names ++ stmtNames ss
end

/-- The names of the `f32` declarations. -/
def F32Program.declNames (p : F32Program) : List String :=
  p.decls.map (·.1)

/-- The names of the `f32` declarations are distinct, and none is the name of a parameter or
of a `u32` statement. The names are compared for distinctness through their codes
(`Target.nameCode`, `F32Program.declNamesFresh_eq`), which `decide +kernel` compares more
cheaply than strings. -/
def F32Program.declNamesFresh (p : F32Program) : Bool :=
  decide (p.declNames.map Target.nameCode).Nodup &&
    p.declNames.all fun n => !(p.params.map (·.1)).contains n && !(stmtNames p.body).contains n

theorem F32Program.declNamesFresh_eq (p : F32Program) :
    p.declNamesFresh = (decide p.declNames.Nodup && p.declNames.all fun n =>
      !(p.params.map (·.1)).contains n && !(stmtNames p.body).contains n) := by
  simp only [F32Program.declNamesFresh, Target.nodup_map_nameCode]

/-- The `f32` variable of the word is in `fs`. -/
def FWord.within (fs : List String) : FWord → Bool
  | .ofF32 x => fs.contains x
  | .shl w _ => w.within fs

/-- Every name that the expression reads is in scope: every `f32` variable (and the base of
every power, and the variable of every word) is in `fs`, and every `u32` variable that a
conversion reads is in `us` (see `Expr.within`). -/
def FExpr.within (us fs : List String) : FExpr → Bool
  | .var n | .pow n _ | .exponentField n => fs.contains n
  | .lit _ _ => true
  | .add a b | .sub a b | .mul a b | .div a b => a.within us fs && b.within us fs
  | .neg a => a.within us fs
  | .ofU32 a => a.within us
  | .sqrt a | .trunc a | .floor a => a.within us fs
  | .ofBits w => w.within fs
  | .selectLt a b t f => a.within us fs && b.within us fs && t.within us fs && f.within us fs

/-- Every `f32` declaration reads only names in scope, the `u32` variables `us`, the `f32`
variables `fs` and the earlier declarations, and so does the result `r`. -/
def fDeclsInScope (us fs : List String) (r : FExpr) : List (String × FExpr) → Bool
  | [] => r.within us fs
  | (n, e) :: ds => e.within us fs && fDeclsInScope us (n :: fs) r ds

/-- The word reads the `f32` variable `n`. -/
def FWord.reads (n : String) : FWord → Bool
  | .ofF32 x => x == n
  | .shl w _ => w.reads n

/-- The expression reads the `f32` variable `n`. -/
def FExpr.reads (n : String) : FExpr → Bool
  | .var m | .exponentField m => m == n
  | .lit _ _ | .ofU32 _ => false
  | .add a b | .sub a b | .mul a b | .div a b => a.reads n || b.reads n
  | .neg a => a.reads n
  | .pow m k => m == n && k != 0
  | .sqrt a | .trunc a | .floor a => a.reads n
  | .ofBits w => w.reads n
  | .selectLt a b t f => a.reads n || b.reads n || t.reads n || f.reads n

/-- Every declaration of `ds` is read by a later declaration or by the result `r`. -/
def declsRead (r : FExpr) : List (String × FExpr) → Bool
  | [] => true
  | (n, _) :: ds => (ds.any (·.2.reads n) || r.reads n) && declsRead r ds

/-- Every `f32` declaration is read by a later declaration or by the result. -/
def F32Program.declsUsed (p : F32Program) : Bool :=
  declsRead p.result p.decls

/-- The expression reads the `u32` variable `n`, in a conversion to `f32`. -/
def FExpr.readsU32 (n : String) : FExpr → Bool
  | .var _ | .lit _ _ | .pow _ _ | .ofBits _ | .exponentField _ => false
  | .ofU32 a => a.reads n
  | .add a b | .sub a b | .mul a b | .div a b => a.readsU32 n || b.readsU32 n
  | .neg a => a.readsU32 n
  | .sqrt a | .trunc a | .floor a => a.readsU32 n
  | .selectLt a b t f => a.readsU32 n || b.readsU32 n || t.readsU32 n || f.readsU32 n

/-- Every declaration and assignment of the `u32` statements writes a value that may be read,
by a later statement, an `f32` declaration or the result (`Ir.valuesRead`). -/
def F32Program.valuesRead (p : F32Program) : Bool :=
  let after (n : String) := p.decls.any (·.2.readsU32 n) || p.result.readsU32 n
  Ir.valuesRead after after [] p.body

/-- Every name that the program reads is in scope and every assignment assigns a mutable
variable in scope (`Ir.inScope`, `fDeclsInScope`): the `u32` statements read the `u32`
parameters and the `u32` names in scope, the `f32` declarations and the result read the `u32`
variables in scope after the statements (in conversions), the `f32` parameters and the earlier
`f32` declarations. -/
def F32Program.inScope (p : F32Program) : Bool :=
  Ir.inScope ((p.params.filter (·.2 == .u32)).map (·.1)) []
    (fun us => fDeclsInScope us p.f32Params p.result p.decls) p.body

/-- Every statement is checked (`Stmt.checked`), no statement names an `f32` parameter,
every declaration and the result are `FExpr.checked`, the declaration names are fresh
(`declNamesFresh`), every declaration is read by a later declaration or by the result
(`declsUsed`), every `u32` declaration and assignment writes a value that may be read
(`valuesRead`), the names that the `u32` statements declare (loop counters included) are
distinct and none is a parameter, and every parameter and declared name (of either type,
loop counters included) is `Target.validName` (an identifier in Rust and WGSL, see
`Evidentc.Target.Identifier`, and not a predeclared identifier of WGSL): a printed conversion
`f32(...)` names the predeclared `f32`, and the rule rejects the whole predeclared list (see
`Evidentc.Target.WgslPredeclared`). Every name that is read is in scope, and of the right type,
and every assignment assigns a mutable `u32` variable in scope (`F32Program.inScope`), whether
or not the statement runs.

The rules on names are for Rust and WGSL, where names of both types share one scope, unlike
the IR, where the environments are separate: a `u32` declaration with the name of an `f32`
parameter, or an `f32` declaration with the name of a `u32` variable, would shadow it there.
WGSL also rejects a second declaration of a name in the function's scope, which a
declaration with the name of a parameter or of another declaration would be (naga 30.0.2
reports a redefinition for both).

The rules on reads are for Rust: a `let` that nothing reads draws rustc's `unused_variables`
lint, and an assignment whose value nothing reads its `unused_assignments` lint, which
`-D warnings` makes errors. Parameters and loop counters that nothing reads draw the first
lint and are not rejected here. -/
def F32Program.checked (p : F32Program) : Bool :=
  ((stmtsChecked p.body && (stmtNames p.body).all (!p.f32Params.contains ·)) &&
    p.decls.all (·.2.checked) && p.declNamesFresh && p.declsUsed && p.result.checked) &&
    (p.params.map (·.1) ++ Ir.declNames p.body ++ p.declNames).all Target.validName &&
    p.valuesRead && decide (Ir.declNames p.body).Nodup &&
    (Ir.declNames p.body).all (!(p.params.map (·.1)).contains ·) && p.inScope

theorem F32Program.checked_body {p : F32Program} (h : p.checked = true) :
    stmtsChecked p.body = true := by
  simp only [F32Program.checked, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.1.1.1

theorem F32Program.checked_decls {p : F32Program} (h : p.checked = true) :
    ∀ d ∈ p.decls, d.2.checked = true := by
  simp only [F32Program.checked, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.1.1.1.1.1.1.1.2

theorem F32Program.checked_result {p : F32Program} (h : p.checked = true) :
    p.result.checked = true := by
  simp only [F32Program.checked, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.2

/-- The error of the checked lowerings on an `F32Program` that is not checked. -/
def F32Program.uncheckedMessage : String :=
  Program.uncheckedMessage ++ ", or an f32 literal has more than 20 digits or exceeds the " ++
  "largest finite f32, or an f32 +, -, *, / has no variable in either operand, or a " ++
  "conversion to f32, a square root, a truncation or a floor has no variable, or an f32 comparison has " ++
  "no variable in either operand, or a word shifts by 32 or " ++
  "more, or the exponent of a power is not between 2 and 16, " ++
  "or a statement names an f32 parameter, or an f32 " ++
  "declaration names a parameter, a u32 statement or another f32 declaration, or an f32 " ++
  "declaration is read by neither a later declaration nor the result, or a u32 statement " ++
  "reads an f32 name, or an f32 declaration or the result reads a name that is not in scope"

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
-- A `u32` declaration with the name of a `u32` parameter or of another declaration (a
-- redefinition in WGSL).
#guard (F32Program.mk [("a", .u32)] [.decl "x" (.xor (.var "a") (.lit 1))] [] (.ofU32 (.var "x"))).checked
#guard (F32Program.mk [("a", .u32)] [.decl "a" (.xor (.var "a") (.lit 1))] [] (.ofU32 (.var "a"))).checked =
  false
#guard (F32Program.mk [("a", .u32)] [.decl "x" (.var "a"), .decl "x" (.xor (.var "x") (.lit 1))] []
  (.ofU32 (.var "x"))).checked = false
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
#guard (F32Program.mk [("x", .u32)] [.decl "f32" (.var "x")] [] (.ofU32 (.var "f32"))).checked = false
-- Names that are not identifiers, or are keywords or reserved words of Rust or WGSL.
#guard (F32Program.mk [("let", .f32)] [] [] (.var "let")).checked = false
#guard (F32Program.mk [("x", .u32)] [.decl "a b" (.var "x")] [] (.ofU32 (.var "a b"))).checked = false
#guard (F32Program.mk [("w", .f32)] [] [("type", .var "w")] (.var "type")).checked = false
#guard (F32Program.mk [("w", .f32)] [] [("v", .var "w")] (.var "v")).checked
-- A loop counter or a name in a loop body is a `u32` name like the others.
#guard (F32Program.mk [("w", .f32)] [.loop "w" 2 []] [] (.var "w")).checked = false
#guard (F32Program.mk [("w", .f32), ("a", .u32)] [.loop "i" 2 [.decl "w" (.var "a")]] [] (.var "w")).checked
  = false
#guard (F32Program.mk [("w", .f32)] [.loop "i" 2 []] [("i", .var "w")] (.var "i")).checked = false
#guard (F32Program.mk [("w", .f32)] [] [("select", .var "w")] (.var "select")).checked = false
-- Truncation, conversion to `u32` and bit cast: `trunc(2.5) = 2`; the bits of `u32(t) << 23`
-- for `t = 128.5` are those of `2^1`; a word that is not a normal number has no value.
#guard (F32Program.mk [("w", .f32)] [] [] (.trunc (.var "w"))).eval [.inr 0x40200000] =
  some 0x40000000
#guard (F32Program.mk [("w", .f32)] [] [] (.ofBits (.shl (.ofF32 "w") 23))).eval [.inr 0x43008000] =
  some 0x40000000
#guard (F32Program.mk [("w", .f32)] [] [] (.ofBits (.shl (.ofF32 "w") 23))).eval [.inr 0x3F000000] =
  none
#guard (F32Program.mk [("w", .f32)] [] [] (.ofBits (.ofF32 "w"))).eval [.inr 0x4F800000] = none
#guard (F32Program.mk [("w", .f32)] [] [] (.ofBits (.shl (.ofF32 "w") 23))).checked
#guard (F32Program.mk [("w", .f32)] [] [] (.ofBits (.shl (.ofF32 "w") 32))).checked = false
#guard (F32Program.mk [("w", .f32)] [] [] (.ofBits (.shl (.ofF32 "v") 23))).checked = false
#guard (F32Program.mk [("w", .f32)] [] [] (.trunc (.lit 25 1))).checked = false
-- The biased exponent field (`exponentField`) as an `f32` integer: `127` for `1.0` and `-1.0`,
-- `128` for `3.0`, `1` for the smallest normal, `254` for the largest finite value, `0` for `+0`,
-- `-0` and the smallest and largest subnormals, no value for `+∞`, `-∞` and NaNs of either sign;
-- the program `E - 127` gives `-1` for `0.75` (`⌊log₂ x⌋` on this example, not proven here); the
-- variable must be in scope.
#guard (F32Program.mk [("w", .f32)] [] [] (.exponentField "w")).eval [.inr 0x3F800000] = some 0x42FE0000
#guard (F32Program.mk [("w", .f32)] [] [] (.exponentField "w")).eval [.inr 0xBF800000] = some 0x42FE0000
#guard (F32Program.mk [("w", .f32)] [] [] (.exponentField "w")).eval [.inr 0x40400000] = some 0x43000000
#guard (F32Program.mk [("w", .f32)] [] [] (.exponentField "w")).eval [.inr 0x00800000] = some 0x3F800000
#guard (F32Program.mk [("w", .f32)] [] [] (.exponentField "w")).eval [.inr 0x7F7FFFFF] = some 0x437E0000
#guard (F32Program.mk [("w", .f32)] [] [] (.exponentField "w")).eval [.inr 0x00000000] = some 0x00000000
#guard (F32Program.mk [("w", .f32)] [] [] (.exponentField "w")).eval [.inr 0x80000000] = some 0x00000000
#guard (F32Program.mk [("w", .f32)] [] [] (.exponentField "w")).eval [.inr 0x00000001] = some 0x00000000
#guard (F32Program.mk [("w", .f32)] [] [] (.exponentField "w")).eval [.inr 0x807FFFFF] = some 0x00000000
#guard (F32Program.mk [("w", .f32)] [] [] (.exponentField "w")).eval [.inr 0x7F800000] = none
#guard (F32Program.mk [("w", .f32)] [] [] (.exponentField "w")).eval [.inr 0xFF800000] = none
#guard (F32Program.mk [("w", .f32)] [] [] (.exponentField "w")).eval [.inr 0x7FC00000] = none
#guard (F32Program.mk [("w", .f32)] [] [] (.exponentField "w")).eval [.inr 0xFFC00001] = none
#guard (F32Program.mk [("w", .f32)] [] [] (.sub (.exponentField "w") (.lit 127 0))).eval
  [.inr 0x3F400000] = some 0xBF800000
#guard (F32Program.mk [("w", .f32)] [] [] (.sub (.exponentField "w") (.lit 127 0))).checked
#guard (F32Program.mk [("w", .f32)] [] [] (.exponentField "v")).checked = false
-- Floor and fract: `floor(-2.5) = -3`, `floor(-0) = -0`, `floor(2^23 + 2) = 2^23 + 2`;
-- `fract(-2.5) = 0.5`, `fract(-0) = +0`, `fract(-2^-25) = 1`, `fract(-∞)` is a NaN.
#guard (F32Program.mk [("w", .f32)] [] [] (.floor (.var "w"))).eval [.inr 0xC0200000] =
  some 0xC0400000
#guard (F32Program.mk [("w", .f32)] [] [] (.floor (.var "w"))).eval [.inr 0x80000000] =
  some 0x80000000
#guard (F32Program.mk [("w", .f32)] [] [] (.floor (.var "w"))).eval [.inr 0x4B000001] =
  some 0x4B000001
#guard (F32Program.mk [("w", .f32)] [] [] (FExpr.fract (.var "w"))).eval [.inr 0xC0200000] =
  some 0x3F000000
#guard (F32Program.mk [("w", .f32)] [] [] (FExpr.fract (.var "w"))).eval [.inr 0x80000000] =
  some 0x00000000
#guard (F32Program.mk [("w", .f32)] [] [] (FExpr.fract (.var "w"))).eval [.inr 0xB3000000] =
  some 0x3F800000
#guard (F32Program.mk [("w", .f32)] [] [] (FExpr.fract (.var "w"))).eval [.inr 0xFF800000] =
  some Binary32.nan
#guard (F32Program.mk [("w", .f32)] [] [] (FExpr.fract (.var "w"))).checked
#guard (F32Program.mk [("w", .f32)] [] [] (.floor (.lit 25 1))).checked = false
-- Negation (`neg`): the sign bit flipped, of `+0` and of a NaN too, unlike `0 - w`.
#guard (F32Program.mk [("w", .f32)] [] [] (.neg (.var "w"))).eval [.inr 0x3FC00000] = some 0xBFC00000
#guard (F32Program.mk [("w", .f32)] [] [] (.neg (.var "w"))).eval [.inr 0x00000000] = some 0x80000000
#guard (F32Program.mk [("w", .f32)] [] [] (.sub (.lit 0 0) (.var "w"))).eval [.inr 0x00000000] =
  some 0x00000000
#guard (F32Program.mk [("w", .f32)] [] [] (.neg (.var "w"))).eval [.inr 0x7FC00000] = some 0xFFC00000
-- A negated literal is checked, alone and as an operand; it reads no variable, so `sqrt(-1.5)`,
-- a sum of negated literals and a comparison of two constants are not.
#guard (F32Program.mk [("w", .f32)] [] [] (.neg (.lit 15 1))).checked
#guard (F32Program.mk [("w", .f32)] [] [] (.neg (.lit 15 1))).eval [.inr 0] = some 0xBFC00000
#guard (F32Program.mk [("w", .f32)] [] [] (.mul (.var "w") (.neg (.lit 15 1)))).checked
#guard (F32Program.mk [("w", .f32)] [] [] (.neg (.neg (.var "w")))).checked
#guard (F32Program.mk [("w", .f32)] [] [] (.sqrt (.neg (.lit 15 1)))).checked = false
#guard (F32Program.mk [("w", .f32)] [] [] (.add (.neg (.lit 1 0)) (.neg (.lit 2 0)))).checked = false
#guard (F32Program.mk [("w", .f32)] [] []
  (.selectLt (.neg (.lit 1 0)) (.lit 0 0) (.var "w") (.var "w"))).checked = false
#guard (F32Program.mk [("w", .f32)] [] [] (.neg (.lit (10 ^ 20) 0))).checked = false
-- A declaration read only by a word is read.
#guard (F32Program.mk [("w", .f32)] [] [("t", .mul (.var "w") (.lit 2 0))]
  (.ofBits (.shl (.ofF32 "t") 23))).checked
-- Comparison and choice (`selectLt`): `t` if `a < b`, otherwise `f`; false on a NaN and on two
-- zeros. `w` is 0.5 (0x3F000000), -0 (0x80000000), a NaN (0x7FC00000) or -∞ (0xFF800000).
#guard (F32Program.mk [("w", .f32)] [] [] (.selectLt (.var "w") (.lit 0 0) (.lit 1 0) (.var "w"))).eval
  [.inr 0x3F000000] = some 0x3F000000
#guard (F32Program.mk [("w", .f32)] [] [] (.selectLt (.var "w") (.lit 0 0) (.lit 1 0) (.var "w"))).eval
  [.inr 0x80000000] = some 0x80000000
#guard (F32Program.mk [("w", .f32)] [] [] (.selectLt (.var "w") (.lit 0 0) (.lit 1 0) (.var "w"))).eval
  [.inr 0x7FC00000] = some 0x7FC00000
#guard (F32Program.mk [("w", .f32)] [] [] (.selectLt (.var "w") (.lit 0 0) (.lit 1 0) (.var "w"))).eval
  [.inr 0xFF800000] = some 0x3F800000
#guard (F32Program.mk [("w", .f32)] [] [] (.selectLt (.var "w") (.lit 5 1) (.lit 0 0) (.lit 1 0))).checked
#guard (F32Program.mk [("w", .f32)] [] [] (.selectLt (.lit 0 0) (.lit 5 1) (.var "w") (.var "w"))).checked =
  false
#guard (F32Program.mk [("w", .f32)] [] [] (.selectLt (.var "w") (.lit 0 0) (.lit 1 0) (.var "v"))).checked =
  false
-- `min`, `max` and `clamp` keep the first operand on a NaN and the sign of a zero: `min w 0` is
-- `w` for `w = -0` and a NaN; `max 0 w` is `+0` for `w = -0`; `clamp w 0 1` is the NaN for a NaN,
-- `1` for `+∞`, `+0` for `-∞`, and `w` for `-0`.
#guard (F32Program.mk [("w", .f32)] [] [] (.min (.var "w") (.lit 0 0))).eval [.inr 0x80000000] =
  some 0x80000000
#guard (F32Program.mk [("w", .f32)] [] [] (.min (.var "w") (.lit 0 0))).eval [.inr 0x7FC00000] =
  some 0x7FC00000
#guard (F32Program.mk [("w", .f32)] [] [] (.min (.lit 0 0) (.var "w"))).eval [.inr 0x7FC00000] =
  some 0x00000000
#guard (F32Program.mk [("w", .f32)] [] [] (.max (.lit 0 0) (.var "w"))).eval [.inr 0x80000000] =
  some 0x00000000
#guard [(0x7FC00000, 0x7FC00000), (0x7F800000, 0x3F800000), (0xFF800000, 0x00000000),
  (0x80000000, 0x80000000), (0x3F000000, 0x3F000000), (0x40000000, 0x3F800000)].all fun (w, r) =>
  (F32Program.mk [("w", .f32)] [] [] (.clamp (.var "w") (.lit 0 0) (.lit 1 0))).eval [.inr w] = some r
#guard (F32Program.mk [("w", .f32)] [] [] (.clamp (.var "w") (.lit 0 0) (.lit 1 0))).checked
-- `maxNum a b` and `minNum a b` give the other operand on a NaN and the first on two zeros:
-- `(a, b, maxNum, minNum)` for 0.5 (0x3F000000), 1.0, 2.0, ±0, ±∞, the smallest subnormal and
-- the NaNs 0x7FC00000 and 0xFFC00001 (a NaN result is `b`'s bits).
#guard [(0x7FC00000, 0x3F000000, 0x3F000000, 0x3F000000),
  (0x3F000000, 0x7FC00000, 0x3F000000, 0x3F000000),
  (0x7FC00000, 0xFFC00001, 0xFFC00001, 0xFFC00001),
  (0x7FC00000, 0xFF800000, 0xFF800000, 0xFF800000),
  (0x7F800000, 0x7FC00000, 0x7F800000, 0x7F800000),
  (0x00000000, 0x80000000, 0x00000000, 0x00000000),
  (0x80000000, 0x00000000, 0x80000000, 0x80000000),
  (0x80000001, 0x00000001, 0x00000001, 0x80000001),
  (0x3F800000, 0x40000000, 0x40000000, 0x3F800000),
  (0x40000000, 0x3F800000, 0x40000000, 0x3F800000)].all fun (a, b, mx, mn) =>
  (F32Program.mk [("a", .f32), ("b", .f32)] [] [] (.maxNum (.var "a") (.var "b"))).eval
    [.inr a, .inr b] = some mx &&
  (F32Program.mk [("a", .f32), ("b", .f32)] [] [] (.minNum (.var "a") (.var "b"))).eval
    [.inr a, .inr b] = some mn
-- Checked when `a` reads a variable; not when `a` is a literal, which `a < 1.0` would compare
-- with a literal.
#guard (F32Program.mk [("w", .f32)] [] [] (.maxNum (.var "w") (.lit 0 0))).checked
#guard (F32Program.mk [("w", .f32)] [] [] (.maxNum (.lit 0 0) (.var "w"))).checked = false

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
-- Scope: a `u32` statement reads `u32` names only, also in a loop that never runs; an `f32`
-- declaration and the result read names in scope.
#guard (F32Program.mk [("a", .u32), ("w", .f32)] [.decl "s" (.var "a"),
  .loop "_k" 0 [.assign "s" (.xor (.var "s") (.var "w"))]] [] (.add (.ofU32 (.var "s")) (.var "w"))).eval
  [.inl 0, .inr 0] = some 0
#guard (F32Program.mk [("a", .u32), ("w", .f32)] [.decl "s" (.var "a"),
  .loop "_k" 0 [.assign "s" (.xor (.var "s") (.var "w"))]] [] (.add (.ofU32 (.var "s")) (.var "w"))).checked
  = false
#guard (F32Program.mk [("a", .u32), ("w", .f32)] [.decl "s" (.var "a"),
  .loop "_k" 0 [.assign "a" (.xor (.var "s") (.lit 1))]] [] (.add (.ofU32 (.var "s")) (.var "w"))).checked
  = false
#guard (F32Program.mk [("w", .f32)] [] [] (.add (.var "w") (.var "v"))).checked = false
#guard (F32Program.mk [("w", .f32)] [] [] (.add (.var "w") (.ofU32 (.var "w")))).checked = false
#guard (F32Program.mk [("w", .f32)] [] [("y", .mul (.var "z") (.var "w")), ("z", .var "w")]
  (.mul (.var "y") (.var "z"))).checked = false

end Evidentc.Ir
