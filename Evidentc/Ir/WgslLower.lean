import Evidentc.Ir.Let
import Evidentc.Target.Wgsl

/-!
# Lowering the straight-line IR to the WGSL AST

A program becomes one WGSL function (`Evidentc.Wgsl.U32FnDef`):

```
fn NAME(p1: u32, p2: u32) -> u32 {
    let t = e;   -- Ir.Stmt.decl that no later statement of its block assigns
    var v = e;   -- any other Ir.Stmt.decl
    v = e;       -- Ir.Stmt.assign
    for (var i = 0u; i < Nu; i++) {   -- Ir.Stmt.loop
        ...
    }
    return result;
}
```

`^`, `&`, `|`, `<<`, `>>`, `+`, `-`, `*`, `/` and `%` map to the same WGSL operator (on `u32`, `+`,
`-` and `*` wrap; a shift by an expression `b` to `a << b` and `a >> b`), the complement `not a` to `a ^ 4294967295u` (`Ir.not_eq_xor_allOnes`), a literal
to a `u32` literal such as `65535u`, and a shift amount `k` to the `u32` literal `ku`.
`select op a b t f` maps to the built-in function call `select(f, t, a op b)`, whose second
argument is the value when the condition holds (§ 17.3.3 select of the WGSL specification),
and `loop i n body` to `for (var i = 0u; i < nu; i++) { body }` (see
`Evidentc.Wgsl` for its semantics, which needs a count below `2^32` and a body that does not
declare `i`, as `Ir.Stmt.checked` requires, and for why such a loop keeps control flow
uniform, § 15.2 Uniformity); the checked lowering requires the divisor of every `/` and `%`
to be non-zero (`Ir.Expr.nonZero`), so no `/` or `%` by zero, which WGSL makes a
shader-creation error for a constant divisor and `a` or `0` otherwise, arises, and the amount
of every shift by an expression to be below `32` (`Ir.Expr.below32`), so that WGSL, which
takes a run-time amount modulo `32`, shifts by the amount itself. WGSL has no rotation operator; a rotation of `a` left by `k` becomes
`(a << ku) ^ (a >> (32 - k)u)`, which equals it when `0 < k < 32`
(`Ir.rotateLeft_eq_xor`). The checked lowering also requires the left operand of every
shift, rotation, `+`, `-`, `*` and `/` to read a variable, so none of them is a const-expression
(see `Ir.Expr.checked`). `Ir.Program.toWgsl_noConstArith` proves this for every checked
program (`Evidentc.Wgsl.U32FnDef.noConstArith`): every `+`, `-` and `*` of the WGSL AST has
an operand that reads a variable, so no overflow of a const-expression can arise, and `+`,
`-` and `*` wrap at run time. A `+`, `-` or `*` of two const-expressions also has no value under
`Evidentc.Wgsl.Expr.eval`.

A declaration is printed as the value declaration `let` when no later statement of its block
assigns it (`Ir.assigned`, `Ir.stmtsToWgsl`), as in Rust; `Ir.Stmt.toWgsl` on a single statement
prints `var`. The binding differs from the IR's only in mutability, which no statement uses
(`Evidentc.Ir.Let`): `Ir.execStmts_stmtsToWgsl` runs the block as `Ir.execLet`.

`Ir.Program.toWgsl_eval` proves that, for every checked program and every list of
arguments, the WGSL AST returns what the IR program returns (both `none` included).
`Ir.Program.toWgsl?` is the checked lowering the generator uses; `toWgsl?_eval` is the
same statement for its output, and `toWgsl?_ok_iff` says when it succeeds.

## Several result words

An `Ir.ArrayProgram` becomes a function that returns an array (`Evidentc.Wgsl.ArrayFnDef`):

```
fn NAME(p1: u32, p2: u32) -> array<u32, N> {
    var v = e;
    return array<u32, N>(r1, ..., rN);
}
```

or, when its parameters and results are the words of a state, a function that updates the
state through a pointer (`Evidentc.Wgsl.InPlaceFnDef`):

```
fn NAME(state: ptr<function, array<u32, N>>) {
    let p1 = (*state)[0u];
    let p2 = (*state)[1u];
    var v = e;
    *state = array<u32, N>(r1, ..., rN);
}
```

A fixed-size array is the one type for several words that both targets have without a
declaration of its own: a WGSL structure would be a module-scope declaration that the
function and its callers name (and that the WESL package would export), and Rust tuples
have no WGSL counterpart. The array is also the type of the state in the in-place form.

`Ir.ArrayProgram.toWgsl_eval` proves that, for every checked program and every list of
arguments, the WGSL AST returns the words the IR program returns, and
`Ir.ArrayProgram.toWgslInPlace_run` that, for every program that passes
`Ir.ArrayProgram.inPlaceChecked` and every array, the in-place function leaves in the array
the words the IR program returns on the words of the array: for a state-update program, the
stored state is the next state. `Ir.ArrayProgram.checked` requires at least one result (WGSL
has no array of zero elements) and fresh names for the declarations of the body (WGSL
rejects a second declaration of a name in the function's scope).
`toWgsl_noConstArith` and `toWgslInPlace_noConstArith` prove that no `+` or `*` is a
const-expression. `toWgsl?`, `toWgslInPlace?` and their `_eval`, `_run`, `_noConstArith`
and `_ok_iff` theorems are the checked lowerings.

## `f32`

An `Ir.F32Program` becomes `fn NAME(p1: T1, ...) -> f32 { ...; return result; }`
(`Evidentc.Wgsl.F32FnDef`) with the same statements, followed by one value declaration
`let x: f32 = e;` per `f32` declaration, in order. A `let` declaration is not a
const-expression, so an operation that reads one is evaluated at run time. `+`, `-`, `*` and `/` map to the same
WGSL operator with each operand parenthesized, as in `(a) * (b)`; a literal maps to a
decimal literal such as `1000.0` (an `AbstractFloat` converted to `f32`), the
conversion of a `u32` expression `e` to `f32(e)`, and a power `x ^ n` to its product tree
written out with `*`, as in `((x) * (x)) * ((x) * (x))` for `n = 4`: the lowering of a power
is the lowering of `Ir.FExpr.powTree x n` (`Ir.FExpr.toWgsl_pow`), the tree of the Rust
lowering; WGSL's `pow` is not used. Where WGSL
allows each operation to round differently, it allows that for each written product,
including the copies of a repeated subtree. `Ir.FExpr.checked` requires every `f32`
operation to have an operand that reads a variable, so none is a const-expression, in the
statements, the declarations or the result (`Ir.F32Program.toWgsl_noConstArith`).

`Ir.F32Program.toWgsl_evalF32` proves that, for every checked program, every binary32
interface `ops` and every list of arguments, the WGSL AST returns what the IR program
returns over `ops`; `Ir.F32Program.toWgsl_eval` is the case `ops = Binary32.rne`, the IR's
semantics. `Ir.F32Program.toWgsl?`, `toWgsl?_eval`, `toWgsl?_noConstArith` and
`toWgsl?_ok_iff` are the checked lowering and its theorems. These theorems are about the
WGSL AST's semantics, which is an idealization of WGSL: where WGSL allows other results
(rounding direction, the accuracy of `/`, flushing subnormals, signed zeros, overflow,
reassociation and fusion, literals), see `Evidentc.Wgsl`.
-/

namespace Evidentc

def Ir.CmpOp.toWgsl : Ir.CmpOp → Wgsl.CmpOp
  | .eq => .eq
  | .lt => .lt

theorem Ir.CmpOp.apply_toWgsl (op : Ir.CmpOp) (x y : BitVec 32) :
    op.toWgsl.apply x y = op.apply x y := by
  cases op <;> rfl

def Ir.Expr.toWgsl : Ir.Expr → Wgsl.Expr
  | .var n => .var n
  | .lit v => .lit v.toNat
  | .xor a b => .bin .xor a.toWgsl b.toWgsl
  | .and a b => .bin .and a.toWgsl b.toWgsl
  | .or a b => .bin .or a.toWgsl b.toWgsl
  | .not a => .bin .xor a.toWgsl (.lit 0xFFFFFFFF)
  | .shl a k => .bin .shl a.toWgsl (.lit k)
  | .shr a k => .bin .shr a.toWgsl (.lit k)
  | .add a b => .bin .add a.toWgsl b.toWgsl
  | .sub a b => .bin .sub a.toWgsl b.toWgsl
  | .mul a b => .bin .mul a.toWgsl b.toWgsl
  | .rotl a k => .bin .xor (.bin .shl a.toWgsl (.lit k)) (.bin .shr a.toWgsl (.lit (32 - k)))
  | .rem a b => .bin .rem a.toWgsl b.toWgsl
  | .div a b => .bin .div a.toWgsl b.toWgsl
  | .shlBy a b => .bin .shl a.toWgsl b.toWgsl
  | .shrBy a b => .bin .shr a.toWgsl b.toWgsl
  | .select op a b t f => .select op.toWgsl a.toWgsl b.toWgsl t.toWgsl f.toWgsl

mutual
/-- A statement on its own: a declaration as `var`. In a block, `Ir.stmtsToWgsl` prints a
declaration that no later statement of the block assigns as `let`. -/
def Ir.Stmt.toWgsl : Ir.Stmt → Wgsl.Stmt
  | .decl n e => .varDecl n e.toWgsl
  | .assign n e => .assign n e.toWgsl
  | .loop i n body => .forRange i n (Ir.stmtsToWgsl body)

/-- `Ir.Stmt.toWgsl` of every statement of a block, except that a declaration of `n` that no
later statement of the block assigns (`Ir.assigned`) becomes `let n = e;`. -/
def Ir.stmtsToWgsl : List Ir.Stmt → List Wgsl.Stmt
  | [] => []
  | .decl n e :: ss =>
    (if Ir.assigned n ss then .varDecl n e.toWgsl else .letDecl n e.toWgsl) :: Ir.stmtsToWgsl ss
  | .assign n e :: ss => (Ir.Stmt.assign n e).toWgsl :: Ir.stmtsToWgsl ss
  | .loop i c body :: ss => (Ir.Stmt.loop i c body).toWgsl :: Ir.stmtsToWgsl ss
end

mutual
theorem Ir.Stmt.declNames_toWgsl : ∀ s : Ir.Stmt, Wgsl.Stmt.declNames s.toWgsl = Ir.Stmt.declNames s
  | .decl _ _ | .assign _ _ => rfl
  | .loop i _ body => by
    simp only [Ir.Stmt.toWgsl, Wgsl.Stmt.declNames, Ir.Stmt.declNames, Ir.declNames_stmtsToWgsl body]

/-- The lowered block declares the names that the IR block declares, with `var` or `let`. -/
theorem Ir.declNames_stmtsToWgsl : ∀ ss : List Ir.Stmt,
    Wgsl.declNames (Ir.stmtsToWgsl ss) = Ir.declNames ss
  | [] => rfl
  | .decl n _ :: ss => by
    rw [Ir.stmtsToWgsl, Ir.declNames, ← Ir.declNames_stmtsToWgsl ss]
    split <;> rfl
  | .assign _ _ :: ss => by
    simp only [Ir.stmtsToWgsl, Ir.Stmt.toWgsl, Wgsl.declNames, Ir.declNames,
      Ir.declNames_stmtsToWgsl ss]
  | .loop i c body :: ss => by
    rw [Ir.stmtsToWgsl, Ir.declNames]
    show Wgsl.Stmt.declNames (Ir.Stmt.toWgsl (.loop i c body)) ++ _ = _
    rw [Ir.Stmt.declNames_toWgsl, Ir.declNames_stmtsToWgsl ss]
end

theorem Ir.declNames_toWgsl : ∀ ss : List Ir.Stmt,
    Wgsl.declNames (ss.map Ir.Stmt.toWgsl) = Ir.declNames ss
  | [] => rfl
  | .decl _ _ :: ss | .assign _ _ :: ss => by
    simp only [List.map_cons, Ir.Stmt.toWgsl, Wgsl.declNames, Ir.declNames, Ir.declNames_toWgsl ss]
  | .loop i c body :: ss => by
    rw [List.map_cons, Ir.declNames]
    show Wgsl.Stmt.declNames (Ir.Stmt.toWgsl (.loop i c body)) ++ _ = _
    rw [Ir.Stmt.declNames_toWgsl, Ir.declNames_toWgsl ss]

/-- Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `toWgsl?`. -/
def Ir.Program.toWgsl (name : String) (p : Ir.Program) : Wgsl.U32FnDef where
  name := name
  params := p.params
  body := Ir.stmtsToWgsl p.body
  result := p.result.toWgsl

theorem Ir.lookup_toWgsl (env : Wgsl.Env) (n : String) :
    Wgsl.Env.lookup env n = Ir.Env.lookup env n := by
  induction env with
  | nil => rfl
  | cons b env ih =>
    obtain ⟨m, mu, v⟩ := b
    simp only [Wgsl.Env.lookup, Ir.Env.lookup, ih]

theorem Ir.set_toWgsl (env : Wgsl.Env) (n : String) (w : BitVec 32) :
    Wgsl.Env.set env n w = Ir.Env.set env n w := by
  induction env with
  | nil => rfl
  | cons b env ih =>
    obtain ⟨m, mu, v⟩ := b
    simp only [Wgsl.Env.set, Ir.Env.set, ih]

/-- An expression that reads a variable in the IR's sense reads one in WGSL. The converse
fails for a `select` whose comparison alone reads a variable: it is not a const-expression in
WGSL, but `Ir.Expr.hasVar`, which is also about Rust types, does not count it. -/
theorem Ir.Expr.hasVar_toWgsl : ∀ e : Ir.Expr, e.hasVar = true → e.toWgsl.hasVar = true
  | .var _, _ => rfl
  | .lit _, h => by simp [Ir.Expr.hasVar] at h
  | .xor a b, h | .and a b, h | .or a b, h | .add a b, h | .sub a b, h | .mul a b, h | .rem a b, h
  | .div a b, h | .shlBy a b, h | .shrBy a b, h => by
    simp only [Ir.Expr.hasVar, Bool.or_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.hasVar, Bool.or_eq_true]
    exact h.imp a.hasVar_toWgsl b.hasVar_toWgsl
  | .not a, h | .shl a _, h | .shr a _, h | .rotl a _, h => by
    simp only [Ir.Expr.hasVar] at h
    simp [Ir.Expr.toWgsl, Wgsl.Expr.hasVar, a.hasVar_toWgsl h]
  | .select _ _ _ t f, h => by
    simp only [Ir.Expr.hasVar, Bool.or_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.hasVar, Bool.or_eq_true]
    rcases h with ht | hf
    · exact Or.inl (Or.inr (t.hasVar_toWgsl ht))
    · exact Or.inr (f.hasVar_toWgsl hf)

theorem Ir.Expr.toWgsl_eval (env : Ir.Env) :
    ∀ e : Ir.Expr, e.checked = true → Wgsl.Expr.eval env e.toWgsl = Ir.Expr.eval env e
  | .var n, _ => by
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Ir.Expr.eval, Ir.lookup_toWgsl]
  | .lit v, _ => by
    simp [Ir.Expr.toWgsl, Wgsl.Expr.eval, Ir.Expr.eval, v.isLt]
  | .xor a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Wgsl.BinOp.canOverflow, Bool.false_and,
      Bool.false_eq_true, if_false, Ir.Expr.eval, a.toWgsl_eval env h.1,
      b.toWgsl_eval env h.2, Wgsl.BinOp.apply]
    rfl
  | .and a b, h | .or a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Wgsl.BinOp.canOverflow, Bool.false_and,
      Bool.false_eq_true, if_false, Ir.Expr.eval, a.toWgsl_eval env h.1,
      b.toWgsl_eval env h.2, Wgsl.BinOp.apply]
    rfl
  | .not a, h => by
    simp only [Ir.Expr.checked] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Wgsl.BinOp.canOverflow, Bool.false_and,
      Bool.false_eq_true, if_false, Ir.Expr.eval, a.toWgsl_eval env h, Wgsl.BinOp.apply,
      Ir.not_eq_xor_allOnes]
    rfl
  | .shl a k, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk : k < 2 ^ 32 := Nat.lt_trans h.1.1 (by decide)
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Wgsl.BinOp.canOverflow, Bool.false_and,
      Bool.false_eq_true, if_false, Ir.Expr.eval, a.toWgsl_eval env h.2, hk, if_true,
      Wgsl.BinOp.apply]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      show (if (BitVec.ofNat 32 k).toNat < 32 then some (x <<< (BitVec.ofNat 32 k).toNat)
        else none) = some (x <<< k)
      rw [Ir.shiftAmount k h.1.1, if_pos h.1.1]
  | .shr a k, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk : k < 2 ^ 32 := Nat.lt_trans h.1.1 (by decide)
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Wgsl.BinOp.canOverflow, Bool.false_and,
      Bool.false_eq_true, if_false, Ir.Expr.eval, a.toWgsl_eval env h.2, hk, if_true,
      Wgsl.BinOp.apply]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      show (if (BitVec.ofNat 32 k).toNat < 32 then some (x >>> (BitVec.ofNat 32 k).toNat)
        else none) = some (x >>> k)
      rw [Ir.shiftAmount k h.1.1, if_pos h.1.1]
  | .add a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, a.hasVar_toWgsl h.1.1, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false, Ir.Expr.eval,
      a.toWgsl_eval env h.1.2, b.toWgsl_eval env h.2, Wgsl.BinOp.apply]
    rfl
  | .sub a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, a.hasVar_toWgsl h.1.1, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false, Ir.Expr.eval,
      a.toWgsl_eval env h.1.2, b.toWgsl_eval env h.2, Wgsl.BinOp.apply]
    rfl
  | .mul a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, a.hasVar_toWgsl h.1.1, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false, Ir.Expr.eval,
      a.toWgsl_eval env h.1.2, b.toWgsl_eval env h.2, Wgsl.BinOp.apply]
    rfl
  | .rotl a k, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk : k < 2 ^ 32 := Nat.lt_trans h.1.1.2 (by decide)
    have hk' : 32 - k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le 32 k) (by decide)
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Wgsl.BinOp.canOverflow, Bool.false_and,
      Bool.false_eq_true, if_false, Ir.Expr.eval, a.toWgsl_eval env h.2, hk, hk', if_true]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      show (do
          let l ← Wgsl.BinOp.apply .shl x (BitVec.ofNat 32 k)
          let r ← Wgsl.BinOp.apply .shr x (BitVec.ofNat 32 (32 - k))
          Wgsl.BinOp.apply .xor l r) = some (x.rotateLeft k)
      have hs : 32 - k < 32 := by omega
      simp only [Wgsl.BinOp.apply, Ir.shiftAmount k h.1.1.2, Ir.shiftAmount (32 - k) hs,
        if_pos h.1.1.2, if_pos hs, Option.bind_eq_bind, Option.bind_some,
        Ir.rotateLeft_eq_xor x k h.1.1.2]
  | .rem a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Wgsl.BinOp.canOverflow, Bool.false_and,
      Bool.false_eq_true, if_false, Ir.Expr.eval, a.toWgsl_eval env h.1.2, b.toWgsl_eval env h.2]
    cases ha : Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      cases hb : Ir.Expr.eval env b with
      | none => rfl
      | some y =>
        have hy : y ≠ 0 := Ir.Expr.nonZero_eval env b y h.1.1 hb
        simp only [Wgsl.BinOp.apply, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rw [if_neg hy]
  | .div a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, a.hasVar_toWgsl h.1.1.2, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false, Ir.Expr.eval,
      a.toWgsl_eval env h.1.2, b.toWgsl_eval env h.2]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      cases hb : Ir.Expr.eval env b with
      | none => rfl
      | some y =>
        have hy : y ≠ 0 := Ir.Expr.nonZero_eval env b y h.1.1.1 hb
        simp only [Wgsl.BinOp.apply, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rw [if_neg hy]
  | .shlBy a b, h | .shrBy a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Wgsl.BinOp.canOverflow, Bool.false_and,
      Bool.false_eq_true, if_false, Ir.Expr.eval, a.toWgsl_eval env h.1.2, b.toWgsl_eval env h.2]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      cases hb : Ir.Expr.eval env b with
      | none => rfl
      | some y =>
        have hy : y.toNat < 32 := Ir.Expr.below32_eval env b y h.1.1.1 hb
        simp only [Wgsl.BinOp.apply, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rw [if_pos hy]
  | .select op a b t f, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.eval, Ir.Expr.eval, a.toWgsl_eval env h.1.1.1.1,
      b.toWgsl_eval env h.1.1.1.2, t.toWgsl_eval env h.1.1.2, f.toWgsl_eval env h.1.2,
      Ir.CmpOp.apply_toWgsl]

mutual
/-- A checked statement runs in WGSL as in the IR. For a loop, both run the same iterations
(`Evidentc.forRange`), with the counter bound to the same value and the same bindings dropped
after each (`Evidentc.dropScope`); the count is below `2^32` and the body does not declare the
counter, so `Wgsl.Stmt.exec` gives the loop a value. -/
theorem Ir.Stmt.toWgsl_exec : ∀ (s : Ir.Stmt), s.checked = true → ∀ env : Ir.Env,
    Wgsl.Stmt.exec env s.toWgsl = Ir.Stmt.exec env s
  | .decl n e, h, env => by
    simp only [Ir.Stmt.toWgsl, Wgsl.Stmt.exec, Ir.Stmt.exec, e.toWgsl_eval env h]
  | .assign n e, h, env => by
    simp only [Ir.Stmt.toWgsl, Wgsl.Stmt.exec, Ir.Stmt.exec, e.toWgsl_eval env h,
      Ir.lookup_toWgsl, Ir.set_toWgsl]
  | .loop i n body, h, env => by
    simp only [Ir.Stmt.checked, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    have ih := Ir.execStmts_stmtsToWgsl body h.2
    have hc : n < 2 ^ 32 ∧ i ∉ Wgsl.declNames (Ir.stmtsToWgsl body) := by
      rw [Ir.declNames_stmtsToWgsl]
      refine ⟨h.1.1, fun hm => ?_⟩
      have := h.1.2
      simp [hm] at this
    simp only [Ir.Stmt.toWgsl, Wgsl.Stmt.exec, Ir.Stmt.exec, if_pos hc, ih, Ir.execLet_dropScope]

/-- Checked statements, printed as a block (`Ir.stmtsToWgsl`), run in WGSL as `Ir.execLet`
runs them: a declaration printed as `let` binds immutably. -/
theorem Ir.execStmts_stmtsToWgsl : ∀ (ss : List Ir.Stmt), Ir.stmtsChecked ss = true →
    ∀ env : Ir.Env, Wgsl.execStmts env (Ir.stmtsToWgsl ss) = Ir.execLet env ss
  | [], _, _ => rfl
  | .decl n e :: ss, h, env => by
    simp only [Ir.stmtsChecked, Ir.Stmt.checked, Bool.and_eq_true] at h
    have ih := Ir.execStmts_stmtsToWgsl ss h.2
    cases ha : Ir.assigned n ss <;>
      simp only [Ir.stmtsToWgsl, ha, Wgsl.execStmts, Wgsl.Stmt.exec, Ir.execLet, e.toWgsl_eval env h.1,
        if_true, if_false, Bool.false_eq_true, ih] <;>
      cases Ir.Expr.eval env e <;> rfl
  | .assign n e :: ss, h, env | .loop n _ e :: ss, h, env => by
    simp only [Ir.stmtsChecked, Bool.and_eq_true] at h
    simp only [Ir.stmtsToWgsl, Wgsl.execStmts, Ir.execLet, Ir.Stmt.toWgsl_exec _ h.1 env]
    cases Ir.Stmt.exec env _ with
    | none => rfl
    | some env' => exact Ir.execStmts_stmtsToWgsl ss h.2 env'
end

/-- Checked statements, each printed on its own (`Ir.Stmt.toWgsl`, declarations as `var`),
run in WGSL as in the IR, on every environment. -/
theorem Ir.execStmts_toWgsl : ∀ (ss : List Ir.Stmt), Ir.stmtsChecked ss = true → ∀ env : Ir.Env,
    Wgsl.execStmts env (ss.map Ir.Stmt.toWgsl) = Ir.execStmts env ss
  | [], _, _ => rfl
  | s :: ss, h, env => by
    simp only [Ir.stmtsChecked, Bool.and_eq_true] at h
    simp only [List.map_cons, Wgsl.execStmts, Ir.execStmts, Ir.Stmt.toWgsl_exec s h.1 env]
    cases Ir.Stmt.exec env s with
    | none => rfl
    | some env' => exact Ir.execStmts_toWgsl ss h.2 env'

/-- The lowered block runs in WGSL as the IR runs it, up to the mutability of the bindings
that `let` makes: an expression has the same value after both. -/
theorem Ir.execStmts_stmtsToWgsl_eval (ss : List Ir.Stmt) (h : Ir.stmtsChecked ss = true)
    (env : Ir.Env) (x : Ir.Expr) (hx : x.checked = true) :
    (Wgsl.execStmts env (Ir.stmtsToWgsl ss)).bind (Wgsl.Expr.eval · x.toWgsl) =
      (Ir.execStmts env ss).bind (Ir.Expr.eval · x) := by
  rw [Ir.execStmts_stmtsToWgsl ss h env, ← Ir.execLet_bind_eval]
  congr 1
  funext r
  exact x.toWgsl_eval r hx

/-- For every checked program and every list of arguments, the WGSL AST returns what the
IR program returns. -/
theorem Ir.Program.toWgsl_eval (name : String) (p : Ir.Program) (h : p.checked = true)
    (args : List (BitVec 32)) : (p.toWgsl name).eval args = p.eval args := by
  have h := Ir.Program.checked_parts h
  simp only [Wgsl.U32FnDef.eval, Ir.Program.eval, Ir.Program.toWgsl]
  by_cases hc : p.params.Nodup ∧ args.length = p.params.length
  · simp only [hc, and_self, ↓reduceIte]; exact Ir.execStmts_stmtsToWgsl_eval p.body h.1 _ p.result h.2
  · simp only [hc, ↓reduceIte]

/-- In the lowering of a checked expression, no `+` or `*` is a const-expression. -/
theorem Ir.Expr.toWgsl_noConstArith :
    ∀ e : Ir.Expr, e.checked = true → e.toWgsl.noConstArith = true
  | .var _, _ | .lit _, _ => rfl
  | .xor a b, h | .and a b, h | .or a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, Wgsl.BinOp.canOverflow, Bool.not_false,
      Bool.true_or, Bool.true_and, a.toWgsl_noConstArith h.1, b.toWgsl_noConstArith h.2,
      Bool.and_self]
  | .not a, h => by
    simp only [Ir.Expr.checked] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, Wgsl.BinOp.canOverflow, Bool.not_false,
      Bool.true_or, Bool.true_and, a.toWgsl_noConstArith h, Bool.and_true]
  | .shl a _, h | .shr a _, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, Wgsl.BinOp.canOverflow, Bool.not_false,
      Bool.true_or, Bool.true_and, a.toWgsl_noConstArith h.2, Bool.and_true]
  | .add a b, h | .sub a b, h | .mul a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, a.hasVar_toWgsl h.1.1, Bool.or_true,
      Bool.true_or, Bool.true_and, a.toWgsl_noConstArith h.1.2, b.toWgsl_noConstArith h.2,
      Bool.and_self]
  | .rotl a _, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, Wgsl.BinOp.canOverflow, Bool.not_false,
      Bool.true_or, Bool.true_and, a.toWgsl_noConstArith h.2, Bool.and_true]
  | .rem a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, Wgsl.BinOp.canOverflow, Bool.not_false,
      Bool.true_or, Bool.true_and, a.toWgsl_noConstArith h.1.2, b.toWgsl_noConstArith h.2,
      Bool.and_self]
  | .shlBy a b, h | .shrBy a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, Wgsl.BinOp.canOverflow, Bool.not_false,
      Bool.true_or, Bool.true_and, a.toWgsl_noConstArith h.1.2, b.toWgsl_noConstArith h.2,
      Bool.and_self]
  | .div a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, a.hasVar_toWgsl h.1.1.2, Bool.or_true,
      Bool.true_or, Bool.true_and, a.toWgsl_noConstArith h.1.2, b.toWgsl_noConstArith h.2,
      Bool.and_self]
  | .select _ a b t f, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toWgsl, Wgsl.Expr.noConstArith, a.toWgsl_noConstArith h.1.1.1.1,
      b.toWgsl_noConstArith h.1.1.1.2, t.toWgsl_noConstArith h.1.1.2, f.toWgsl_noConstArith h.1.2,
      Bool.and_self]

mutual
/-- In the lowering of a checked statement, no `+` or `*` is a const-expression; in a loop,
none in its body. -/
theorem Ir.Stmt.toWgsl_noConstArith : ∀ s : Ir.Stmt, s.checked = true → s.toWgsl.noConstArith = true
  | .decl _ e, h | .assign _ e, h => e.toWgsl_noConstArith h
  | .loop _ _ body, h => by
    simp only [Ir.Stmt.checked, Bool.and_eq_true] at h
    simp only [Ir.Stmt.toWgsl, Wgsl.Stmt.noConstArith, Ir.stmtsToWgsl_noConstArith body h.2]

/-- In the lowering of a checked block, no `+` or `*` is a const-expression. -/
theorem Ir.stmtsToWgsl_noConstArith : ∀ ss : List Ir.Stmt, Ir.stmtsChecked ss = true →
    Wgsl.stmtsNoConstArith (Ir.stmtsToWgsl ss) = true
  | [], _ => rfl
  | .decl n e :: ss, h => by
    simp only [Ir.stmtsChecked, Ir.Stmt.checked, Bool.and_eq_true] at h
    rw [Ir.stmtsToWgsl, Wgsl.stmtsNoConstArith, Ir.stmtsToWgsl_noConstArith ss h.2, Bool.and_true]
    split <;> exact e.toWgsl_noConstArith h.1
  | .assign n e :: ss, h | .loop n _ e :: ss, h => by
    simp only [Ir.stmtsChecked, Bool.and_eq_true] at h
    simp only [Ir.stmtsToWgsl, Wgsl.stmtsNoConstArith, Ir.Stmt.toWgsl_noConstArith _ h.1,
      Ir.stmtsToWgsl_noConstArith ss h.2, Bool.and_self]
end

/-- In the lowering of checked statements, each on its own, no `+` or `*` is a
const-expression. -/
theorem Ir.stmts_toWgsl_noConstArith : ∀ ss : List Ir.Stmt, Ir.stmtsChecked ss = true →
    Wgsl.stmtsNoConstArith (ss.map Ir.Stmt.toWgsl) = true
  | [], _ => rfl
  | s :: ss, h => by
    simp only [Ir.stmtsChecked, Bool.and_eq_true] at h
    simp only [List.map_cons, Wgsl.stmtsNoConstArith, Ir.Stmt.toWgsl_noConstArith s h.1,
      Ir.stmts_toWgsl_noConstArith ss h.2, Bool.and_self]

/-- In the WGSL AST lowered from a checked program, no `+` or `*` is a const-expression, so
no overflow of a const-expression can arise: each `+` and `*` has an operand that reads a
variable (a parameter or a `var`), and wraps at run time. -/
theorem Ir.Program.toWgsl_noConstArith (name : String) (p : Ir.Program) (h : p.checked = true) :
    (p.toWgsl name).noConstArith = true := by
  have h := Ir.Program.checked_parts h
  simp only [Wgsl.U32FnDef.noConstArith, Ir.Program.toWgsl, Ir.stmtsToWgsl_noConstArith _ h.1,
    p.result.toWgsl_noConstArith h.2, Bool.and_self]

/-- The checked lowering: refuses a function name that is not `Target.validName`
(`Target.checkName`), and a program that is not `Ir.Program.checked`: one with a
shift of 32 or more, a rotation by 0 or by 32 or more, or a shift, rotation, `+` or `*`
whose left operand reads no variable. -/
def Ir.Program.toWgsl? (name : String) (p : Ir.Program) : Except String Wgsl.U32FnDef :=
  Target.checkName name <|
    if p.checked then .ok (p.toWgsl name)
    else .error Ir.Program.uncheckedMessage

/-- What `toWgsl?` emits has a `Target.validName` function name. -/
theorem Ir.Program.toWgsl?_validName {name : String} {p} {f}
    (h : Ir.Program.toWgsl? name p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold Ir.Program.toWgsl? at h; exact h)

/-- Whenever the checked lowering succeeds, the WGSL AST returns what the IR program
returns, on every list of arguments. -/
theorem Ir.Program.toWgsl?_eval (name : String) (p : Ir.Program) (f : Wgsl.U32FnDef)
    (hf : p.toWgsl? name = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args := by
  unfold Ir.Program.toWgsl? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toWgsl_eval name h args
  · cases hf

/-- Whenever the checked lowering succeeds, no `+` or `*` of the WGSL AST is a
const-expression. -/
theorem Ir.Program.toWgsl?_noConstArith (name : String) (p : Ir.Program) (f : Wgsl.U32FnDef)
    (hf : p.toWgsl? name = .ok f) : f.noConstArith = true := by
  unfold Ir.Program.toWgsl? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toWgsl_noConstArith name h
  · cases hf

/-- The checked lowering succeeds exactly on checked programs with a `Target.validName`
function name. -/
theorem Ir.Program.toWgsl?_ok_iff (name : String) (p : Ir.Program) :
    (∃ f, p.toWgsl? name = .ok f) ↔ p.checked = true ∧ Target.validName name = true := by
  unfold Ir.Program.toWgsl?
  rw [Target.exists_checkName_ok, and_comm]
  refine and_congr_left fun _ => ?_
  constructor
  · intro ⟨f, hf⟩
    split at hf
    · assumption
    · cases hf
  · intro h
    rw [if_pos h]
    exact ⟨_, rfl⟩

/-! ## Several result words -/

/-- An `Ir.ArrayProgram` as a WGSL function that returns `array<u32, N>`.
Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `toWgsl?`. -/
def Ir.ArrayProgram.toWgsl (name : String) (p : Ir.ArrayProgram) : Wgsl.ArrayFnDef where
  name := name
  params := p.params
  body := Ir.stmtsToWgsl p.body
  results := p.results.map Ir.Expr.toWgsl

/-- An `Ir.ArrayProgram` as a WGSL function that updates the array behind
`state: ptr<function, array<u32, N>>`: the parameters are bound to the words of the array,
and the results are stored back.
Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `toWgslInPlace?`. -/
def Ir.ArrayProgram.toWgslInPlace (name state : String) (p : Ir.ArrayProgram) :
    Wgsl.InPlaceFnDef where
  name := name
  state := state
  loads := p.params
  body := Ir.stmtsToWgsl p.body
  results := p.results.map Ir.Expr.toWgsl

theorem Ir.mapM_toWgsl (env : Ir.Env) :
    ∀ es : List Ir.Expr, (∀ e ∈ es, e.checked = true) →
      (es.map Ir.Expr.toWgsl).mapM (Wgsl.Expr.eval env) = es.mapM (Ir.Expr.eval env)
  | [], _ => rfl
  | e :: es, h => by
    simp only [List.map_cons, List.mapM_cons, e.toWgsl_eval env (h e (List.mem_cons_self ..)),
      Ir.mapM_toWgsl env es (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]

/-- `Ir.execStmts_stmtsToWgsl_eval` for a list of expressions. -/
theorem Ir.execStmts_stmtsToWgsl_mapM (ss : List Ir.Stmt) (h : Ir.stmtsChecked ss = true)
    (env : Ir.Env) (xs : List Ir.Expr) (hx : ∀ x ∈ xs, x.checked = true) :
    (Wgsl.execStmts env (Ir.stmtsToWgsl ss)).bind (fun r => (xs.map Ir.Expr.toWgsl).mapM (·.eval r)) =
      (Ir.execStmts env ss).bind (fun r => xs.mapM (·.eval r)) := by
  rw [Ir.execStmts_stmtsToWgsl ss h env, ← Ir.execLet_bind_mapM]
  congr 1
  funext r
  exact Ir.mapM_toWgsl r xs hx


/-- For every checked program and every list of arguments, the WGSL AST returns the words
the IR program returns. -/
theorem Ir.ArrayProgram.toWgsl_eval (name : String) (p : Ir.ArrayProgram) (h : p.checked = true)
    (args : List (BitVec 32)) : (p.toWgsl name).eval args = p.eval args := by
  obtain ⟨hb, hr, hne, hnd, hdp⟩ := Ir.ArrayProgram.checked_parts h
  have hne' : p.results.map Ir.Expr.toWgsl ≠ [] := by simpa using hne
  simp only [Wgsl.ArrayFnDef.eval, Ir.ArrayProgram.eval, Ir.ArrayProgram.toWgsl,
    Ir.declNames_stmtsToWgsl]
  by_cases hp : p.params.Nodup ∧ args.length = p.params.length
  · rw [if_pos ⟨hp.1, hp.2, hne', hnd, hdp⟩, if_pos hp]
    exact Ir.execStmts_stmtsToWgsl_mapM p.body hb _ p.results hr
  · rw [if_neg (fun h' => hp ⟨h'.1, h'.2.1⟩), if_neg hp]


theorem Ir.exprs_toWgsl_noConstArith (es : List Ir.Expr) (h : ∀ e ∈ es, e.checked = true) :
    (es.map Ir.Expr.toWgsl).all (·.noConstArith) = true := by
  simp only [List.all_eq_true, List.mem_map]
  rintro _ ⟨e, he, rfl⟩
  exact e.toWgsl_noConstArith (h e he)

/-- In the WGSL AST lowered from a checked program, no `+` or `*` is a const-expression. -/
theorem Ir.ArrayProgram.toWgsl_noConstArith (name : String) (p : Ir.ArrayProgram)
    (h : p.checked = true) : (p.toWgsl name).noConstArith = true := by
  obtain ⟨hb, hr, -⟩ := Ir.ArrayProgram.checked_parts h
  simp only [Wgsl.ArrayFnDef.noConstArith, Ir.ArrayProgram.toWgsl,
    Ir.stmtsToWgsl_noConstArith _ hb, Ir.exprs_toWgsl_noConstArith _ hr, Bool.and_self]

/-- The checked lowering: refuses a function name that is not `Target.validName`
(`Target.checkName`), and a program that is not `Ir.ArrayProgram.checked`. -/
def Ir.ArrayProgram.toWgsl? (name : String) (p : Ir.ArrayProgram) : Except String Wgsl.ArrayFnDef :=
  Target.checkName name <|
    if p.checked then .ok (p.toWgsl name)
    else .error Ir.ArrayProgram.uncheckedMessage

/-- What `toWgsl?` emits has a `Target.validName` function name. -/
theorem Ir.ArrayProgram.toWgsl?_validName {name : String} {p} {f}
    (h : Ir.ArrayProgram.toWgsl? name p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold Ir.ArrayProgram.toWgsl? at h; exact h)

/-- Whenever the checked lowering succeeds, the WGSL AST returns the words the IR program
returns, on every list of arguments. -/
theorem Ir.ArrayProgram.toWgsl?_eval (name : String) (p : Ir.ArrayProgram) (f : Wgsl.ArrayFnDef)
    (hf : p.toWgsl? name = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args := by
  unfold Ir.ArrayProgram.toWgsl? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toWgsl_eval name h args
  · cases hf

/-- Whenever the checked lowering succeeds, no `+` or `*` of the WGSL AST is a
const-expression. -/
theorem Ir.ArrayProgram.toWgsl?_noConstArith (name : String) (p : Ir.ArrayProgram)
    (f : Wgsl.ArrayFnDef) (hf : p.toWgsl? name = .ok f) : f.noConstArith = true := by
  unfold Ir.ArrayProgram.toWgsl? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toWgsl_noConstArith name h
  · cases hf

/-- The checked lowering succeeds exactly on checked programs with a `Target.validName`
function name. -/
theorem Ir.ArrayProgram.toWgsl?_ok_iff (name : String) (p : Ir.ArrayProgram) :
    (∃ f, p.toWgsl? name = .ok f) ↔ p.checked = true ∧ Target.validName name = true := by
  unfold Ir.ArrayProgram.toWgsl?
  rw [Target.exists_checkName_ok, and_comm]
  refine and_congr_left fun _ => ?_
  constructor
  · intro ⟨f, hf⟩
    split at hf
    · assumption
    · cases hf
  · intro h
    rw [if_pos h]
    exact ⟨_, rfl⟩

/-- For every program that passes the in-place check and every array `s`, the WGSL
function that updates the array behind its pointer leaves in it the words the IR program
returns on the words of `s` (both `none` included). For a state-update program, the stored
state is the next state. -/
theorem Ir.ArrayProgram.toWgslInPlace_run (name state : String) (p : Ir.ArrayProgram)
    (h : p.inPlaceChecked state = true) (s : List (BitVec 32)) :
    (p.toWgslInPlace name state).run s = p.eval s := by
  obtain ⟨hc, hlen, hsp, hsd⟩ := Ir.ArrayProgram.inPlaceChecked_parts h
  obtain ⟨hb, hr, hne, hnd, hdp⟩ := Ir.ArrayProgram.checked_parts hc
  have hpne : p.params ≠ [] := by
    intro he
    rw [he, List.length_nil, List.length_eq_zero_iff] at hlen
    exact hne hlen
  simp only [Wgsl.InPlaceFnDef.run, Ir.ArrayProgram.eval, Ir.ArrayProgram.toWgslInPlace,
    List.length_map, Ir.declNames_stmtsToWgsl]
  by_cases hp : p.params.Nodup ∧ s.length = p.params.length
  · rw [if_pos ⟨hp.1, hp.2, hlen, hpne, hsp, hsd, hnd, hdp⟩, if_pos hp]
    exact Ir.execStmts_stmtsToWgsl_mapM p.body hb _ p.results hr
  · rw [if_neg (fun h' => hp ⟨h'.1, h'.2.1⟩), if_neg hp]

/-- In the in-place WGSL AST lowered from a checked program, no `+` or `*` is a
const-expression. -/
theorem Ir.ArrayProgram.toWgslInPlace_noConstArith (name state : String) (p : Ir.ArrayProgram)
    (h : p.checked = true) : (p.toWgslInPlace name state).noConstArith = true := by
  obtain ⟨hb, hr, -⟩ := Ir.ArrayProgram.checked_parts h
  simp only [Wgsl.InPlaceFnDef.noConstArith, Ir.ArrayProgram.toWgslInPlace,
    Ir.stmtsToWgsl_noConstArith _ hb, Ir.exprs_toWgsl_noConstArith _ hr, Bool.and_self]

/-- The checked in-place lowering: refuses a function name that is not `Target.validName`
(`Target.checkName`), and a program that is not
`Ir.ArrayProgram.inPlaceChecked` for the state name. -/
def Ir.ArrayProgram.toWgslInPlace? (name state : String) (p : Ir.ArrayProgram) :
    Except String Wgsl.InPlaceFnDef :=
  Target.checkName name <|
    if p.inPlaceChecked state then .ok (p.toWgslInPlace name state)
    else .error Ir.ArrayProgram.inPlaceUncheckedMessage

/-- What `toWgslInPlace?` emits has a `Target.validName` function name. -/
theorem Ir.ArrayProgram.toWgslInPlace?_validName {name state : String} {p} {f}
    (h : Ir.ArrayProgram.toWgslInPlace? name state p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold Ir.ArrayProgram.toWgslInPlace? at h; exact h)

/-- Whenever the checked in-place lowering succeeds, the WGSL function leaves in every array
the words the IR program returns on its words. -/
theorem Ir.ArrayProgram.toWgslInPlace?_run (name state : String) (p : Ir.ArrayProgram)
    (f : Wgsl.InPlaceFnDef) (hf : p.toWgslInPlace? name state = .ok f) (s : List (BitVec 32)) :
    f.run s = p.eval s := by
  unfold Ir.ArrayProgram.toWgslInPlace? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toWgslInPlace_run name state h s
  · cases hf

/-- Whenever the checked in-place lowering succeeds, no `+` or `*` of the WGSL AST is a
const-expression. -/
theorem Ir.ArrayProgram.toWgslInPlace?_noConstArith (name state : String) (p : Ir.ArrayProgram)
    (f : Wgsl.InPlaceFnDef) (hf : p.toWgslInPlace? name state = .ok f) : f.noConstArith = true := by
  unfold Ir.ArrayProgram.toWgslInPlace? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toWgslInPlace_noConstArith name state (Ir.ArrayProgram.inPlaceChecked_parts h).1
  · cases hf

/-- The checked in-place lowering succeeds exactly on the programs that pass the in-place
check, with a `Target.validName` function name. -/
theorem Ir.ArrayProgram.toWgslInPlace?_ok_iff (name state : String) (p : Ir.ArrayProgram) :
    (∃ f, p.toWgslInPlace? name state = .ok f) ↔ p.inPlaceChecked state = true
      ∧ Target.validName name = true := by
  unfold Ir.ArrayProgram.toWgslInPlace?
  rw [Target.exists_checkName_ok, and_comm]
  refine and_congr_left fun _ => ?_
  constructor
  · intro ⟨f, hf⟩
    split at hf
    · assumption
    · cases hf
  · intro h
    rw [if_pos h]
    exact ⟨_, rfl⟩

/-! ## `f32` -/

def Ir.Ty.toWgsl : Ir.Ty → Wgsl.Ty
  | .u32 => .u32
  | .f32 => .f32

/-- `x ^ n` as the WGSL expression of the tree of `Ir.powSq`: each product `(a) * (b)`, each
leaf `x`, and `1.0` for `n = 0`. -/
def Ir.FExpr.powToWgsl (x : String) (n : Nat) : Wgsl.Expr :=
  Ir.powSq (fun a b => .bin .mul (.paren a) (.paren b)) (.f32Lit 1 0) (.var x) n

/-- A word: `u32(x)`, and `w << k` with the literal `k`. -/
def Ir.FWord.toWgsl : Ir.FWord → Wgsl.Expr
  | .ofF32 x => .u32Of (.var x)
  | .shl w k => .bin .shl w.toWgsl (.lit k)

def Ir.FExpr.toWgsl : Ir.FExpr → Wgsl.Expr
  | .var n => .var n
  | .lit m e => .f32Lit m e
  | .add a b => .bin .add (.paren a.toWgsl) (.paren b.toWgsl)
  | .sub a b => .bin .sub (.paren a.toWgsl) (.paren b.toWgsl)
  | .mul a b => .bin .mul (.paren a.toWgsl) (.paren b.toWgsl)
  | .div a b => .bin .div (.paren a.toWgsl) (.paren b.toWgsl)
  | .neg a => .neg a.toWgsl
  | .ofU32 a => .f32Of a.toWgsl
  | .pow x n => Ir.FExpr.powToWgsl x n
  | .sqrt a => .sqrt a.toWgsl
  | .trunc a => .trunc a.toWgsl
  | .floor a => .floor a.toWgsl
  | .ofBits w => .bitcastF32 w.toWgsl
  | .exponentField x => .exponentField x
  | .selectLt a b t f => .select .lt (.paren a.toWgsl) (.paren b.toWgsl) t.toWgsl f.toWgsl

/-- A lowered word reads a variable, and has no const-expression. -/
theorem Ir.FWord.hasVar_noConstArith_toWgsl :
    ∀ w : Ir.FWord, w.toWgsl.hasVar = true ∧ w.toWgsl.noConstArith = true
  | .ofF32 _ => ⟨rfl, rfl⟩
  | .shl w _ => by
    simp [Ir.FWord.toWgsl, Wgsl.Expr.hasVar, Wgsl.Expr.noConstArith, Wgsl.BinOp.canOverflow,
      (w.hasVar_noConstArith_toWgsl).1, (w.hasVar_noConstArith_toWgsl).2]

/-- A checked word, read by the WGSL AST, has the IR's value. -/
theorem Ir.FWord.toWgsl_evalWord {F : Type} (ops : Binary32Ops F) (env : Ir.Env)
    (fenv : List (String × F)) :
    ∀ w : Ir.FWord, w.checked = true → Wgsl.Expr.evalWord ops env fenv w.toWgsl = w.evalWith ops fenv
  | .ofF32 _, _ => rfl
  | .shl w k, h => by
    simp only [Ir.FWord.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk : k < 2 ^ 32 := Nat.lt_trans h.1 (by decide)
    simp only [Ir.FWord.toWgsl, Wgsl.Expr.evalWord, Wgsl.Expr.eval, hk, if_true,
      w.toWgsl_evalWord ops env fenv h.2, Ir.FWord.evalWith]
    cases Ir.FWord.evalWith ops fenv w with
    | none => rfl
    | some x =>
      show (if (BitVec.ofNat 32 k).toNat < 32 then some (x <<< (BitVec.ofNat 32 k).toNat)
        else none) = some (x <<< k)
      rw [Ir.shiftAmount k h.1, if_pos h.1]

/-- For `n ≥ 1`, every product of the tree of a power reads a variable, and none is a
const-expression. -/
theorem Ir.FExpr.powToWgsl_hasVar_noConstArith (x : String) (n : Nat) (hn : 1 ≤ n) :
    (Ir.FExpr.powToWgsl x n).hasVar = true ∧ (Ir.FExpr.powToWgsl x n).noConstArith = true :=
  Ir.powSq_induction _ _ _ (fun e : Wgsl.Expr => e.hasVar = true ∧ e.noConstArith = true) ⟨rfl, rfl⟩
    (fun a b ha hb => by
      simp [Wgsl.Expr.hasVar, Wgsl.Expr.noConstArith, ha.1, ha.2, hb.2]) n hn

/-- The tree of a power, read by the WGSL AST: the IR's value of `x ^ n` for `n ≥ 1`. -/
theorem Ir.FExpr.powToWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (env : Ir.Env)
    (fenv : List (String × F)) (x : String) (n : Nat) (hn : 1 ≤ n) :
    Wgsl.Expr.evalF32 ops env fenv (Ir.FExpr.powToWgsl x n) =
      (Ir.FExpr.pow x n).evalWith ops env fenv := by
  have hone : Wgsl.Expr.evalF32 ops env fenv (.f32Lit 1 0) = some (ops.ofDecimal 1 0) := by
    simp only [Wgsl.Expr.evalF32]
    rw [if_pos (by decide)]
  rw [Ir.FExpr.powToWgsl, Ir.powSq_map _ (Ir.optMul ops.mul) (Wgsl.Expr.evalF32 ops env fenv)
    _ _ (fun e : Wgsl.Expr => e.hasVar = true) rfl
    (fun a b ha _ => by simp [Wgsl.Expr.hasVar, ha])
    (fun a b ha _ => by simp [Wgsl.Expr.evalF32, Wgsl.Expr.hasVar, ha, Ir.optMul]),
    hone, Ir.powSq_optMul _ _ _ _ hn]
  simp only [Ir.FExpr.evalWith, Wgsl.Expr.evalF32]
  cases fenv.lookup x <;> rfl

/-- A power lowers to the lowering of its explicit product tree (`Ir.FExpr.powTree`), the
same AST and so the same printed text: `x ^ 4` is lowered as `(x * x) * (x * x)` would be. -/
theorem Ir.FExpr.toWgsl_pow (x : String) (n : Nat) :
    (Ir.FExpr.pow x n).toWgsl = (Ir.FExpr.powTree x n).toWgsl := by
  rw [Ir.FExpr.powTree, Ir.powSq_map Ir.FExpr.mul
    (fun a b : Wgsl.Expr => .bin .mul (.paren a) (.paren b)) Ir.FExpr.toWgsl
    (.lit 1 0) (.var x) (fun _ => True) trivial (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => rfl) n]
  rfl

/-- Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `toWgsl?`. -/
def Ir.F32Program.toWgsl (name : String) (p : Ir.F32Program) : Wgsl.F32FnDef where
  name := name
  params := p.params.map fun (n, t) => (n, t.toWgsl)
  body := Ir.stmtsToWgsl p.body
  lets := p.decls.map fun (n, e) => (n, e.toWgsl)
  result := p.result.toWgsl

/-- An `f32` expression that reads a variable in the IR's sense reads one in WGSL. -/
theorem Ir.FExpr.hasVar_toWgsl : ∀ e : Ir.FExpr, e.hasVar = true → e.toWgsl.hasVar = true
  | .var _, _ | .exponentField _, _ => rfl
  | .lit _ _, h => by simp [Ir.FExpr.hasVar] at h
  | .add a b, h | .sub a b, h | .mul a b, h | .div a b, h => by
    simp only [Ir.FExpr.hasVar, Bool.or_eq_true] at h
    simp only [Ir.FExpr.toWgsl, Wgsl.Expr.hasVar, Bool.or_eq_true]
    exact h.imp a.hasVar_toWgsl b.hasVar_toWgsl
  | .ofU32 a, h => by
    simp only [Ir.FExpr.hasVar] at h
    simp only [Ir.FExpr.toWgsl, Wgsl.Expr.hasVar, a.hasVar_toWgsl h]
  | .neg a, h | .sqrt a, h | .trunc a, h | .floor a, h => by
    simp only [Ir.FExpr.hasVar] at h
    simp only [Ir.FExpr.toWgsl, Wgsl.Expr.hasVar, a.hasVar_toWgsl h]
  | .ofBits w, _ => by
    simp only [Ir.FExpr.toWgsl, Wgsl.Expr.hasVar, (w.hasVar_noConstArith_toWgsl).1]
  | .selectLt _ _ t f, h => by
    simp only [Ir.FExpr.hasVar, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [Ir.FExpr.toWgsl, Wgsl.Expr.hasVar, t.hasVar_toWgsl h]
    · simp [Ir.FExpr.toWgsl, Wgsl.Expr.hasVar, f.hasVar_toWgsl h]
  | .pow x n, h => by
    simp only [Ir.FExpr.toWgsl]
    cases n with
    | zero => simp [Ir.FExpr.hasVar] at h
    | succ n => exact (Ir.FExpr.powToWgsl_hasVar_noConstArith x (n + 1) (by omega)).1

theorem Ir.FExpr.toWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (env : Ir.Env)
    (fenv : List (String × F)) :
    ∀ e : Ir.FExpr, e.checked = true →
      Wgsl.Expr.evalF32 ops env fenv e.toWgsl = e.evalWith ops env fenv
  | .var _, _ | .exponentField _, _ => rfl
  | .lit m e, h => by
    simp only [Ir.FExpr.checked] at h
    simp only [Ir.FExpr.toWgsl, Wgsl.Expr.evalF32, h, if_true, Ir.FExpr.evalWith]
  | .add a b, h | .sub a b, h | .mul a b, h | .div a b, h => by
    simp only [Ir.FExpr.checked, Bool.and_eq_true, Bool.or_eq_true] at h
    have hv : (!a.toWgsl.hasVar && !b.toWgsl.hasVar) = false := by
      cases h.1.1 with
      | inl ha => simp [a.hasVar_toWgsl ha]
      | inr hb => simp [b.hasVar_toWgsl hb]
    simp only [Ir.FExpr.toWgsl, Wgsl.Expr.evalF32, Wgsl.Expr.hasVar, hv, Bool.false_eq_true,
      if_false, Ir.FExpr.evalWith,
      a.toWgsl_evalF32 ops env fenv h.1.2, b.toWgsl_evalF32 ops env fenv h.2]
  | .ofU32 a, h => by
    simp only [Ir.FExpr.checked, Bool.and_eq_true] at h
    simp only [Ir.FExpr.toWgsl, Wgsl.Expr.evalF32, Ir.FExpr.evalWith, a.toWgsl_eval env h.2]
  | .pow x n, h => by
    simp only [Ir.FExpr.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Ir.FExpr.powToWgsl_evalF32 ops env fenv x n (by omega)
  | .neg a, h => by
    simp only [Ir.FExpr.checked] at h
    simp only [Ir.FExpr.toWgsl, Wgsl.Expr.evalF32, Ir.FExpr.evalWith,
      a.toWgsl_evalF32 ops env fenv h]
  | .sqrt a, h | .trunc a, h | .floor a, h => by
    simp only [Ir.FExpr.checked, Bool.and_eq_true] at h
    simp only [Ir.FExpr.toWgsl, Wgsl.Expr.evalF32, Ir.FExpr.evalWith, a.hasVar_toWgsl h.1,
      if_true, a.toWgsl_evalF32 ops env fenv h.2]
  | .ofBits w, h => by
    simp only [Ir.FExpr.checked] at h
    simp only [Ir.FExpr.toWgsl, Wgsl.Expr.evalF32, Ir.FExpr.evalWith,
      w.toWgsl_evalWord ops env fenv h]
  | .selectLt a b t f, h => by
    simp only [Ir.FExpr.checked, Bool.and_eq_true, Bool.or_eq_true] at h
    have hv : (a.toWgsl.paren.hasVar || b.toWgsl.paren.hasVar) = true := by
      cases h.1.1.1.1 with
      | inl ha => simp [Wgsl.Expr.hasVar, a.hasVar_toWgsl ha]
      | inr hb => simp [Wgsl.Expr.hasVar, b.hasVar_toWgsl hb]
    simp only [Ir.FExpr.toWgsl, Wgsl.Expr.evalF32, hv, if_true, Ir.FExpr.evalWith,
      a.toWgsl_evalF32 ops env fenv h.1.1.1.2, b.toWgsl_evalF32 ops env fenv h.1.1.2,
      t.toWgsl_evalF32 ops env fenv h.1.2, f.toWgsl_evalF32 ops env fenv h.2]

theorem Ir.bindParams_toWgsl {F : Type} :
    ∀ (ps : List (String × Ir.Ty)) (args : List (BitVec 32 ⊕ F)),
      Wgsl.bindParams (ps.map fun (n, t) => (n, t.toWgsl)) args = Ir.bindParams ps args
  | [], [] => rfl
  | [], _ :: _ => rfl
  | (_, .u32) :: _, [] | (_, .f32) :: _, [] => rfl
  | (_, .u32) :: _, .inr _ :: _ | (_, .f32) :: _, .inl _ :: _ => rfl
  | (n, .u32) :: ps, .inl v :: as => by
    have ih := Ir.bindParams_toWgsl ps as
    simp only [List.map_cons, Ir.Ty.toWgsl, Wgsl.bindParams, Ir.bindParams] at ih ⊢
    rw [ih]
  | (n, .f32) :: ps, .inr x :: as => by
    have ih := Ir.bindParams_toWgsl ps as
    simp only [List.map_cons, Ir.Ty.toWgsl, Wgsl.bindParams, Ir.bindParams] at ih ⊢
    rw [ih]

/-- The declarations `let x: f32 = e;` lowered from checked declarations bind what the
declarations bind. -/
theorem Ir.execFDecls_toWgsl {F : Type} (ops : Binary32Ops F) (env : Ir.Env) :
    ∀ (ds : List (String × Ir.FExpr)), (∀ d ∈ ds, d.2.checked = true) →
      ∀ fenv : List (String × F),
        Wgsl.execLets ops env (ds.map fun (n, e) => (n, e.toWgsl)) fenv =
          Ir.execFDecls ops env ds fenv
  | [], _, _ => rfl
  | (n, e) :: ds, h, fenv => by
    simp only [List.map_cons, Wgsl.execLets, Ir.execFDecls,
      e.toWgsl_evalF32 ops env fenv (h (n, e) (List.mem_cons_self ..))]
    cases Ir.FExpr.evalWith ops env fenv e with
    | none => rfl
    | some x =>
      exact Ir.execFDecls_toWgsl ops env ds (fun d hd => h d (List.mem_cons_of_mem _ hd)) _

/-- For every checked program, every binary32 interface `ops` and every list of arguments,
the WGSL AST returns what the IR program returns over `ops`. -/
theorem Ir.F32Program.toWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (name : String)
    (p : Ir.F32Program) (h : p.checked = true) (args : List (BitVec 32 ⊕ F)) :
    (p.toWgsl name).evalF32 ops args = p.evalWith ops args := by
  simp only [Wgsl.F32FnDef.evalF32, Ir.F32Program.evalWith, Ir.F32Program.toWgsl, List.map_map]
  have hn : List.map ((·.1) ∘ fun (x : String × Ir.Ty) => (x.1, x.2.toWgsl)) p.params =
      p.params.map (·.1) := rfl
  rw [hn, Ir.bindParams_toWgsl]
  split
  · cases Ir.bindParams p.params args with
    | none => rfl
    | some ef =>
      show (Wgsl.execStmts ef.1 _ >>= _) = (Ir.execStmts ef.1 p.body >>= _)
      rw [Ir.execStmts_stmtsToWgsl _ (Ir.F32Program.checked_body h)]
      refine Ir.rel_bind_eq (Ir.execLet_rel ef.1 p.body) fun a env hv => ?_
      show (Wgsl.execLets ops a _ ef.2 >>= _) = (Ir.execFDecls ops env p.decls ef.2 >>= _)
      rw [Ir.execFDecls_toWgsl ops a _ (Ir.F32Program.checked_decls h), Ir.execFDecls_vals ops hv]
      cases Ir.execFDecls ops env p.decls ef.2 with
      | none => rfl
      | some fenv =>
        show Wgsl.Expr.evalF32 ops a fenv p.result.toWgsl = Ir.FExpr.evalWith ops env fenv p.result
        rw [← Ir.FExpr.evalWith_vals ops hv]
        exact p.result.toWgsl_evalF32 ops a fenv (Ir.F32Program.checked_result h)
  · rfl

/-- For every checked program and every list of arguments, the WGSL AST read in IEEE 754
binary32 with round-to-nearest-even returns what the IR program returns. -/
theorem Ir.F32Program.toWgsl_eval (name : String) (p : Ir.F32Program) (h : p.checked = true)
    (args : List (BitVec 32 ⊕ BitVec 32)) :
    (p.toWgsl name).evalF32 Binary32.rne args = p.eval args :=
  p.toWgsl_evalF32 Binary32.rne name h args

/-- In the lowering of a checked `f32` expression, no `+`, `-`, `*`, `/`, `sqrt`, `trunc` or
`floor` is a const-expression. -/
theorem Ir.FExpr.toWgsl_noConstArith :
    ∀ e : Ir.FExpr, e.checked = true → e.toWgsl.noConstArith = true
  | .var _, _ | .lit _ _, _ | .exponentField _, _ => rfl
  | .add a b, h | .sub a b, h | .mul a b, h | .div a b, h => by
    simp only [Ir.FExpr.checked, Bool.and_eq_true, Bool.or_eq_true] at h
    have hv : (a.toWgsl.paren.hasVar || b.toWgsl.paren.hasVar) = true := by
      simp only [Wgsl.Expr.hasVar, Bool.or_eq_true]
      exact h.1.1.imp a.hasVar_toWgsl b.hasVar_toWgsl
    simp only [Ir.FExpr.toWgsl, Wgsl.Expr.noConstArith, Bool.or_assoc, hv, Bool.or_true,
      Bool.true_and, a.toWgsl_noConstArith h.1.2, b.toWgsl_noConstArith h.2, Bool.and_self]
  | .ofU32 a, h => by
    simp only [Ir.FExpr.checked, Bool.and_eq_true] at h
    simp only [Ir.FExpr.toWgsl, Wgsl.Expr.noConstArith, a.toWgsl_noConstArith h.2]
  | .pow x n, h => by
    simp only [Ir.FExpr.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (Ir.FExpr.powToWgsl_hasVar_noConstArith x n (by omega)).2
  | .neg a, h => by
    simp only [Ir.FExpr.checked] at h
    simp only [Ir.FExpr.toWgsl, Wgsl.Expr.noConstArith, a.toWgsl_noConstArith h]
  | .sqrt a, h | .trunc a, h | .floor a, h => by
    simp only [Ir.FExpr.checked, Bool.and_eq_true] at h
    simp only [Ir.FExpr.toWgsl, Wgsl.Expr.noConstArith, a.hasVar_toWgsl h.1,
      a.toWgsl_noConstArith h.2, Bool.and_self]
  | .ofBits w, _ => by
    simp only [Ir.FExpr.toWgsl, Wgsl.Expr.noConstArith, (w.hasVar_noConstArith_toWgsl).2]
  | .selectLt a b t f, h => by
    simp only [Ir.FExpr.checked, Bool.and_eq_true] at h
    simp only [Ir.FExpr.toWgsl, Wgsl.Expr.noConstArith, a.toWgsl_noConstArith h.1.1.1.2,
      b.toWgsl_noConstArith h.1.1.2, t.toWgsl_noConstArith h.1.2, f.toWgsl_noConstArith h.2,
      Bool.and_self]

/-- In the WGSL AST lowered from a checked `f32` program, no `+`, `-`, `*`, `/`, `sqrt`,
`trunc` or `floor` is a const-expression: each, in the statements, the declarations and the result, has an operand
that reads a variable, so each `f32` operation is evaluated at run time in `f32`, and each
`u32` `+` and `*` wraps at run time. -/
theorem Ir.F32Program.toWgsl_noConstArith (name : String) (p : Ir.F32Program)
    (h : p.checked = true) : (p.toWgsl name).noConstArith = true := by
  simp only [Wgsl.F32FnDef.noConstArith, Ir.F32Program.toWgsl, Bool.and_eq_true,
    List.all_eq_true, List.mem_map]
  refine ⟨⟨Ir.stmtsToWgsl_noConstArith _ (Ir.F32Program.checked_body h), ?_⟩,
    p.result.toWgsl_noConstArith (Ir.F32Program.checked_result h)⟩
  · rintro _ ⟨⟨n, e⟩, hd, rfl⟩
    exact e.toWgsl_noConstArith (Ir.F32Program.checked_decls h _ hd)

/-- The checked lowering: refuses a function name that is not `Target.validName`
(`Target.checkName`), and a program that is not `Ir.F32Program.checked`. -/
def Ir.F32Program.toWgsl? (name : String) (p : Ir.F32Program) : Except String Wgsl.F32FnDef :=
  Target.checkName name <|
    if p.checked then .ok (p.toWgsl name)
    else .error Ir.F32Program.uncheckedMessage

/-- What `toWgsl?` emits has a `Target.validName` function name. -/
theorem Ir.F32Program.toWgsl?_validName {name : String} {p} {f}
    (h : Ir.F32Program.toWgsl? name p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold Ir.F32Program.toWgsl? at h; exact h)

/-- Whenever the checked lowering succeeds, the WGSL AST returns what the IR program
returns, over every binary32 interface and on every list of arguments. -/
theorem Ir.F32Program.toWgsl?_eval {F : Type} (ops : Binary32Ops F) (name : String)
    (p : Ir.F32Program) (f : Wgsl.F32FnDef) (hf : p.toWgsl? name = .ok f)
    (args : List (BitVec 32 ⊕ F)) : f.evalF32 ops args = p.evalWith ops args := by
  unfold Ir.F32Program.toWgsl? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toWgsl_evalF32 ops name h args
  · cases hf

/-- Whenever the checked lowering succeeds, no `+`, `-`, `*` or `/` of the WGSL AST is a
const-expression. -/
theorem Ir.F32Program.toWgsl?_noConstArith (name : String) (p : Ir.F32Program)
    (f : Wgsl.F32FnDef) (hf : p.toWgsl? name = .ok f) : f.noConstArith = true := by
  unfold Ir.F32Program.toWgsl? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toWgsl_noConstArith name h
  · cases hf

/-- The checked lowering succeeds exactly on checked programs with a `Target.validName`
function name. -/
theorem Ir.F32Program.toWgsl?_ok_iff (name : String) (p : Ir.F32Program) :
    (∃ f, p.toWgsl? name = .ok f) ↔ p.checked = true ∧ Target.validName name = true := by
  unfold Ir.F32Program.toWgsl?
  rw [Target.exists_checkName_ok, and_comm]
  refine and_congr_left fun _ => ?_
  constructor
  · intro ⟨f, hf⟩
    split at hf
    · assumption
    · cases hf
  · intro h
    rw [if_pos h]
    exact ⟨_, rfl⟩

-- The tree of the Rust lowering.
#guard (Ir.FExpr.pow "x" 4).toWgsl.print = "((x) * (x)) * ((x) * (x))"
-- Negation: `--` is never printed.
#guard (Ir.FExpr.neg (.neg (.var "x"))).toWgsl.print = "-(-x)"
#guard (Ir.FExpr.sqrt (.neg (.var "x"))).toWgsl.print = "sqrt(-x)"
#guard (Ir.FExpr.sub (.var "a") (.neg (.var "b"))).toWgsl.print = "(a) - (-b)"
#guard (Ir.FExpr.mul (.var "x") (.neg (.lit 15 1))).toWgsl.print = "(x) * (-1.5)"
#guard (Ir.FExpr.neg (.add (.var "a") (.var "b"))).toWgsl.print = "-((a) + (b))"
-- The exponent field (`exponentField`) prints as `f32((bitcast<u32>(x) >> 23u) & 255u)`; the
-- program's lowering has the IR's value (`E - 127` of `0.75` is `-1`; `+∞` has none).
#guard ((Ir.F32Program.mk [("x", .f32)] [] [] (.sub (.exponentField "x") (.lit 127 0))).toWgsl "f").print =
  "fn f(x: f32) -> f32 {\n    return (f32((bitcast<u32>(x) >> 23u) & 255u)) - (127.);\n}"
#guard ((Ir.F32Program.mk [("x", .f32)] [] [] (.sub (.exponentField "x") (.lit 127 0))).toWgsl "f").evalF32
  Binary32.rne [.inr 0x3F400000] = some 0xBF800000
#guard ((Ir.F32Program.mk [("x", .f32)] [] [] (.sub (.exponentField "x") (.lit 127 0))).toWgsl "f").evalF32
  Binary32.rne [.inr 0x7F800000] = none
#guard (Ir.Expr.sub (.var "a") (.lit 1)).toWgsl.print = "a - 1u"
#guard ((Ir.Program.mk ["a", "b"] [] (.sub (.var "a") (.var "b"))).toWgsl "f").eval [3, 5] =
  some 0xFFFFFFFE
#guard (Ir.FExpr.pow "x" 4).toWgsl =
  (Ir.FExpr.mul (.mul (.var "x") (.var "x")) (.mul (.var "x") (.var "x"))).toWgsl
#guard (Ir.FExpr.pow "x" 5).toWgsl.print = "(((x) * (x)) * ((x) * (x))) * (x)"

-- `min`, `max` and `clamp` print as the `select` on `<` that defines them, not as the built-in
-- `min`, `max` or `clamp`.
#guard (Ir.FExpr.min (.var "x") (.lit 0 0)).toWgsl.print = "select(x, 0., (0.) < (x))"
#guard (Ir.FExpr.max (.var "x") (.lit 0 0)).toWgsl.print = "select(x, 0., (x) < (0.))"
#guard (Ir.FExpr.clamp (.var "x") (.lit 0 0) (.lit 1 0)).toWgsl.print =
  "select(select(x, 0., (x) < (0.)), 1., (1.) < (x))"

-- A state update in place whose body is a loop (`Ir.ArrayProgram.toWgslInPlace_run`).
#guard ((Ir.ArrayProgram.mk ["a", "b"] [.decl "x" (.var "a"), .decl "y" (.var "b"),
  .loop "i" 3 [.assign "x" (.add (.var "x") (.var "y")), .assign "y" (.xor (.var "y") (.var "i"))]]
  [.var "x", .var "y"]).toWgslInPlace "f" "state").run [1, 2] = some [8, 1]
#guard ((Ir.ArrayProgram.mk ["a", "b"] [.decl "x" (.var "a"), .decl "y" (.var "b"),
  .loop "i" 3 [.assign "x" (.add (.var "x") (.var "y")), .assign "y" (.xor (.var "y") (.var "i"))]]
  [.var "x", .var "y"]).toWgslInPlace "f" "state").print =
  "fn f(state: ptr<function, array<u32, 2>>) {\n    let a = (*state)[0u];\n    let b = (*state)[1u];\n" ++
  "    var x = a;\n    var y = b;\n    for (var i = 0u; i < 3u; i++) {\n        x = x + y;\n        y = y ^ i;\n" ++
  "    }\n    *state = array<u32, 2>(x, y);\n}"

-- Named temporaries, which no later statement assigns, print as `let`; `s`, which the loop
-- assigns, as `var`. The value is the IR's (`Ir.Program.toWgsl_eval`).
#guard ((Ir.Program.mk ["a", "b"] [.decl "t" (.xor (.var "a") (.var "b")), .decl "s" (.var "t"),
  .loop "i" 2 [.decl "u" (.add (.var "s") (.var "i")), .assign "s" (.xor (.var "u") (.var "t"))]]
  (.var "s")).toWgsl "f").print =
  "fn f(a: u32, b: u32) -> u32 {\n    let t = a ^ b;\n    var s = t;\n" ++
  "    for (var i = 0u; i < 2u; i++) {\n        let u = s + i;\n        s = u ^ t;\n    }\n" ++
  "    return s;\n}"
#guard ((Ir.Program.mk ["a", "b"] [.decl "t" (.xor (.var "a") (.var "b")), .decl "s" (.var "t"),
  .loop "i" 2 [.decl "u" (.add (.var "s") (.var "i")), .assign "s" (.xor (.var "u") (.var "t"))]]
  (.var "s")).toWgsl "f").eval [5, 3] = some 7

-- A second declaration of `x` in the same scope: the IR gives a value, but naga rejects the
-- printed text as a redefinition, so the check rejects the program (`Ir.Program.checked`).
-- scripts/check-generated.sh self-test validates this text (fixture_redef.wesl), and the same
-- with the second `x` renamed.
#guard (Ir.Program.mk ["a"] [.decl "x" (.var "a"), .decl "x" (.xor (.var "x") (.lit 1)),
  .assign "x" (.xor (.var "x") (.var "a"))] (.var "x")).checked = false
#guard ((Ir.Program.mk ["a"] [.decl "x" (.var "a"), .decl "x" (.xor (.var "x") (.lit 1)),
  .assign "x" (.xor (.var "x") (.var "a"))] (.var "x")).toWgsl "f").print =
  "fn f(a: u32) -> u32 {\n    let x = a;\n    var x = x ^ 1u;\n    x = x ^ a;\n    return x;\n}"


-- `&` and `|` print as themselves, the complement as `^` with all ones; every operand that is a
-- binary operation is parenthesized, which WGSL requires when `&`, `|` and `^` are mixed.
#guard ((Ir.Program.mk ["a", "b"] []
  (.or (.and (.var "a") (.var "b")) (.not (.or (.var "a") (.lit 255))))).toWgsl "f").print =
  "fn f(a: u32, b: u32) -> u32 {\n    return (a & b) | ((a | 255u) ^ 4294967295u);\n}"
#guard ((Ir.Program.mk ["a", "b"] []
  (.or (.and (.var "a") (.var "b")) (.not (.or (.var "a") (.lit 255))))).toWgsl "f").eval
  [0xF0F0F0F0, 0x0FF00FF0] = some 0x0FFF0FF0


/-! ## Refused function names

The function name is printed verbatim, so the checked lowerings refuse a name that is not
`Target.validName` (`Target.checkName`), before they check the program. Each `example` below
is checked by the kernel, on a program that the lowering accepts with a valid name: a name
that would end the function and start another, the empty name, two keywords and a name with
upper case letters are refused with `Target.invalidNameMessage`, and with a valid name the
checked lowering returns the unchecked one. -/

namespace NameTest

/-- `x + 8`. -/
private def incr8 : Ir.Program := ⟨["x"], [], .add (.var "x") (.lit 8)⟩
/-- `[x + 8, y]`. -/
private def pair : Ir.ArrayProgram := ⟨["x", "y"], [], [.add (.var "x") (.lit 8), .var "y"]⟩
/-- `x + 3.0` in `f32`. -/
private def addThree : Ir.F32Program := ⟨[("x", .f32)], [], [], .add (.var "x") (.lit 3 0)⟩

example : ["f(x: u32) -> u32 { 0 }\npub fn g", "", "fn", "loop", "CamelCase"].all (fun n =>
    (match incr8.toWgsl? n with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false) &&
    (match pair.toWgsl? n with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false) &&
    (match pair.toWgslInPlace? n "state" with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false) &&
    (match addThree.toWgsl? n with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false)) = true := by
  decide +kernel
example : incr8.toWgsl? "inc" = .ok (incr8.toWgsl "inc") := rfl
example : pair.toWgsl? "inc" = .ok (pair.toWgsl "inc") := rfl
example : pair.toWgslInPlace? "inc" "state" = .ok (pair.toWgslInPlace "inc" "state") := rfl
example : addThree.toWgsl? "inc" = .ok (addThree.toWgsl "inc") := rfl

end NameTest

end Evidentc
