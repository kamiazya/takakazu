import Evidentc.Ir.Let
import Evidentc.Target.Rust

/-!
# Lowering the straight-line IR to the Rust AST

A program becomes one Rust function (`Evidentc.Rust.U32FnDef`):

```
pub fn NAME(p1: u32, p2: u32) -> u32 {
    let t = e;       -- Ir.Stmt.decl that no later statement of its block assigns
    let mut v = e;   -- any other Ir.Stmt.decl
    v = e;           -- Ir.Stmt.assign
    for i in 0..Nu32 {   -- Ir.Stmt.loop
        ...
    }
    result
}
```

`^`, `&`, `|`, `<<`, `>>`, `/` and `%` map to the same Rust operator (a shift by an
expression `b` to `a << b` and `a >> b`), the complement `not a` to
`a ^ 4294967295u32` (`Ir.not_eq_xor_allOnes`), `+` and `*` to the method calls
`a.wrapping_add(b)`, `a.wrapping_sub(b)` and `a.wrapping_mul(b)`, a rotation to `a.rotate_left(k)`, a literal
to its value, and a shift or rotation amount `k` to the integer literal `k`; `select op a b
t f` maps to the `if` expression `if a op b { t } else { f }`, and `loop i n body` to
`for i in 0..nu32 { body }`, whose range of `u32` yields the counter's values `0` to `n - 1`
and whose body is a block, so its `let` bindings are dropped after each iteration as in the
IR. The checked lowering
requires the left operand of `+`, `*` and a rotation to read a variable, so the receiver of
every method call has type `u32`, the divisor of every `/` and `%` to be non-zero
(`Ir.Expr.nonZero`), so no `/` or `%` panics, and the amount of every shift by an expression
to be below `32` (`Ir.Expr.below32`), so no such shift panics in a debug build or is masked in
a release build (see `Ir.Expr.checked`).

A declaration is printed as the immutable binding `let` when no later statement of its block
assigns it (`Ir.assigned`, `Ir.stmtsToRust`), so that rustc's `unused_mut` lint has nothing to
report; `Ir.Stmt.toRust` on a single statement prints `let mut`. The binding then differs from
the IR's only in mutability, which no statement uses (`Evidentc.Ir.Let`, `Ir.execLet_rel`):
`Ir.execStmts_stmtsToRust` runs the block as `Ir.execLet`, and `Ir.execStmts_stmtsToRust_eval`
gives every expression the IR's value after it.

`Ir.Program.toRust_eval` proves that, for every checked program and every list of
arguments, the Rust AST returns what the IR program returns (both `none` included).
`Ir.Program.toRust?` is the checked lowering the generator uses; `toRust?_eval` is the
same statement for its output, and `toRust?_ok_iff` says when it succeeds.

## Several result words

An `Ir.ArrayProgram` becomes a function that returns an array (`Evidentc.Rust.ArrayFnDef`):

```
pub fn NAME(p1: u32, p2: u32) -> [u32; N] {
    let mut v = e;
    [r1, ..., rN]
}
```

or, when its parameters and results are the words of a state, a function that updates the
state in place (`Evidentc.Rust.InPlaceFnDef`):

```
pub fn NAME(state: &mut [u32; N]) {
    let p1 = state[0];
    let p2 = state[1];
    let mut v = e;
    *state = [r1, ..., rN];
}
```

`Ir.ArrayProgram.toRust_eval` proves that, for every checked program and every list of
arguments, the Rust AST returns the words the IR program returns.
`Ir.ArrayProgram.toRustInPlace_run` proves that, for every program that passes
`Ir.ArrayProgram.inPlaceChecked` and every array, the in-place function leaves in the array
the words the IR program returns on the words of the array: for a state-update program, the
stored state is the next state. `toRust?`, `toRustInPlace?` and their `_eval`, `_run` and
`_ok_iff` theorems are the checked lowerings.

## `f32`

An `Ir.F32Program` becomes `pub fn NAME(p1: T1, ...) -> f32 { ...; result }`
(`Evidentc.Rust.F32FnDef`) with the same statements, followed by one immutable binding
`let x: f32 = e;` per `f32` declaration, in order (`let`, not `let mut`, since an `f32`
declaration is never assigned, so rustc's `unused_mut` lint has nothing to report). `+`, `-`, `*` and `/` map to the same
Rust operator with each operand parenthesized, as in `(a) * (b)`, so the evaluation order of
the IR is visible in the text; a literal maps to a decimal literal such as `1000.0`, the
conversion of a `u32` expression `e` to `e as f32`, and a power `x ^ n` to its product tree
written out with `*`, as in `((x) * (x)) * ((x) * (x))` for `n = 4`: the lowering of a power
is the lowering of `Ir.FExpr.powTree x n` (`Ir.FExpr.toRust_pow`). The tree fixes the products
and their order; Rust's `f32::powi`, whose precision the standard library leaves unspecified
and whose bits can depend on the build profile, is not used.

`Ir.F32Program.toRust_evalF32` proves that, for every checked program, every binary32
interface `ops` and every list of arguments, the Rust AST returns what the IR program
returns over `ops`; `Ir.F32Program.toRust_eval` is the case `ops = Binary32.rne`, the IR's
semantics. `Ir.F32Program.toRust?`, `toRust?_eval` and `toRust?_ok_iff` are the checked
lowering and its theorems.
-/

namespace Evidentc

def Ir.CmpOp.toRust : Ir.CmpOp → Rust.CmpOp
  | .eq => .eq
  | .lt => .lt

theorem Ir.CmpOp.apply_toRust (op : Ir.CmpOp) (x y : BitVec 32) :
    op.toRust.apply x y = op.apply x y := by
  cases op <;> rfl

def Ir.Expr.toRust : Ir.Expr → Rust.Expr
  | .var n => .var n
  | .lit v => .lit v.toNat
  | .xor a b => .bin .xor a.toRust b.toRust
  | .and a b => .bin .and a.toRust b.toRust
  | .or a b => .bin .or a.toRust b.toRust
  | .not a => .bin .xor a.toRust (.lit 0xFFFFFFFF)
  | .shl a k => .bin .shl a.toRust (.lit k)
  | .shr a k => .bin .shr a.toRust (.lit k)
  | .add a b => .method .wrappingAdd a.toRust b.toRust
  | .sub a b => .method .wrappingSub a.toRust b.toRust
  | .mul a b => .method .wrappingMul a.toRust b.toRust
  | .rotl a k => .method .rotateLeft a.toRust (.lit k)
  | .rem a b => .bin .rem a.toRust b.toRust
  | .div a b => .bin .div a.toRust b.toRust
  | .shlBy a b => .bin .shl a.toRust b.toRust
  | .shrBy a b => .bin .shr a.toRust b.toRust
  | .select op a b t f => .ifElse op.toRust a.toRust b.toRust t.toRust f.toRust

mutual
/-- A statement on its own: a declaration as `let mut`. In a block, `Ir.stmtsToRust` prints
a declaration that no later statement of the block assigns as `let`. -/
def Ir.Stmt.toRust : Ir.Stmt → Rust.Stmt
  | .decl n e => .letMut n e.toRust
  | .assign n e => .assign n e.toRust
  | .loop i n body => .forRange i n (Ir.stmtsToRust body)

/-- `Ir.Stmt.toRust` of every statement of a block, except that a declaration of `n` that no
later statement of the block assigns (`Ir.assigned`) becomes `let n = e;`. -/
def Ir.stmtsToRust : List Ir.Stmt → List Rust.Stmt
  | [] => []
  | .decl n e :: ss =>
    (if Ir.assigned n ss then .letMut n e.toRust else .letImm n e.toRust) :: Ir.stmtsToRust ss
  | .assign n e :: ss => (Ir.Stmt.assign n e).toRust :: Ir.stmtsToRust ss
  | .loop i c body :: ss => (Ir.Stmt.loop i c body).toRust :: Ir.stmtsToRust ss
end

/-- Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `toRust?`. -/
def Ir.Program.toRust (name : String) (p : Ir.Program) : Rust.U32FnDef where
  name := name
  params := p.params
  body := Ir.stmtsToRust p.body
  result := p.result.toRust

theorem Ir.lookup_toRust (env : Rust.Env) (n : String) :
    Rust.Env.lookup env n = Ir.Env.lookup env n := by
  induction env with
  | nil => rfl
  | cons b env ih =>
    obtain ⟨m, mu, v⟩ := b
    simp only [Rust.Env.lookup, Ir.Env.lookup, ih]

theorem Ir.set_toRust (env : Rust.Env) (n : String) (w : BitVec 32) :
    Rust.Env.set env n w = Ir.Env.set env n w := by
  induction env with
  | nil => rfl
  | cons b env ih =>
    obtain ⟨m, mu, v⟩ := b
    simp only [Rust.Env.set, Ir.Env.set, ih]

theorem Ir.Expr.hasVar_toRust : ∀ e : Ir.Expr, e.toRust.hasVar = e.hasVar
  | .var _ | .lit _ => rfl
  | .xor a b | .and a b | .or a b | .add a b | .sub a b | .mul a b | .rem a b | .div a b | .shlBy a b
  | .shrBy a b => by
    simp only [Ir.Expr.toRust, Rust.Expr.hasVar, Ir.Expr.hasVar, a.hasVar_toRust, b.hasVar_toRust]
  | .select _ _ _ t f => by
    simp only [Ir.Expr.toRust, Rust.Expr.hasVar, Ir.Expr.hasVar, t.hasVar_toRust, f.hasVar_toRust]
  | .not a | .shl a _ | .shr a _ | .rotl a _ => by
    simp only [Ir.Expr.toRust, Rust.Expr.hasVar, Ir.Expr.hasVar, a.hasVar_toRust, Bool.or_false]

theorem Ir.Expr.toRust_eval (env : Ir.Env) :
    ∀ e : Ir.Expr, e.checked = true → Rust.Expr.eval env e.toRust = Ir.Expr.eval env e
  | .var n, _ => by
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, Ir.lookup_toRust]
  | .lit v, _ => by
    simp [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, v.isLt]
  | .xor a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, a.toRust_eval env h.1,
      b.toRust_eval env h.2, Rust.BinOp.apply]
    rfl
  | .and a b, h | .or a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, a.toRust_eval env h.1,
      b.toRust_eval env h.2, Rust.BinOp.apply]
    rfl
  | .not a, h => by
    simp only [Ir.Expr.checked] at h
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, a.toRust_eval env h,
      Rust.BinOp.apply, Ir.not_eq_xor_allOnes]
    rfl
  | .shl a k, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk : k < 2 ^ 32 := Nat.lt_trans h.1.1 (by decide)
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, a.toRust_eval env h.2, hk,
      if_true, Rust.BinOp.apply]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      show (if (BitVec.ofNat 32 k).toNat < 32 then some (x <<< (BitVec.ofNat 32 k).toNat)
        else none) = some (x <<< k)
      rw [Ir.shiftAmount k h.1.1, if_pos h.1.1]
  | .shr a k, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk : k < 2 ^ 32 := Nat.lt_trans h.1.1 (by decide)
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, a.toRust_eval env h.2, hk,
      if_true, Rust.BinOp.apply]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      show (if (BitVec.ofNat 32 k).toNat < 32 then some (x >>> (BitVec.ofNat 32 k).toNat)
        else none) = some (x >>> k)
      rw [Ir.shiftAmount k h.1.1, if_pos h.1.1]
  | .add a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, a.hasVar_toRust, h.1.1, if_true,
      a.toRust_eval env h.1.2, b.toRust_eval env h.2, Rust.Method.apply]
    rfl
  | .sub a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, a.hasVar_toRust, h.1.1, if_true,
      a.toRust_eval env h.1.2, b.toRust_eval env h.2, Rust.Method.apply]
    rfl
  | .mul a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, a.hasVar_toRust, h.1.1, if_true,
      a.toRust_eval env h.1.2, b.toRust_eval env h.2, Rust.Method.apply]
    rfl
  | .rotl a k, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk : k < 2 ^ 32 := Nat.lt_trans h.1.1.2 (by decide)
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, a.hasVar_toRust, h.1.2, if_true,
      a.toRust_eval env h.2, hk]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      show (if (BitVec.ofNat 32 k).toNat < 32 then some (x.rotateLeft (BitVec.ofNat 32 k).toNat)
        else none) = some (x.rotateLeft k)
      rw [Ir.shiftAmount k h.1.1.2, if_pos h.1.1.2]
  | .rem a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, a.toRust_eval env h.1.2,
      b.toRust_eval env h.2]
    cases ha : Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      cases hb : Ir.Expr.eval env b with
      | none => rfl
      | some y =>
        have hy : y ≠ 0 := Ir.Expr.nonZero_eval env b y h.1.1 hb
        simp only [Rust.BinOp.apply, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rw [if_neg hy]
  | .div a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, a.toRust_eval env h.1.2,
      b.toRust_eval env h.2]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      cases hb : Ir.Expr.eval env b with
      | none => rfl
      | some y =>
        have hy : y ≠ 0 := Ir.Expr.nonZero_eval env b y h.1.1.1 hb
        simp only [Rust.BinOp.apply, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rw [if_neg hy]
  | .shlBy a b, h | .shrBy a b, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, a.toRust_eval env h.1.2,
      b.toRust_eval env h.2]
    cases Ir.Expr.eval env a with
    | none => rfl
    | some x =>
      cases hb : Ir.Expr.eval env b with
      | none => rfl
      | some y =>
        have hy : y.toNat < 32 := Ir.Expr.below32_eval env b y h.1.1.1 hb
        simp only [Rust.BinOp.apply, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rw [if_pos hy]
  | .select op a b t f, h => by
    simp only [Ir.Expr.checked, Bool.and_eq_true] at h
    simp only [Ir.Expr.toRust, Rust.Expr.eval, Ir.Expr.eval, a.toRust_eval env h.1.1.1.1,
      b.toRust_eval env h.1.1.1.2, t.toRust_eval env h.1.1.2, f.toRust_eval env h.1.2,
      Ir.CmpOp.apply_toRust]

mutual
/-- A checked statement runs in Rust as in the IR. For a loop, both run the same iterations
(`Evidentc.forRange`), with the counter bound to the same value and the same bindings dropped
after each (`Evidentc.dropScope`); the count is below `2^32`, so `Rust.Stmt.exec` gives the loop
a value. The body's declarations that are printed as `let` bind immutably, which changes no
value and is dropped with them (`Ir.execLet_dropScope`). -/
theorem Ir.Stmt.toRust_exec : ∀ (s : Ir.Stmt), s.checked = true → ∀ env : Ir.Env,
    Rust.Stmt.exec env s.toRust = Ir.Stmt.exec env s
  | .decl n e, h, env => by
    simp only [Ir.Stmt.toRust, Rust.Stmt.exec, Ir.Stmt.exec, e.toRust_eval env h]
  | .assign n e, h, env => by
    simp only [Ir.Stmt.toRust, Rust.Stmt.exec, Ir.Stmt.exec, e.toRust_eval env h,
      Ir.lookup_toRust, Ir.set_toRust]
  | .loop i n body, h, env => by
    simp only [Ir.Stmt.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := Ir.execStmts_stmtsToRust body h.2
    simp only [Ir.Stmt.toRust, Rust.Stmt.exec, Ir.Stmt.exec, if_pos h.1.1, ih, Ir.execLet_dropScope]

/-- Checked statements, printed as a block (`Ir.stmtsToRust`), run in Rust as `Ir.execLet`
runs them: a declaration printed as `let` binds immutably. -/
theorem Ir.execStmts_stmtsToRust : ∀ (ss : List Ir.Stmt), Ir.stmtsChecked ss = true →
    ∀ env : Ir.Env, Rust.execStmts env (Ir.stmtsToRust ss) = Ir.execLet env ss
  | [], _, _ => rfl
  | .decl n e :: ss, h, env => by
    simp only [Ir.stmtsChecked, Ir.Stmt.checked, Bool.and_eq_true] at h
    have ih := Ir.execStmts_stmtsToRust ss h.2
    cases ha : Ir.assigned n ss <;>
      simp only [Ir.stmtsToRust, ha, Rust.execStmts, Rust.Stmt.exec, Ir.execLet, e.toRust_eval env h.1,
        if_true, if_false, Bool.false_eq_true, ih] <;>
      cases Ir.Expr.eval env e <;> rfl
  | .assign n e :: ss, h, env | .loop n _ e :: ss, h, env => by
    simp only [Ir.stmtsChecked, Bool.and_eq_true] at h
    simp only [Ir.stmtsToRust, Rust.execStmts, Ir.execLet, Ir.Stmt.toRust_exec _ h.1 env]
    cases Ir.Stmt.exec env _ with
    | none => rfl
    | some env' => exact Ir.execStmts_stmtsToRust ss h.2 env'
end

/-- Checked statements, each printed on its own (`Ir.Stmt.toRust`, declarations as
`let mut`), run in Rust as in the IR, on every environment. -/
theorem Ir.execStmts_toRust : ∀ (ss : List Ir.Stmt), Ir.stmtsChecked ss = true → ∀ env : Ir.Env,
    Rust.execStmts env (ss.map Ir.Stmt.toRust) = Ir.execStmts env ss
  | [], _, _ => rfl
  | s :: ss, h, env => by
    simp only [Ir.stmtsChecked, Bool.and_eq_true] at h
    simp only [List.map_cons, Rust.execStmts, Ir.execStmts, Ir.Stmt.toRust_exec s h.1 env]
    cases Ir.Stmt.exec env s with
    | none => rfl
    | some env' => exact Ir.execStmts_toRust ss h.2 env'

/-- The lowered block runs in Rust as the IR runs it, up to the mutability of the bindings
that `let` makes: an expression has the same value after both. -/
theorem Ir.execStmts_stmtsToRust_eval (ss : List Ir.Stmt) (h : Ir.stmtsChecked ss = true)
    (env : Ir.Env) (x : Ir.Expr) (hx : x.checked = true) :
    (Rust.execStmts env (Ir.stmtsToRust ss)).bind (Rust.Expr.eval · x.toRust) =
      (Ir.execStmts env ss).bind (Ir.Expr.eval · x) := by
  rw [Ir.execStmts_stmtsToRust ss h env, ← Ir.execLet_bind_eval]
  congr 1
  funext r
  exact x.toRust_eval r hx

/-- For every checked program and every list of arguments, the Rust AST returns what the
IR program returns. -/
theorem Ir.Program.toRust_eval (name : String) (p : Ir.Program) (h : p.checked = true)
    (args : List (BitVec 32)) : (p.toRust name).eval args = p.eval args := by
  have h := Ir.Program.checked_parts h
  simp only [Rust.U32FnDef.eval, Ir.Program.eval, Ir.Program.toRust]
  by_cases hc : p.params.Nodup ∧ args.length = p.params.length
  · simp only [hc, and_self, ↓reduceIte]; exact Ir.execStmts_stmtsToRust_eval p.body h.1 _ p.result h.2
  · simp only [hc, ↓reduceIte]

/-- The checked lowering: refuses a function name that is not `Target.validName`
(`Target.checkName`), and a program that is not `Ir.Program.checked`: one with a
shift of 32 or more, a rotation by 0 or by 32 or more, or a shift, rotation, `+` or `*`
whose left operand reads no variable. -/
def Ir.Program.toRust? (name : String) (p : Ir.Program) : Except String Rust.U32FnDef :=
  Target.checkName name <|
    if p.checked then .ok (p.toRust name)
    else .error Ir.Program.uncheckedMessage

/-- What `toRust?` emits has a `Target.validName` function name. -/
theorem Ir.Program.toRust?_validName {name : String} {p} {f}
    (h : Ir.Program.toRust? name p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold Ir.Program.toRust? at h; exact h)

/-- Whenever the checked lowering succeeds, the Rust AST returns what the IR program
returns, on every list of arguments. -/
theorem Ir.Program.toRust?_eval (name : String) (p : Ir.Program) (f : Rust.U32FnDef)
    (hf : p.toRust? name = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args := by
  unfold Ir.Program.toRust? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toRust_eval name h args
  · cases hf

/-- The checked lowering succeeds exactly on checked programs with a `Target.validName`
function name. -/
theorem Ir.Program.toRust?_ok_iff (name : String) (p : Ir.Program) :
    (∃ f, p.toRust? name = .ok f) ↔ p.checked = true ∧ Target.validName name = true := by
  unfold Ir.Program.toRust?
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

/-- An `Ir.ArrayProgram` as a Rust function that returns `[u32; N]`.
Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `toRust?`. -/
def Ir.ArrayProgram.toRust (name : String) (p : Ir.ArrayProgram) : Rust.ArrayFnDef where
  name := name
  params := p.params
  body := Ir.stmtsToRust p.body
  results := p.results.map Ir.Expr.toRust

/-- An `Ir.ArrayProgram` as a Rust function that updates the array `state: &mut [u32; N]` in
place: the parameters are bound to the words of the array, and the results are stored back.
Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `toRustInPlace?`. -/
def Ir.ArrayProgram.toRustInPlace (name state : String) (p : Ir.ArrayProgram) :
    Rust.InPlaceFnDef where
  name := name
  state := state
  loads := p.params
  body := Ir.stmtsToRust p.body
  results := p.results.map Ir.Expr.toRust

theorem Ir.mapM_toRust (env : Ir.Env) :
    ∀ es : List Ir.Expr, (∀ e ∈ es, e.checked = true) →
      (es.map Ir.Expr.toRust).mapM (Rust.Expr.eval env) = es.mapM (Ir.Expr.eval env)
  | [], _ => rfl
  | e :: es, h => by
    simp only [List.map_cons, List.mapM_cons, e.toRust_eval env (h e (List.mem_cons_self ..)),
      Ir.mapM_toRust env es (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]

/-- `Ir.execStmts_stmtsToRust_eval` for a list of expressions. -/
theorem Ir.execStmts_stmtsToRust_mapM (ss : List Ir.Stmt) (h : Ir.stmtsChecked ss = true)
    (env : Ir.Env) (xs : List Ir.Expr) (hx : ∀ x ∈ xs, x.checked = true) :
    (Rust.execStmts env (Ir.stmtsToRust ss)).bind (fun r => (xs.map Ir.Expr.toRust).mapM (·.eval r)) =
      (Ir.execStmts env ss).bind (fun r => xs.mapM (·.eval r)) := by
  rw [Ir.execStmts_stmtsToRust ss h env, ← Ir.execLet_bind_mapM]
  congr 1
  funext r
  exact Ir.mapM_toRust r xs hx

mutual
theorem Ir.Stmt.declNames_toRust : ∀ s : Ir.Stmt, Rust.Stmt.declNames s.toRust = Ir.Stmt.declNames s
  | .decl _ _ | .assign _ _ => rfl
  | .loop i _ body => by
    simp only [Ir.Stmt.toRust, Rust.Stmt.declNames, Ir.Stmt.declNames, Ir.declNames_stmtsToRust body]

/-- The lowered block declares the names that the IR block declares, with `let mut` or `let`. -/
theorem Ir.declNames_stmtsToRust : ∀ ss : List Ir.Stmt,
    Rust.declNames (Ir.stmtsToRust ss) = Ir.declNames ss
  | [] => rfl
  | .decl n _ :: ss => by
    rw [Ir.stmtsToRust, Ir.declNames, ← Ir.declNames_stmtsToRust ss]
    split <;> rfl
  | .assign _ _ :: ss => by
    simp only [Ir.stmtsToRust, Ir.Stmt.toRust, Rust.declNames, Ir.declNames,
      Ir.declNames_stmtsToRust ss]
  | .loop i c body :: ss => by
    rw [Ir.stmtsToRust, Ir.declNames]
    show Rust.Stmt.declNames (Ir.Stmt.toRust (.loop i c body)) ++ _ = _
    rw [Ir.Stmt.declNames_toRust, Ir.declNames_stmtsToRust ss]
end

theorem Ir.declNames_toRust : ∀ ss : List Ir.Stmt,
    Rust.declNames (ss.map Ir.Stmt.toRust) = Ir.declNames ss
  | [] => rfl
  | .decl _ _ :: ss | .assign _ _ :: ss => by
    simp only [List.map_cons, Ir.Stmt.toRust, Rust.declNames, Ir.declNames, Ir.declNames_toRust ss]
  | .loop i c body :: ss => by
    rw [List.map_cons, Ir.declNames]
    show Rust.Stmt.declNames (Ir.Stmt.toRust (.loop i c body)) ++ _ = _
    rw [Ir.Stmt.declNames_toRust, Ir.declNames_toRust ss]

/-- For every checked program and every list of arguments, the Rust AST returns the words
the IR program returns. -/
theorem Ir.ArrayProgram.toRust_eval (name : String) (p : Ir.ArrayProgram) (h : p.checked = true)
    (args : List (BitVec 32)) : (p.toRust name).eval args = p.eval args := by
  obtain ⟨hb, hr, -⟩ := Ir.ArrayProgram.checked_parts h
  simp only [Rust.ArrayFnDef.eval, Ir.ArrayProgram.eval, Ir.ArrayProgram.toRust]
  by_cases hc : p.params.Nodup ∧ args.length = p.params.length
  · simp only [hc, and_self, ↓reduceIte]; exact Ir.execStmts_stmtsToRust_mapM p.body hb _ p.results hr
  · simp only [hc, ↓reduceIte]

/-- The checked lowering: refuses a function name that is not `Target.validName`
(`Target.checkName`), and a program that is not `Ir.ArrayProgram.checked`. -/
def Ir.ArrayProgram.toRust? (name : String) (p : Ir.ArrayProgram) : Except String Rust.ArrayFnDef :=
  Target.checkName name <|
    if p.checked then .ok (p.toRust name)
    else .error Ir.ArrayProgram.uncheckedMessage

/-- What `toRust?` emits has a `Target.validName` function name. -/
theorem Ir.ArrayProgram.toRust?_validName {name : String} {p} {f}
    (h : Ir.ArrayProgram.toRust? name p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold Ir.ArrayProgram.toRust? at h; exact h)

/-- Whenever the checked lowering succeeds, the Rust AST returns the words the IR program
returns, on every list of arguments. -/
theorem Ir.ArrayProgram.toRust?_eval (name : String) (p : Ir.ArrayProgram) (f : Rust.ArrayFnDef)
    (hf : p.toRust? name = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args := by
  unfold Ir.ArrayProgram.toRust? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toRust_eval name h args
  · cases hf

/-- The checked lowering succeeds exactly on checked programs with a `Target.validName`
function name. -/
theorem Ir.ArrayProgram.toRust?_ok_iff (name : String) (p : Ir.ArrayProgram) :
    (∃ f, p.toRust? name = .ok f) ↔ p.checked = true ∧ Target.validName name = true := by
  unfold Ir.ArrayProgram.toRust?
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

/-- For every program that passes the in-place check and every array `s`, the Rust
function that updates `s` in place leaves in it the words the IR program returns on the
words of `s` (both `none` included, for instance when `s` does not have as many words as
the program has parameters). For a state-update program, the stored state is the next
state. -/
theorem Ir.ArrayProgram.toRustInPlace_run (name state : String) (p : Ir.ArrayProgram)
    (h : p.inPlaceChecked state = true) (s : List (BitVec 32)) :
    (p.toRustInPlace name state).run s = p.eval s := by
  obtain ⟨hc, hlen, hsp, hsd⟩ := Ir.ArrayProgram.inPlaceChecked_parts h
  obtain ⟨hb, hr, -⟩ := Ir.ArrayProgram.checked_parts hc
  simp only [Rust.InPlaceFnDef.run, Ir.ArrayProgram.eval, Ir.ArrayProgram.toRustInPlace,
    List.length_map, Ir.declNames_stmtsToRust]
  by_cases hp : p.params.Nodup ∧ s.length = p.params.length
  · rw [if_pos ⟨hp.1, hp.2, hlen, hsp, hsd⟩, if_pos hp]
    exact Ir.execStmts_stmtsToRust_mapM p.body hb _ p.results hr
  · rw [if_neg (fun h' => hp ⟨h'.1, h'.2.1⟩), if_neg hp]

/-- The checked in-place lowering: refuses a function name that is not `Target.validName`
(`Target.checkName`), and a program that is not
`Ir.ArrayProgram.inPlaceChecked` for the state name. -/
def Ir.ArrayProgram.toRustInPlace? (name state : String) (p : Ir.ArrayProgram) :
    Except String Rust.InPlaceFnDef :=
  Target.checkName name <|
    if p.inPlaceChecked state then .ok (p.toRustInPlace name state)
    else .error Ir.ArrayProgram.inPlaceUncheckedMessage

/-- What `toRustInPlace?` emits has a `Target.validName` function name. -/
theorem Ir.ArrayProgram.toRustInPlace?_validName {name state : String} {p} {f}
    (h : Ir.ArrayProgram.toRustInPlace? name state p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold Ir.ArrayProgram.toRustInPlace? at h; exact h)

/-- Whenever the checked in-place lowering succeeds, the Rust function leaves in every array
the words the IR program returns on its words. -/
theorem Ir.ArrayProgram.toRustInPlace?_run (name state : String) (p : Ir.ArrayProgram)
    (f : Rust.InPlaceFnDef) (hf : p.toRustInPlace? name state = .ok f) (s : List (BitVec 32)) :
    f.run s = p.eval s := by
  unfold Ir.ArrayProgram.toRustInPlace? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toRustInPlace_run name state h s
  · cases hf

/-- The checked in-place lowering succeeds exactly on the programs that pass the in-place
check, with a `Target.validName` function name. -/
theorem Ir.ArrayProgram.toRustInPlace?_ok_iff (name state : String) (p : Ir.ArrayProgram) :
    (∃ f, p.toRustInPlace? name state = .ok f) ↔ p.inPlaceChecked state = true
      ∧ Target.validName name = true := by
  unfold Ir.ArrayProgram.toRustInPlace?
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

def Ir.Ty.toRust : Ir.Ty → Rust.Ty
  | .u32 => .u32
  | .f32 => .f32

/-- `x ^ n` as the Rust expression of the tree of `Ir.powSq`: each product `(a) * (b)`, each
leaf `x`, and `1.0` for `n = 0`. -/
def Ir.FExpr.powToRust (x : String) (n : Nat) : Rust.Expr :=
  Ir.powSq (fun a b => .bin .mul (.paren a) (.paren b)) (.f32Lit 1 0) (.var x) n

/-- A word: `x as u32`, and `w << k` with the literal `k`. -/
def Ir.FWord.toRust : Ir.FWord → Rust.Expr
  | .ofF32 x => .asU32 (.var x)
  | .shl w k => .bin .shl w.toRust (.lit k)

def Ir.FExpr.toRust : Ir.FExpr → Rust.Expr
  | .var n => .var n
  | .lit m e => .f32Lit m e
  | .add a b => .bin .add (.paren a.toRust) (.paren b.toRust)
  | .sub a b => .bin .sub (.paren a.toRust) (.paren b.toRust)
  | .mul a b => .bin .mul (.paren a.toRust) (.paren b.toRust)
  | .div a b => .bin .div (.paren a.toRust) (.paren b.toRust)
  | .neg a => .neg a.toRust
  | .ofU32 a => .asF32 a.toRust
  | .pow x n => Ir.FExpr.powToRust x n
  | .sqrt a => .sqrt a.toRust
  | .trunc a => .trunc a.toRust
  | .floor a => .floor a.toRust
  | .ofBits w => .fromBits w.toRust
  | .exponentField x => .exponentField x
  | .selectLt a b t f => .ifElse .lt (.paren a.toRust) (.paren b.toRust) t.toRust f.toRust

/-- A lowered word reads a variable. -/
theorem Ir.FWord.hasVar_toRust : ∀ w : Ir.FWord, w.toRust.hasVar = true
  | .ofF32 _ => rfl
  | .shl w _ => by simp only [Ir.FWord.toRust, Rust.Expr.hasVar, w.hasVar_toRust, Bool.true_or]

/-- A checked word, read by the Rust AST, has the IR's value. -/
theorem Ir.FWord.toRust_evalWord {F : Type} (ops : Binary32Ops F) (env : Ir.Env)
    (fenv : List (String × F)) :
    ∀ w : Ir.FWord, w.checked = true → Rust.Expr.evalWord ops env fenv w.toRust = w.evalWith ops fenv
  | .ofF32 _, _ => rfl
  | .shl w k, h => by
    simp only [Ir.FWord.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk : k < 2 ^ 32 := Nat.lt_trans h.1 (by decide)
    simp only [Ir.FWord.toRust, Rust.Expr.evalWord, Rust.Expr.eval, hk, if_true,
      w.toRust_evalWord ops env fenv h.2, Ir.FWord.evalWith]
    cases Ir.FWord.evalWith ops fenv w with
    | none => rfl
    | some x =>
      show (if (BitVec.ofNat 32 k).toNat < 32 then some (x <<< (BitVec.ofNat 32 k).toNat)
        else none) = some (x <<< k)
      rw [Ir.shiftAmount k h.1, if_pos h.1]

/-- The tree of a power, read by the Rust AST: the IR's value of `x ^ n` for `n ≥ 1`. -/
theorem Ir.FExpr.powToRust_evalF32 {F : Type} (ops : Binary32Ops F) (env : Ir.Env)
    (fenv : List (String × F)) (x : String) (n : Nat) (hn : 1 ≤ n) :
    Rust.Expr.evalF32 ops env fenv (Ir.FExpr.powToRust x n) = (Ir.FExpr.pow x n).evalWith ops env fenv := by
  have hone : Rust.Expr.evalF32 ops env fenv (.f32Lit 1 0) = some (ops.ofDecimal 1 0) := by
    simp only [Rust.Expr.evalF32]
    rw [if_pos (by decide)]
  rw [Ir.FExpr.powToRust, Ir.powSq_map _ (Ir.optMul ops.mul) (Rust.Expr.evalF32 ops env fenv)
    _ _ (fun _ => True) trivial
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => rfl), hone, Ir.powSq_optMul _ _ _ _ hn]
  simp only [Ir.FExpr.evalWith, Rust.Expr.evalF32]
  cases fenv.lookup x <;> rfl

/-- A power lowers to the lowering of its explicit product tree (`Ir.FExpr.powTree`), the
same AST and so the same printed text: `x ^ 4` is lowered as `(x * x) * (x * x)` would be. -/
theorem Ir.FExpr.toRust_pow (x : String) (n : Nat) :
    (Ir.FExpr.pow x n).toRust = (Ir.FExpr.powTree x n).toRust := by
  rw [Ir.FExpr.powTree, Ir.powSq_map Ir.FExpr.mul
    (fun a b : Rust.Expr => .bin .mul (.paren a) (.paren b)) Ir.FExpr.toRust
    (.lit 1 0) (.var x) (fun _ => True) trivial (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => rfl) n]
  rfl

/-- For `n ≥ 1`, the tree of a power reads a variable. -/
theorem Ir.FExpr.powToRust_hasVar (x : String) (n : Nat) (hn : 1 ≤ n) :
    (Ir.FExpr.powToRust x n).hasVar = true :=
  Ir.powSq_induction _ _ _ (fun e : Rust.Expr => e.hasVar = true) rfl
    (fun a b ha _ => by simp [Rust.Expr.hasVar, ha]) n hn

/-- An `f32` expression that reads a variable in the IR's sense reads one in Rust. -/
theorem Ir.FExpr.hasVar_toRust : ∀ e : Ir.FExpr, e.hasVar = true → e.toRust.hasVar = true
  | .var _, _ | .exponentField _, _ => rfl
  | .lit _ _, h => by simp [Ir.FExpr.hasVar] at h
  | .add a b, h | .sub a b, h | .mul a b, h | .div a b, h => by
    simp only [Ir.FExpr.hasVar, Bool.or_eq_true] at h
    simp only [Ir.FExpr.toRust, Rust.Expr.hasVar, Bool.or_eq_true]
    exact h.imp a.hasVar_toRust b.hasVar_toRust
  | .ofU32 a, h => by
    simp only [Ir.FExpr.hasVar] at h
    simp only [Ir.FExpr.toRust, Rust.Expr.hasVar, a.hasVar_toRust, h]
  | .neg a, h | .sqrt a, h | .trunc a, h | .floor a, h => by
    simp only [Ir.FExpr.hasVar] at h
    simp only [Ir.FExpr.toRust, Rust.Expr.hasVar, a.hasVar_toRust h]
  | .ofBits w, _ => by simp only [Ir.FExpr.toRust, Rust.Expr.hasVar, w.hasVar_toRust]
  | .selectLt _ _ t f, h => by
    simp only [Ir.FExpr.hasVar, Bool.or_eq_true] at h
    simp only [Ir.FExpr.toRust, Rust.Expr.hasVar, Bool.or_eq_true]
    exact h.imp t.hasVar_toRust f.hasVar_toRust
  | .pow x n, h => by
    simp only [Ir.FExpr.toRust]
    cases n with
    | zero => simp [Ir.FExpr.hasVar] at h
    | succ n => exact Ir.FExpr.powToRust_hasVar x (n + 1) (by omega)

/-- Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `toRust?`. -/
def Ir.F32Program.toRust (name : String) (p : Ir.F32Program) : Rust.F32FnDef where
  name := name
  params := p.params.map fun (n, t) => (n, t.toRust)
  body := Ir.stmtsToRust p.body
  lets := p.decls.map fun (n, e) => (n, e.toRust)
  result := p.result.toRust

theorem Ir.FExpr.toRust_evalF32 {F : Type} (ops : Binary32Ops F) (env : Ir.Env)
    (fenv : List (String × F)) :
    ∀ e : Ir.FExpr, e.checked = true →
      Rust.Expr.evalF32 ops env fenv e.toRust = e.evalWith ops env fenv
  | .var _, _ | .exponentField _, _ => rfl
  | .lit m e, h => by
    simp only [Ir.FExpr.checked] at h
    simp only [Ir.FExpr.toRust, Rust.Expr.evalF32, h, if_true, Ir.FExpr.evalWith]
  | .add a b, h | .sub a b, h | .mul a b, h | .div a b, h => by
    simp only [Ir.FExpr.checked, Bool.and_eq_true] at h
    simp only [Ir.FExpr.toRust, Rust.Expr.evalF32, Ir.FExpr.evalWith,
      a.toRust_evalF32 ops env fenv h.1.2, b.toRust_evalF32 ops env fenv h.2]
  | .ofU32 a, h => by
    simp only [Ir.FExpr.checked, Bool.and_eq_true] at h
    simp only [Ir.FExpr.toRust, Rust.Expr.evalF32, Ir.FExpr.evalWith, a.hasVar_toRust, h.1,
      if_true, a.toRust_eval env h.2]
  | .pow x n, h => by
    simp only [Ir.FExpr.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Ir.FExpr.powToRust_evalF32 ops env fenv x n (by omega)
  | .neg a, h => by
    simp only [Ir.FExpr.checked] at h
    simp only [Ir.FExpr.toRust, Rust.Expr.evalF32, Ir.FExpr.evalWith,
      a.toRust_evalF32 ops env fenv h]
  | .sqrt a, h | .trunc a, h | .floor a, h => by
    simp only [Ir.FExpr.checked, Bool.and_eq_true] at h
    simp only [Ir.FExpr.toRust, Rust.Expr.evalF32, Ir.FExpr.evalWith, a.hasVar_toRust h.1,
      if_true, a.toRust_evalF32 ops env fenv h.2]
  | .ofBits w, h => by
    simp only [Ir.FExpr.checked] at h
    simp only [Ir.FExpr.toRust, Rust.Expr.evalF32, Ir.FExpr.evalWith,
      w.toRust_evalWord ops env fenv h]
  | .selectLt a b t f, h => by
    simp only [Ir.FExpr.checked, Bool.and_eq_true, Bool.or_eq_true] at h
    have hv : (a.toRust.paren.hasVar || b.toRust.paren.hasVar) = true := by
      cases h.1.1.1.1 with
      | inl ha => simp [Rust.Expr.hasVar, a.hasVar_toRust ha]
      | inr hb => simp [Rust.Expr.hasVar, b.hasVar_toRust hb]
    simp only [Ir.FExpr.toRust, Rust.Expr.evalF32, hv, if_true, Ir.FExpr.evalWith,
      a.toRust_evalF32 ops env fenv h.1.1.1.2, b.toRust_evalF32 ops env fenv h.1.1.2,
      t.toRust_evalF32 ops env fenv h.1.2, f.toRust_evalF32 ops env fenv h.2]

theorem Ir.bindParams_toRust {F : Type} :
    ∀ (ps : List (String × Ir.Ty)) (args : List (BitVec 32 ⊕ F)),
      Rust.bindParams (ps.map fun (n, t) => (n, t.toRust)) args = Ir.bindParams ps args
  | [], [] => rfl
  | [], _ :: _ => rfl
  | (_, .u32) :: _, [] | (_, .f32) :: _, [] => rfl
  | (_, .u32) :: _, .inr _ :: _ | (_, .f32) :: _, .inl _ :: _ => rfl
  | (n, .u32) :: ps, .inl v :: as => by
    have ih := Ir.bindParams_toRust ps as
    simp only [List.map_cons, Ir.Ty.toRust, Rust.bindParams, Ir.bindParams] at ih ⊢
    rw [ih]
  | (n, .f32) :: ps, .inr x :: as => by
    have ih := Ir.bindParams_toRust ps as
    simp only [List.map_cons, Ir.Ty.toRust, Rust.bindParams, Ir.bindParams] at ih ⊢
    rw [ih]

/-- The bindings `let x: f32 = e;` lowered from checked declarations bind what the
declarations bind. -/
theorem Ir.execFDecls_toRust {F : Type} (ops : Binary32Ops F) (env : Ir.Env) :
    ∀ (ds : List (String × Ir.FExpr)), (∀ d ∈ ds, d.2.checked = true) →
      ∀ fenv : List (String × F),
        Rust.execLets ops env (ds.map fun (n, e) => (n, e.toRust)) fenv =
          Ir.execFDecls ops env ds fenv
  | [], _, _ => rfl
  | (n, e) :: ds, h, fenv => by
    simp only [List.map_cons, Rust.execLets, Ir.execFDecls,
      e.toRust_evalF32 ops env fenv (h (n, e) (List.mem_cons_self ..))]
    cases Ir.FExpr.evalWith ops env fenv e with
    | none => rfl
    | some x =>
      exact Ir.execFDecls_toRust ops env ds (fun d hd => h d (List.mem_cons_of_mem _ hd)) _

/-- For every checked program, every binary32 interface `ops` and every list of arguments,
the Rust AST returns what the IR program returns over `ops`. -/
theorem Ir.F32Program.toRust_evalF32 {F : Type} (ops : Binary32Ops F) (name : String)
    (p : Ir.F32Program) (h : p.checked = true) (args : List (BitVec 32 ⊕ F)) :
    (p.toRust name).evalF32 ops args = p.evalWith ops args := by
  have hs := Ir.F32Program.checked_body h
  simp only [Rust.F32FnDef.evalF32, Ir.F32Program.evalWith, Ir.F32Program.toRust, List.map_map]
  have hn : List.map ((·.1) ∘ fun (x : String × Ir.Ty) => (x.1, x.2.toRust)) p.params =
      p.params.map (·.1) := rfl
  rw [hn, Ir.bindParams_toRust]
  split
  · cases Ir.bindParams p.params args with
    | none => rfl
    | some ef =>
      show (Rust.execStmts ef.1 _ >>= _) = (Ir.execStmts ef.1 p.body >>= _)
      rw [Ir.execStmts_stmtsToRust _ hs]
      refine Ir.rel_bind_eq (Ir.execLet_rel ef.1 p.body) fun a env hv => ?_
      show (Rust.execLets ops a _ ef.2 >>= _) = (Ir.execFDecls ops env p.decls ef.2 >>= _)
      rw [Ir.execFDecls_toRust ops a _ (Ir.F32Program.checked_decls h), Ir.execFDecls_vals ops hv]
      cases Ir.execFDecls ops env p.decls ef.2 with
      | none => rfl
      | some fenv =>
        show Rust.Expr.evalF32 ops a fenv p.result.toRust = Ir.FExpr.evalWith ops env fenv p.result
        rw [← Ir.FExpr.evalWith_vals ops hv]
        exact p.result.toRust_evalF32 ops a fenv (Ir.F32Program.checked_result h)
  · rfl

/-- For every checked program and every list of arguments, the Rust AST read in IEEE 754
binary32 with round-to-nearest-even returns what the IR program returns. -/
theorem Ir.F32Program.toRust_eval (name : String) (p : Ir.F32Program) (h : p.checked = true)
    (args : List (BitVec 32 ⊕ BitVec 32)) :
    (p.toRust name).evalF32 Binary32.rne args = p.eval args :=
  p.toRust_evalF32 Binary32.rne name h args

/-- The checked lowering: refuses a function name that is not `Target.validName`
(`Target.checkName`), and a program that is not `Ir.F32Program.checked`. -/
def Ir.F32Program.toRust? (name : String) (p : Ir.F32Program) : Except String Rust.F32FnDef :=
  Target.checkName name <|
    if p.checked then .ok (p.toRust name)
    else .error Ir.F32Program.uncheckedMessage

/-- What `toRust?` emits has a `Target.validName` function name. -/
theorem Ir.F32Program.toRust?_validName {name : String} {p} {f}
    (h : Ir.F32Program.toRust? name p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold Ir.F32Program.toRust? at h; exact h)

/-- Whenever the checked lowering succeeds, the Rust AST returns what the IR program
returns, over every binary32 interface and on every list of arguments. -/
theorem Ir.F32Program.toRust?_eval {F : Type} (ops : Binary32Ops F) (name : String)
    (p : Ir.F32Program) (f : Rust.F32FnDef) (hf : p.toRust? name = .ok f)
    (args : List (BitVec 32 ⊕ F)) : f.evalF32 ops args = p.evalWith ops args := by
  unfold Ir.F32Program.toRust? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toRust_evalF32 ops name h args
  · cases hf

/-- The checked lowering succeeds exactly on checked programs with a `Target.validName`
function name. -/
theorem Ir.F32Program.toRust?_ok_iff (name : String) (p : Ir.F32Program) :
    (∃ f, p.toRust? name = .ok f) ↔ p.checked = true ∧ Target.validName name = true := by
  unfold Ir.F32Program.toRust?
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

-- `x ^ 4` prints as the tree `(x * x) * (x * x)`, the same text as the explicit products;
-- `x ^ 5` multiplies that by `x` on the right.
#guard (Ir.FExpr.pow "x" 4).toRust.print = "((x) * (x)) * ((x) * (x))"
#guard (Ir.FExpr.pow "x" 4).toRust =
  (Ir.FExpr.mul (.mul (.var "x") (.var "x")) (.mul (.var "x") (.var "x"))).toRust
#guard (Ir.FExpr.pow "x" 5).toRust.print = "(((x) * (x)) * ((x) * (x))) * (x)"
-- Negation: of a call, of a receiver, twice, of a conversion, of a literal, as an operand.
#guard (Ir.FExpr.neg (.sqrt (.var "x"))).toRust.print = "-x.sqrt()"
#guard (Ir.FExpr.sqrt (.neg (.var "x"))).toRust.print = "(-x).sqrt()"
#guard (Ir.FExpr.floor (.neg (.neg (.var "x")))).toRust.print = "(-(-x)).floor()"
#guard (Ir.FExpr.neg (.ofU32 (.var "n"))).toRust.print = "-(n as f32)"
#guard (Ir.FExpr.sub (.var "a") (.neg (.var "b"))).toRust.print = "(a) - (-b)"
#guard (Ir.FExpr.mul (.var "x") (.neg (.lit 15 1))).toRust.print = "(x) * (-1.5)"
#guard (Ir.FExpr.neg (.add (.var "a") (.var "b"))).toRust.print = "-((a) + (b))"
-- The exponent field (`exponentField`) prints as `((x.to_bits() >> 23u32) & 255u32) as f32`; the
-- program's lowering has the IR's value (`E - 127` of `0.75` is `-1`; `+∞` has none).
#guard ((Ir.F32Program.mk [("x", .f32)] [] [] (.sub (.exponentField "x") (.lit 127 0))).toRust "f").print =
  "pub fn f(x: f32) -> f32 {\n    (((x.to_bits() >> 23u32) & 255u32) as f32) - (127.)\n}"
#guard ((Ir.F32Program.mk [("x", .f32)] [] [] (.sub (.exponentField "x") (.lit 127 0))).toRust "f").evalF32
  Binary32.rne [.inr 0x3F400000] = some 0xBF800000
#guard ((Ir.F32Program.mk [("x", .f32)] [] [] (.sub (.exponentField "x") (.lit 127 0))).toRust "f").evalF32
  Binary32.rne [.inr 0x7F800000] = none

-- `min`, `max` and `clamp` print as the comparison and the choice that define them, not as
-- `f32::min`, `f32::max` or `f32::clamp`, whose results on a NaN differ.
#guard (Ir.FExpr.min (.var "x") (.lit 0 0)).toRust.print = "if (0.) < (x) { 0. } else { x }"
#guard (Ir.FExpr.max (.var "x") (.lit 0 0)).toRust.print = "if (x) < (0.) { 0. } else { x }"
#guard (Ir.FExpr.clamp (.var "x") (.lit 0 0) (.lit 1 0)).toRust.print =
  "if (1.) < (x) { 1. } else { if (x) < (0.) { 0. } else { x } }"

-- A state update in place whose body is a loop: the loop updates `x` and `y`, declared before it,
-- and the words left in the array are the IR's result (`Ir.ArrayProgram.toRustInPlace_run`).
#guard ((Ir.ArrayProgram.mk ["a", "b"] [.decl "x" (.var "a"), .decl "y" (.var "b"),
  .loop "i" 3 [.assign "x" (.add (.var "x") (.var "y")), .assign "y" (.xor (.var "y") (.var "i"))]]
  [.var "x", .var "y"]).toRustInPlace "f" "state").run [1, 2] = some [8, 1]
#guard (Ir.ArrayProgram.mk ["a", "b"] [.decl "x" (.var "a"), .decl "y" (.var "b"),
  .loop "i" 3 [.assign "x" (.add (.var "x") (.var "y")), .assign "y" (.xor (.var "y") (.var "i"))]]
  [.var "x", .var "y"]).eval [1, 2] = some [8, 1]
#guard ((Ir.ArrayProgram.mk ["a", "b"] [.decl "x" (.var "a"), .decl "y" (.var "b"),
  .loop "i" 3 [.assign "x" (.add (.var "x") (.var "y")), .assign "y" (.xor (.var "y") (.var "i"))]]
  [.var "x", .var "y"]).toRustInPlace "f" "state").print =
  "pub fn f(state: &mut [u32; 2]) {\n    let a = state[0];\n    let b = state[1];\n    let mut x = a;\n" ++
  "    let mut y = b;\n    for i in 0..3u32 {\n        x = x.wrapping_add(y);\n        y = y ^ i;\n    }\n" ++
  "    *state = [x, y];\n}"

-- Named temporaries, which no later statement assigns, print as `let`; `s`, which the loop
-- assigns, as `let mut`. The value is the IR's (`Ir.Program.toRust_eval`).
#guard (Ir.Program.mk ["a", "b"] [.decl "t" (.xor (.var "a") (.var "b")), .decl "s" (.var "t"),
  .loop "i" 2 [.decl "u" (.add (.var "s") (.var "i")), .assign "s" (.xor (.var "u") (.var "t"))]]
  (.var "s")).checked
#guard ((Ir.Program.mk ["a", "b"] [.decl "t" (.xor (.var "a") (.var "b")), .decl "s" (.var "t"),
  .loop "i" 2 [.decl "u" (.add (.var "s") (.var "i")), .assign "s" (.xor (.var "u") (.var "t"))]]
  (.var "s")).toRust "f").print =
  "pub fn f(a: u32, b: u32) -> u32 {\n    let t = a ^ b;\n    let mut s = t;\n" ++
  "    for i in 0..2u32 {\n        let u = s.wrapping_add(i);\n        s = u ^ t;\n    }\n    s\n}"
#guard ((Ir.Program.mk ["a", "b"] [.decl "t" (.xor (.var "a") (.var "b")), .decl "s" (.var "t"),
  .loop "i" 2 [.decl "u" (.add (.var "s") (.var "i")), .assign "s" (.xor (.var "u") (.var "t"))]]
  (.var "s")).toRust "f").eval [5, 3] = some 7
#guard (Ir.Program.mk ["a", "b"] [.decl "t" (.xor (.var "a") (.var "b")), .decl "s" (.var "t"),
  .loop "i" 2 [.decl "u" (.add (.var "s") (.var "i")), .assign "s" (.xor (.var "u") (.var "t"))]]
  (.var "s")).eval [5, 3] = some 7
#guard (Ir.Expr.sub (.var "a") (.lit 1)).toRust.print = "a.wrapping_sub(1u32)"
#guard ((Ir.Program.mk ["a", "b"] [] (.sub (.var "a") (.var "b"))).toRust "f").eval [3, 5] =
  some 0xFFFFFFFE

-- Every integer literal is printed with the suffix `u32`. Without it, rustc infers `i32` for
-- `t`, which only comparisons with literals read, and rejects `4294967295` as out of range
-- (overflowing_literals), and rejects `u.wrapping_add(a)` on the binding of an unsuffixed `5`
-- (E0689). scripts/check-generated.sh self-test compiles this text (fixture_lit.rs) with and
-- without the suffixes.
#guard (Ir.Program.mk ["a"] [.decl "t" (.lit 0xFFFFFFFF), .decl "u" (.lit 5)]
  (.select .eq (.var "t") (.lit 0xFFFFFFFF) (.add (.var "u") (.var "a")) (.var "a"))).checked
#guard ((Ir.Program.mk ["a"] [.decl "t" (.lit 0xFFFFFFFF), .decl "u" (.lit 5)]
  (.select .eq (.var "t") (.lit 0xFFFFFFFF) (.add (.var "u") (.var "a")) (.var "a"))).toRust "f").print =
  "pub fn f(a: u32) -> u32 {\n    let t = 4294967295u32;\n    let u = 5u32;\n" ++
  "    if t == 4294967295u32 { u.wrapping_add(a) } else { a }\n}"


-- `&` and `|` print as themselves, the complement as `^` with all ones; every operand that is a
-- binary operation is parenthesized, which WGSL requires when `&`, `|` and `^` are mixed.
#guard ((Ir.Program.mk ["a", "b"] []
  (.or (.and (.var "a") (.var "b")) (.not (.or (.var "a") (.lit 255))))).toRust "f").print =
  "pub fn f(a: u32, b: u32) -> u32 {\n    (a & b) | ((a | 255u32) ^ 4294967295u32)\n}"
#guard ((Ir.Program.mk ["a", "b"] []
  (.or (.and (.var "a") (.var "b")) (.not (.or (.var "a") (.lit 255))))).toRust "f").eval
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
    (match incr8.toRust? n with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false) &&
    (match pair.toRust? n with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false) &&
    (match pair.toRustInPlace? n "state" with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false) &&
    (match addThree.toRust? n with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false)) = true := by
  decide +kernel
example : incr8.toRust? "inc" = .ok (incr8.toRust "inc") := rfl
example : pair.toRust? "inc" = .ok (pair.toRust "inc") := rfl
example : pair.toRustInPlace? "inc" "state" = .ok (pair.toRustInPlace "inc" "state") := rfl
example : addThree.toRust? "inc" = .ok (addThree.toRust "inc") := rfl

end NameTest

end Evidentc
