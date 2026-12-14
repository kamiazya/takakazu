import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower
import Evidentc.Ir.Horner
import Evidentc.Target.Cost
import Evidentc.Json

/-!
# Rewrites of `u32` programs that preserve their value

Three rewrites of `Ir.Program` and `Ir.ArrayProgram`, applied before lowering, each proven to
keep the value of the program on every list of arguments in the IR's semantics, which is
`BitVec 32` (the finite model of `u32`), so that composed with the lowering theorems, the
lowered function returns what the original program returns:

* **constant folding** (`Expr.fold`): an operation whose operands are all literals (after
  folding them) is replaced by the literal of its value, computed with the IR's own
  operations: `^`, `&`, `|`, the complement, `<<`, `>>` (by constants and by expressions,
  where an amount of `32` or more gives `0`, as in the IR), wrapping `+` and `*`, rotation,
  `/` and `%` (where `a / 0 = 0` and `a % 0 = a`, as in the IR) and `select`. Only operations whose operands are all
  literals are folded, so every operand that has no value still has none: `Expr.eval_fold`
  holds in every environment, without any assumption. Statements are folded too, including
  loop bodies (`execStmts_foldStmts`). In a checked program, shifts, rotations, `+`, `*` and `/`
  already read a variable on the left (`hasVar`), so only `^`, `&`, `|`, the complement, `%`
  and `select` can be folded there (also inside the amount of a shift by an expression or
  the divisor of a `/`).
  Folding can make an unchecked program checked (`a % (3 ^ 0)` becomes `a % 3`); the value
  is the IR's either way, and the generators check the rewritten program.
* **shared subexpressions** (`ArrayProgram.share`): an expression `e` that occurs in the
  declarations at the end of the body (those after its last assignment or loop,
  `splitDecls`) or in the results is computed once, by a declaration `t = e` inserted before
  the first of those declarations that contains `e` (or after all of them, if only results
  contain it), and every later occurrence of `e` reads `t` (`shareBlock`). It applies only
  when `e` does not read `t`, no declaration there declares or reads `t`, no result reads
  `t`, and no declaration from the inserted one on declares a name that `e` reads, so that
  `e` has the same value wherever it is replaced (`declsEval_replace`); and the first
  declaration or result that contains `e` is evaluated right after `t = e`, so that where `e`
  has no value, the program has none either (`declsEval_shareBlock`,
  `ArrayProgram.eval_share`). Statements before the last assignment or loop are not rewritten:
  a variable that an assignment or a loop changes would give `e` another value. The pass
  (`ArrayProgram.shareAll`) takes the largest expression that occurs at least twice among the
  non-leaf subexpressions of those declarations and the results (`shareable`), binds it to the
  name `cse_N` (`shareName`), and repeats; the declarations it inserts are among those it
  rewrites next, so the subexpressions of a shared expression that also occur elsewhere are
  shared too, and so are the partial products that two `u64` products (`Evidentc.Ir.U64`)
  have in common, in a declaration and a result (`Evidentc.Ir.U64.sharedProducts`). The pass sorts the candidates with
  `Array.insertionSort`, defined by structural recursion, in place of `List.mergeSort`,
  defined by well-founded recursion, so the kernel reduces it: `decide` (also with `+kernel`)
  evaluates the rewrite of a concrete program and its check. That evaluation is costly beyond
  small programs (for SplitMix64, 18 `u32` products, it exceeds 4 GiB of memory, which the
  check of experiments/splitmix64 asserts), so the check of a
  rewritten program follows from the check of the program (`ArrayProgram.rewrite_checked`),
  which `decide` evaluates on the program before the rewrite, and a name for the rewritten
  program does not make the kernel evaluate the rewrite (see `ArrayProgram.rewrite`).

* **Horner's form** (`ArrayProgram.hornerForm`, from `Evidentc.Ir.Horner`): a subexpression
  built from one variable `x`, literals, wrapping `+` and wrapping `*` computes a polynomial
  in `x` with coefficients in `BitVec 32`, which is written as `x * (...) + c` where that has
  no more products and no more sums, and fewer in all (`Expr.horner`), in every statement,
  loop bodies included. `+` and `*` of `BitVec 32` form a commutative ring, so the value is
  the same in every environment (`Expr.eval_horner`, `ArrayProgram.eval_hornerForm`). It is
  kept only where it pays after sharing (`ArrayProgram.shareHorner`): the program in Horner's
  form, shared, must lower to Rust and WGSL functions that the static cost measure
  (`Evidentc.Cost`) counts no operation of any kind more often than the program shared without
  it, in `static` and in `per_call`, and some kind less often (`ArrayProgram.cheaper`). Horner's
  form removes the powers `x * x`, ..., which sharing could have computed once for other
  expressions as well, so a form with fewer operations in one expression can give a program with
  more.

`ArrayProgram.rewrite` applies the folding, then the sharing, after Horner's form where it is
kept, and returns the rewritten program with a record of what it applied (`Log`: the number of
folded operations, the names bound by sharing, in the order of their declarations, and the
number of subexpressions written in Horner's form), which the generators write into their
manifests (`Log.json`, which writes the member `horner` only where it is not `0`).
Each step is kept only when its result is `ArrayProgram.checked`, and the program is otherwise
left as it was, so that a checked program stays checked (`ArrayProgram.rewrite_checked`):
the checked lowerings succeed on the rewritten program, and the lowered function returns the
value of the original program (`ArrayProgram.rewrite_toRust?_eval`,
`ArrayProgram.rewrite_toWgsl?_eval`). `Program.rewrite` does the same for a single result,
through the program with that one result (`Program.rewrite_eval`, `Program.rewrite_checked`).

The value is all that is preserved. The rewritten program is a different program:
declarations are added, and later declarations and results read them; the cost measure of the
printed functions (`Evidentc.Cost`) counts the operations that remain.

What is not here: rewrites of `f32` programs (`Evidentc.Ir.F32Rewrite` has those that keep
every rounding, and `Evidentc.Ir.F32DivRecip` the division by a constant as a multiplication,
with its proven change of the error); Horner's form of `f32` polynomials, which changes the
rounding (binary32 `+` and `*` are not associative and do not distribute), so that it needs a
proven bound on that change, and the error analysis of experiments/binary32-real composes
products, quotients and literals only (`Binary32Real.Expr` has no `+` or `-`, since a sum can
cancel); Horner's form in indexed programs; rewrites of indexed programs and of the in-place
lowering of a state update (`Evidentc.Ir.IndexedRewrite`, which rechecks
`ArrayProgram.inPlaceChecked`); and, in `Program` and `ArrayProgram`, sharing in loop
bodies and in the statements before the last assignment or loop of a body (the indexed
programs of `Evidentc.Ir.IndexedRewrite` share within runs, loop bodies included).

Searched before defining: Lean core v4.19.0 (`Init/Data/List`, `Init/Data/BitVec`) has
`List.mapM_cons`, but no lemma that `List.mapM` of a mapped list equals `List.mapM` of a
pointwise equal function, nor that it is `none` when one element is; both are
proven below (`mapM_map_congr`, `mapM_eq_none_of_mem`). For the candidates it has
`List.eraseDups` and `Array.insertionSort` (stable: it moves an element only past a strictly
smaller one), both by structural recursion, used below; with `List.mergeSort` (well-founded
recursion) in place of `Array.insertionSort`, `decide +kernel` on the candidates of a
concrete program got stuck (Lean v4.19.0).

This module depends on Lean core only.
-/

namespace Evidentc.Ir

/-! ## Two facts about `List.mapM` in `Option` -/

theorem mapM_map_congr {α β : Type} {f : α → α} {g h : α → Option β} :
    ∀ (l : List α), (∀ x ∈ l, g (f x) = h x) → (l.map f).mapM g = l.mapM h
  | [], _ => rfl
  | x :: l, hx => by
    simp only [List.map_cons, List.mapM_cons, hx x (List.mem_cons_self ..),
      mapM_map_congr l (fun y hy => hx y (List.mem_cons_of_mem _ hy))]

theorem mapM_eq_none_of_mem {α β : Type} {f : α → Option β} :
    ∀ (l : List α) (x : α), x ∈ l → f x = none → l.mapM f = none
  | [], _, hx, _ => by simp at hx
  | y :: l, x, hx, hf => by
    simp only [List.mapM_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hf]
    · cases f y <;> simp [mapM_eq_none_of_mem l x hx hf]

/-! ## Constant folding -/

/-- The value of a literal, and `none` for any other expression. -/
def Expr.asLit : Expr → Option (BitVec 32)
  | .lit v => some v
  | _ => none

theorem Expr.eval_of_asLit {e : Expr} {v : BitVec 32} (h : e.asLit = some v) (env : Env) :
    e.eval env = some v := by
  cases e with
  | lit w =>
    simp only [Expr.asLit, Option.some.injEq] at h
    simp [Expr.eval, h]
  | _ => simp [Expr.asLit] at h

/-- The literal `g x` if `a` is the literal `x`, and `mk a` otherwise. -/
def fold1 (g : BitVec 32 → BitVec 32) (mk : Expr → Expr) (a : Expr) : Expr :=
  match a.asLit with
  | some x => .lit (g x)
  | none => mk a

/-- The literal `g x y` if `a` and `b` are the literals `x` and `y`, and `mk a b` otherwise. -/
def fold2 (g : BitVec 32 → BitVec 32 → BitVec 32) (mk : Expr → Expr → Expr) (a b : Expr) : Expr :=
  match a.asLit, b.asLit with
  | some x, some y => .lit (g x y)
  | _, _ => mk a b

/-- Constant folding: bottom-up, an operation whose operands are all literals becomes the
literal of its value. -/
def Expr.fold : Expr → Expr
  | .var n => .var n
  | .lit v => .lit v
  | .xor a b => fold2 (· ^^^ ·) .xor a.fold b.fold
  | .and a b => fold2 (· &&& ·) .and a.fold b.fold
  | .or a b => fold2 (· ||| ·) .or a.fold b.fold
  | .not a => fold1 (~~~ ·) .not a.fold
  | .shl a k => fold1 (· <<< k) (.shl · k) a.fold
  | .shr a k => fold1 (· >>> k) (.shr · k) a.fold
  | .add a b => fold2 (· + ·) .add a.fold b.fold
  | .sub a b => fold2 (· - ·) .sub a.fold b.fold
  | .mul a b => fold2 (· * ·) .mul a.fold b.fold
  | .rotl a k => fold1 (·.rotateLeft k) (.rotl · k) a.fold
  | .rem a b => fold2 (· % ·) .rem a.fold b.fold
  | .div a b => fold2 (· / ·) .div a.fold b.fold
  | .shlBy a b => fold2 (fun x y => x <<< y.toNat) .shlBy a.fold b.fold
  | .shrBy a b => fold2 (fun x y => x >>> y.toNat) .shrBy a.fold b.fold
  | .select op a b t f =>
    match a.fold.asLit, b.fold.asLit, t.fold.asLit, f.fold.asLit with
    | some x, some y, some u, some w => .lit (if op.apply x y then u else w)
    | _, _, _, _ => .select op a.fold b.fold t.fold f.fold

theorem fold1_eval (g : BitVec 32 → BitVec 32) (mk : Expr → Expr) (a : Expr) (env : Env)
    (h : ∀ x, a.asLit = some x → (mk a).eval env = some (g x)) :
    (fold1 g mk a).eval env = (mk a).eval env := by
  unfold fold1
  split
  · next x hx => rw [h x hx]; rfl
  · rfl

theorem fold2_eval (g : BitVec 32 → BitVec 32 → BitVec 32) (mk : Expr → Expr → Expr) (a b : Expr)
    (env : Env) (h : ∀ x y, a.asLit = some x → b.asLit = some y → (mk a b).eval env = some (g x y)) :
    (fold2 g mk a b).eval env = (mk a b).eval env := by
  unfold fold2
  split
  · next x y hx hy => rw [h x y hx hy]; rfl
  · rfl

/-- Folding keeps the value in every environment, including where there is none. -/
theorem Expr.eval_fold (env : Env) : ∀ e : Expr, e.fold.eval env = e.eval env
  | .var _ | .lit _ => rfl
  | .xor a b => by
    rw [Expr.fold, fold2_eval _ _ _ _ _ fun x y hx hy => by
      simp [Expr.eval, Expr.eval_of_asLit hx, Expr.eval_of_asLit hy]]
    simp only [Expr.eval, Expr.eval_fold env a, Expr.eval_fold env b]
  | .and a b => by
    rw [Expr.fold, fold2_eval _ _ _ _ _ fun x y hx hy => by
      simp [Expr.eval, Expr.eval_of_asLit hx, Expr.eval_of_asLit hy]]
    simp only [Expr.eval, Expr.eval_fold env a, Expr.eval_fold env b]
  | .or a b => by
    rw [Expr.fold, fold2_eval _ _ _ _ _ fun x y hx hy => by
      simp [Expr.eval, Expr.eval_of_asLit hx, Expr.eval_of_asLit hy]]
    simp only [Expr.eval, Expr.eval_fold env a, Expr.eval_fold env b]
  | .not a => by
    rw [Expr.fold, fold1_eval _ _ _ _ fun x hx => by simp [Expr.eval, Expr.eval_of_asLit hx]]
    simp only [Expr.eval, Expr.eval_fold env a]
  | .shl a k => by
    rw [Expr.fold, fold1_eval _ _ _ _ fun x hx => by simp [Expr.eval, Expr.eval_of_asLit hx]]
    simp only [Expr.eval, Expr.eval_fold env a]
  | .shr a k => by
    rw [Expr.fold, fold1_eval _ _ _ _ fun x hx => by simp [Expr.eval, Expr.eval_of_asLit hx]]
    simp only [Expr.eval, Expr.eval_fold env a]
  | .add a b => by
    rw [Expr.fold, fold2_eval _ _ _ _ _ fun x y hx hy => by
      simp [Expr.eval, Expr.eval_of_asLit hx, Expr.eval_of_asLit hy]]
    simp only [Expr.eval, Expr.eval_fold env a, Expr.eval_fold env b]
  | .sub a b => by
    rw [Expr.fold, fold2_eval _ _ _ _ _ fun x y hx hy => by
      simp [Expr.eval, Expr.eval_of_asLit hx, Expr.eval_of_asLit hy]]
    simp only [Expr.eval, Expr.eval_fold env a, Expr.eval_fold env b]
  | .mul a b => by
    rw [Expr.fold, fold2_eval _ _ _ _ _ fun x y hx hy => by
      simp [Expr.eval, Expr.eval_of_asLit hx, Expr.eval_of_asLit hy]]
    simp only [Expr.eval, Expr.eval_fold env a, Expr.eval_fold env b]
  | .rotl a k => by
    rw [Expr.fold, fold1_eval _ _ _ _ fun x hx => by simp [Expr.eval, Expr.eval_of_asLit hx]]
    simp only [Expr.eval, Expr.eval_fold env a]
  | .rem a b | .div a b | .shlBy a b | .shrBy a b => by
    rw [Expr.fold, fold2_eval _ _ _ _ _ fun x y hx hy => by
      simp [Expr.eval, Expr.eval_of_asLit hx, Expr.eval_of_asLit hy]]
    simp only [Expr.eval, Expr.eval_fold env a, Expr.eval_fold env b]
  | .select op a b t f => by
    rw [Expr.fold]
    split
    · next x y u w hx hy hu hw =>
      have ha := Expr.eval_fold env a
      have hb := Expr.eval_fold env b
      have ht := Expr.eval_fold env t
      have hf := Expr.eval_fold env f
      rw [Expr.eval_of_asLit hx] at ha
      rw [Expr.eval_of_asLit hy] at hb
      rw [Expr.eval_of_asLit hu] at ht
      rw [Expr.eval_of_asLit hw] at hf
      simp [Expr.eval, ← ha, ← hb, ← ht, ← hf]
    · simp only [Expr.eval, Expr.eval_fold env a, Expr.eval_fold env b, Expr.eval_fold env t,
        Expr.eval_fold env f]

/-- The non-leaf subexpressions of an expression (the expression itself included), outermost
first. -/
def Expr.subterms : Expr → List Expr
  | .var _ | .lit _ => []
  | .xor a b => .xor a b :: (a.subterms ++ b.subterms)
  | .and a b => .and a b :: (a.subterms ++ b.subterms)
  | .or a b => .or a b :: (a.subterms ++ b.subterms)
  | .not a => .not a :: a.subterms
  | .shl a k => .shl a k :: a.subterms
  | .shr a k => .shr a k :: a.subterms
  | .add a b => .add a b :: (a.subterms ++ b.subterms)
  | .sub a b => .sub a b :: (a.subterms ++ b.subterms)
  | .mul a b => .mul a b :: (a.subterms ++ b.subterms)
  | .rotl a k => .rotl a k :: a.subterms
  | .rem a b => .rem a b :: (a.subterms ++ b.subterms)
  | .div a b => .div a b :: (a.subterms ++ b.subterms)
  | .shlBy a b => .shlBy a b :: (a.subterms ++ b.subterms)
  | .shrBy a b => .shrBy a b :: (a.subterms ++ b.subterms)
  | .select op a b t f => .select op a b t f :: (a.subterms ++ b.subterms ++ t.subterms ++ f.subterms)

/-- The number of operations of an expression: its non-leaf subexpressions. -/
def Expr.ops (e : Expr) : Nat := e.subterms.length

mutual
/-- Folding of the expressions of a statement, and of the statements of a loop body. -/
def Stmt.fold : Stmt → Stmt
  | .decl n e => .decl n e.fold
  | .assign n e => .assign n e.fold
  | .loop i c body => .loop i c (foldStmts body)

def foldStmts : List Stmt → List Stmt
  | [] => []
  | s :: ss => s.fold :: foldStmts ss
end

mutual
/-- The number of operations that folding a statement replaces by literals: each folded
operation turns into a literal, whose operands are literals already, so it is the number of
operations before folding less the number after. -/
def Stmt.foldCount : Stmt → Nat
  | .decl _ e | .assign _ e => e.ops - e.fold.ops
  | .loop _ _ body => foldStmtsCount body

def foldStmtsCount : List Stmt → Nat
  | [] => 0
  | s :: ss => s.foldCount + foldStmtsCount ss
end

mutual
theorem Stmt.exec_fold : ∀ (s : Stmt) (env : Env), s.fold.exec env = s.exec env
  | .decl n e, env => by simp only [Stmt.fold, Stmt.exec, Expr.eval_fold]
  | .assign n e, env => by simp only [Stmt.fold, Stmt.exec, Expr.eval_fold]
  | .loop i c body, env => by
    have h : ∀ k env', loopIter i (foldStmts body) k env' = loopIter i body k env' := by
      intro k env'
      simp only [loopIter, execStmts_foldStmts body]
    simp only [Stmt.fold, Stmt.exec_loop]
    exact congrArg (fun step => forRange step c env) (funext fun k => funext fun env' => h k env')

/-- Folding the statements keeps every run, in every environment. -/
theorem execStmts_foldStmts : ∀ (ss : List Stmt) (env : Env),
    execStmts env (foldStmts ss) = execStmts env ss
  | [], _ => rfl
  | s :: ss, env => by
    simp only [foldStmts, execStmts, Stmt.exec_fold s env]
    cases s.exec env with
    | none => rfl
    | some env' => exact execStmts_foldStmts ss env'
end

/-! ## Shared subexpressions -/

/-- `r` is `e` or has `e` as a subexpression. -/
def Expr.contains (r e : Expr) : Bool :=
  match r with
  | .var n => .var n == e
  | .lit v => .lit v == e
  | .xor a b => .xor a b == e || a.contains e || b.contains e
  | .and a b => .and a b == e || a.contains e || b.contains e
  | .or a b => .or a b == e || a.contains e || b.contains e
  | .not a => .not a == e || a.contains e
  | .shl a k => .shl a k == e || a.contains e
  | .shr a k => .shr a k == e || a.contains e
  | .add a b => .add a b == e || a.contains e || b.contains e
  | .sub a b => .sub a b == e || a.contains e || b.contains e
  | .mul a b => .mul a b == e || a.contains e || b.contains e
  | .rotl a k => .rotl a k == e || a.contains e
  | .rem a b => .rem a b == e || a.contains e || b.contains e
  | .div a b => .div a b == e || a.contains e || b.contains e
  | .shlBy a b => .shlBy a b == e || a.contains e || b.contains e
  | .shrBy a b => .shrBy a b == e || a.contains e || b.contains e
  | .select op a b t f =>
    .select op a b t f == e || a.contains e || b.contains e || t.contains e || f.contains e

/-- Every occurrence of `e` in an expression, outermost first, replaced by `x`. -/
def Expr.replace (r e x : Expr) : Expr :=
  match r with
  | .var n => if .var n = e then x else .var n
  | .lit v => if .lit v = e then x else .lit v
  | .xor a b => if .xor a b = e then x else .xor (a.replace e x) (b.replace e x)
  | .and a b => if .and a b = e then x else .and (a.replace e x) (b.replace e x)
  | .or a b => if .or a b = e then x else .or (a.replace e x) (b.replace e x)
  | .not a => if .not a = e then x else .not (a.replace e x)
  | .shl a k => if .shl a k = e then x else .shl (a.replace e x) k
  | .shr a k => if .shr a k = e then x else .shr (a.replace e x) k
  | .add a b => if .add a b = e then x else .add (a.replace e x) (b.replace e x)
  | .sub a b => if .sub a b = e then x else .sub (a.replace e x) (b.replace e x)
  | .mul a b => if .mul a b = e then x else .mul (a.replace e x) (b.replace e x)
  | .rotl a k => if .rotl a k = e then x else .rotl (a.replace e x) k
  | .rem a b => if .rem a b = e then x else .rem (a.replace e x) (b.replace e x)
  | .div a b => if .div a b = e then x else .div (a.replace e x) (b.replace e x)
  | .shlBy a b => if .shlBy a b = e then x else .shlBy (a.replace e x) (b.replace e x)
  | .shrBy a b => if .shrBy a b = e then x else .shrBy (a.replace e x) (b.replace e x)
  | .select op a b t f =>
    if .select op a b t f = e then x
    else .select op (a.replace e x) (b.replace e x) (t.replace e x) (f.replace e x)

/-- A binding of a name that the expression does not read changes nothing. -/
theorem Expr.eval_cons_of_not_reads {t : String} {mu : Bool} {v : BitVec 32} (env : Env) :
    ∀ r : Expr, r.reads t = false → r.eval ((t, mu, v) :: env) = r.eval env
  | .var n, h => by
    have hne : t ≠ n := fun h' => by simp [Expr.reads, h'] at h
    simp [Expr.eval, Env.lookup, hne]
  | .lit _, _ => rfl
  | .xor a b, h | .and a b, h | .or a b, h | .add a b, h | .sub a b, h | .mul a b, h | .rem a b, h
  | .div a b, h | .shlBy a b, h | .shrBy a b, h => by
    simp only [Expr.reads, Bool.or_eq_false_iff] at h
    simp only [Expr.eval, Expr.eval_cons_of_not_reads env a h.1, Expr.eval_cons_of_not_reads env b h.2]
  | .not a, h | .shl a _, h | .shr a _, h | .rotl a _, h => by
    simp only [Expr.reads] at h
    simp only [Expr.eval, Expr.eval_cons_of_not_reads env a h]
  | .select _ a b t' f, h => by
    simp only [Expr.reads, Bool.or_eq_false_iff] at h
    simp only [Expr.eval, Expr.eval_cons_of_not_reads env a h.1.1.1,
      Expr.eval_cons_of_not_reads env b h.1.1.2, Expr.eval_cons_of_not_reads env t' h.1.2,
      Expr.eval_cons_of_not_reads env f h.2]

/-- Where `e` has the value `v`, a variable `t` bound to `v` has the value of `e`. -/
theorem Expr.eval_replace_hit {e r : Expr} {t : String} {v : BitVec 32} {env : Env} (mu : Bool)
    (he : e.eval env = some v) (h : r = e) : (Expr.var t).eval ((t, mu, v) :: env) = r.eval env := by
  rw [h, he]
  simp [Expr.eval, Env.lookup]

/-- Where `e` has the value `v`, replacing `e` by a variable `t` bound to `v` keeps the value
of an expression that does not read `t`. -/
theorem Expr.eval_replace {e : Expr} {t : String} {v : BitVec 32} (env : Env) (mu : Bool)
    (he : e.eval env = some v) :
    ∀ r : Expr, r.reads t = false → (r.replace e (.var t)).eval ((t, mu, v) :: env) = r.eval env
  | .var n, hr => by
    simp only [Expr.replace]
    split
    · next h => exact Expr.eval_replace_hit mu he h
    · exact Expr.eval_cons_of_not_reads env (.var n) hr
  | .lit w, _ => by
    simp only [Expr.replace]
    split
    · next h => exact Expr.eval_replace_hit mu he h
    · rfl
  | .xor a b, hr => by
    simp only [Expr.replace]
    split
    · next h => exact Expr.eval_replace_hit mu he h
    · simp only [Expr.reads, Bool.or_eq_false_iff] at hr
      simp only [Expr.eval, Expr.eval_replace env mu he a hr.1, Expr.eval_replace env mu he b hr.2]
  | .and a b, hr => by
    simp only [Expr.replace]
    split
    · next h => exact Expr.eval_replace_hit mu he h
    · simp only [Expr.reads, Bool.or_eq_false_iff] at hr
      simp only [Expr.eval, Expr.eval_replace env mu he a hr.1, Expr.eval_replace env mu he b hr.2]
  | .or a b, hr => by
    simp only [Expr.replace]
    split
    · next h => exact Expr.eval_replace_hit mu he h
    · simp only [Expr.reads, Bool.or_eq_false_iff] at hr
      simp only [Expr.eval, Expr.eval_replace env mu he a hr.1, Expr.eval_replace env mu he b hr.2]
  | .not a, hr => by
    simp only [Expr.replace]
    split
    · next h => exact Expr.eval_replace_hit mu he h
    · simp only [Expr.reads] at hr
      simp only [Expr.eval, Expr.eval_replace env mu he a hr]
  | .add a b, hr => by
    simp only [Expr.replace]
    split
    · next h => exact Expr.eval_replace_hit mu he h
    · simp only [Expr.reads, Bool.or_eq_false_iff] at hr
      simp only [Expr.eval, Expr.eval_replace env mu he a hr.1, Expr.eval_replace env mu he b hr.2]
  | .sub a b, hr => by
    simp only [Expr.replace]
    split
    · next h => exact Expr.eval_replace_hit mu he h
    · simp only [Expr.reads, Bool.or_eq_false_iff] at hr
      simp only [Expr.eval, Expr.eval_replace env mu he a hr.1, Expr.eval_replace env mu he b hr.2]
  | .mul a b, hr => by
    simp only [Expr.replace]
    split
    · next h => exact Expr.eval_replace_hit mu he h
    · simp only [Expr.reads, Bool.or_eq_false_iff] at hr
      simp only [Expr.eval, Expr.eval_replace env mu he a hr.1, Expr.eval_replace env mu he b hr.2]
  | .rem a b, hr | .div a b, hr | .shlBy a b, hr | .shrBy a b, hr => by
    simp only [Expr.replace]
    split
    · next h => exact Expr.eval_replace_hit mu he h
    · simp only [Expr.reads, Bool.or_eq_false_iff] at hr
      simp only [Expr.eval, Expr.eval_replace env mu he a hr.1, Expr.eval_replace env mu he b hr.2]
  | .shl a k, hr => by
    simp only [Expr.replace]
    split
    · next h => exact Expr.eval_replace_hit mu he h
    · simp only [Expr.reads] at hr
      simp only [Expr.eval, Expr.eval_replace env mu he a hr]
  | .shr a k, hr => by
    simp only [Expr.replace]
    split
    · next h => exact Expr.eval_replace_hit mu he h
    · simp only [Expr.reads] at hr
      simp only [Expr.eval, Expr.eval_replace env mu he a hr]
  | .rotl a k, hr => by
    simp only [Expr.replace]
    split
    · next h => exact Expr.eval_replace_hit mu he h
    · simp only [Expr.reads] at hr
      simp only [Expr.eval, Expr.eval_replace env mu he a hr]
  | .select op a b t' f, hr => by
    simp only [Expr.replace]
    split
    · next h => exact Expr.eval_replace_hit mu he h
    · simp only [Expr.reads, Bool.or_eq_false_iff] at hr
      simp only [Expr.eval, Expr.eval_replace env mu he a hr.1.1.1,
        Expr.eval_replace env mu he b hr.1.1.2, Expr.eval_replace env mu he t' hr.1.2,
        Expr.eval_replace env mu he f hr.2]

/-- Where `e` has no value, neither has an expression that contains it: every operand of
every operation is evaluated (a `select` evaluates all four). -/
theorem Expr.eval_eq_none_of_contains {e : Expr} {env : Env} (he : e.eval env = none) :
    ∀ r : Expr, r.contains e = true → r.eval env = none
  | .var n, hr | .lit n, hr => by
    simp only [Expr.contains, beq_iff_eq] at hr
    rw [hr, he]
  | .xor a b, hr | .and a b, hr | .or a b, hr | .add a b, hr | .sub a b, hr | .mul a b, hr | .rem a b, hr
  | .div a b, hr | .shlBy a b, hr | .shrBy a b, hr => by
    simp only [Expr.contains, Bool.or_eq_true, beq_iff_eq] at hr
    rcases hr with (h | h) | h
    · rw [h, he]
    · simp [Expr.eval, Expr.eval_eq_none_of_contains he a h]
    · cases a.eval env <;> simp [Expr.eval, Expr.eval_eq_none_of_contains he b h, *]
  | .not a, hr | .shl a _, hr | .shr a _, hr | .rotl a _, hr => by
    simp only [Expr.contains, Bool.or_eq_true, beq_iff_eq] at hr
    rcases hr with h | h
    · rw [h, he]
    · simp [Expr.eval, Expr.eval_eq_none_of_contains he a h]
  | .select op a b t' f, hr => by
    simp only [Expr.contains, Bool.or_eq_true, beq_iff_eq] at hr
    rcases hr with (((h | h) | h) | h) | h
    · rw [h, he]
    · simp [Expr.eval, Expr.eval_eq_none_of_contains he a h]
    · cases a.eval env <;> simp [Expr.eval, Expr.eval_eq_none_of_contains he b h, *]
    · cases a.eval env <;> cases b.eval env <;>
        simp [Expr.eval, Expr.eval_eq_none_of_contains he t' h, *]
    · cases a.eval env <;> cases b.eval env <;> cases t'.eval env <;>
        simp [Expr.eval, Expr.eval_eq_none_of_contains he f h, *]

/-- Replacing `e` by a variable `t` keeps the value of an expression that does not read `t`,
from an environment `env` to an environment `env'` that binds every other name as `env` does
and binds `t` to the value of `e` in `env`. -/
theorem Expr.eval_replace_of_lookup {e : Expr} {t : String} {v : BitVec 32} {env env' : Env}
    (hl : ∀ m, m ≠ t → env'.lookup m = env.lookup m) (ht : (env'.lookup t).map (·.2) = some v)
    (he : e.eval env = some v) :
    ∀ r : Expr, r.reads t = false → (r.replace e (.var t)).eval env' = r.eval env
  | .var n, hr => by
    simp only [Expr.replace]
    split
    · next h => rw [h, he]; exact ht
    · have hne : n ≠ t := fun h' => by simp [Expr.reads, h'] at hr
      simp only [Expr.eval, hl n hne]
  | .lit w, _ => by
    simp only [Expr.replace]
    split
    · next h => rw [h, he]; exact ht
    · rfl
  | .xor a b, hr | .and a b, hr | .or a b, hr | .add a b, hr | .sub a b, hr | .mul a b, hr | .rem a b, hr
  | .div a b, hr | .shlBy a b, hr | .shrBy a b, hr => by
    simp only [Expr.replace]
    split
    · next h => rw [h, he]; exact ht
    · simp only [Expr.reads, Bool.or_eq_false_iff] at hr
      simp only [Expr.eval, Expr.eval_replace_of_lookup hl ht he a hr.1,
        Expr.eval_replace_of_lookup hl ht he b hr.2]
  | .not a, hr | .shl a _, hr | .shr a _, hr | .rotl a _, hr => by
    simp only [Expr.replace]
    split
    · next h => rw [h, he]; exact ht
    · simp only [Expr.reads] at hr
      simp only [Expr.eval, Expr.eval_replace_of_lookup hl ht he a hr]
  | .select op a b t' f, hr => by
    simp only [Expr.replace]
    split
    · next h => rw [h, he]; exact ht
    · simp only [Expr.reads, Bool.or_eq_false_iff] at hr
      simp only [Expr.eval, Expr.eval_replace_of_lookup hl ht he a hr.1.1.1,
        Expr.eval_replace_of_lookup hl ht he b hr.1.1.2, Expr.eval_replace_of_lookup hl ht he t' hr.1.2,
        Expr.eval_replace_of_lookup hl ht he f hr.2]

/-! ## Declarations after the last assignment or loop

Sharing rewrites the results and the declarations at the end of the body, after its last
statement that is not a declaration. Those declarations run one after the other, each once,
and nothing assigns a variable among them, so an expression has the same value at each of
them as long as no declaration in between declares a name that it reads. The statements
before them (assignments, loops and the declarations among them) are not rewritten: a
variable that an assignment or a loop changes would make the value of an expression differ
between two places. -/

/-- The statements of a list of declarations. -/
def declStmts (ds : List (String × Expr)) : List Stmt := ds.map fun d => .decl d.1 d.2

/-- A body split into the statements up to its last statement that is not a declaration,
and the declarations after it (`splitDecls_eq`). -/
def splitDecls : List Stmt → List Stmt × List (String × Expr)
  | [] => ([], [])
  | .decl n x :: ss =>
    match splitDecls ss with
    | ([], ds) => ([], (n, x) :: ds)
    | (s :: pre, ds) => (.decl n x :: s :: pre, ds)
  | .assign n x :: ss => (.assign n x :: (splitDecls ss).1, (splitDecls ss).2)
  | .loop i c body :: ss => (.loop i c body :: (splitDecls ss).1, (splitDecls ss).2)

theorem splitDecls_eq : ∀ ss : List Stmt, (splitDecls ss).1 ++ declStmts (splitDecls ss).2 = ss
  | [] => rfl
  | .decl n x :: ss => by
    have ih := splitDecls_eq ss
    simp only [splitDecls]
    split
    · next ds h => simp only [h, List.nil_append] at ih; simp only [declStmts] at ih ⊢; simp [ih]
    · next s pre ds h => simp only [h] at ih; simp [ih]
  | .assign _ _ :: ss | .loop _ _ _ :: ss => by
    simp [splitDecls, splitDecls_eq ss]

/-- The values of the results `rs` after the declarations `ds`, from `env`. -/
def declsEval (env : Env) (ds : List (String × Expr)) (rs : List Expr) : Option (List (BitVec 32)) :=
  (execStmts env (declStmts ds)).bind fun env' => rs.mapM (·.eval env')

theorem declsEval_nil (env : Env) (rs : List Expr) : declsEval env [] rs = rs.mapM (·.eval env) := rfl

theorem declsEval_cons (env : Env) (n : String) (x : Expr) (ds : List (String × Expr)) (rs : List Expr) :
    declsEval env ((n, x) :: ds) rs = (x.eval env).bind fun v => declsEval ((n, true, v) :: env) ds rs := by
  simp only [declsEval, declStmts, List.map_cons, execStmts, Stmt.exec]
  cases x.eval env <;> rfl

/-- The value of a program whose body is `pre` followed by the declarations `ds`. -/
theorem ArrayProgram.eval_of_body (p : ArrayProgram) (pre : List Stmt) (ds : List (String × Expr))
    (hb : p.body = pre ++ declStmts ds) (args : List (BitVec 32)) :
    p.eval args = if p.params.Nodup ∧ args.length = p.params.length then
      (execStmts (paramEnv p.params args) pre).bind fun env => declsEval env ds p.results
    else none := by
  simp only [ArrayProgram.eval, hb, execStmts_append, declsEval]
  split
  · cases execStmts (paramEnv p.params args) pre <;> rfl
  · rfl

/-- The declarations and results with `e` replaced by `t`, from an environment where `t` has
the value of `e` (and every other name the value it has without `t`), have the values of the
original ones, provided that no declaration declares `t` or a name that `e` reads, and that
nothing reads `t`. -/
theorem declsEval_replace {e : Expr} {t : String} {v : BitVec 32} :
    ∀ (ds : List (String × Expr)) (rs : List Expr) (env env' : Env),
      (∀ m, m ≠ t → env'.lookup m = env.lookup m) → (env'.lookup t).map (·.2) = some v →
      e.eval env = some v →
      (∀ d ∈ ds, d.1 ≠ t ∧ d.2.reads t = false ∧ e.reads d.1 = false) →
      (∀ r ∈ rs, r.reads t = false) →
      declsEval env' (ds.map fun d => (d.1, d.2.replace e (.var t))) (rs.map (·.replace e (.var t))) =
        declsEval env ds rs
  | [], rs, env, env', hl, ht, he, _, hr => by
    simp only [List.map_nil, declsEval_nil]
    exact mapM_map_congr rs fun r hm => Expr.eval_replace_of_lookup hl ht he r (hr r hm)
  | (n, x) :: ds, rs, env, env', hl, ht, he, hd, hr => by
    obtain ⟨hnt, hxt, hen⟩ := hd (n, x) (List.mem_cons_self ..)
    simp only [List.map_cons, declsEval_cons, Expr.eval_replace_of_lookup hl ht he x hxt]
    cases x.eval env with
    | none => rfl
    | some w =>
      refine declsEval_replace (v := v) ds rs _ _ ?_ ?_ ?_ (fun d hm => hd d (List.mem_cons_of_mem _ hm)) hr
      · intro m hm
        by_cases h : n = m
        · simp [Env.lookup, h]
        · simp [Env.lookup, h, hl m hm]
      · simp [Env.lookup, hnt, ht]
      · rw [Expr.eval_cons_of_not_reads env e hen]; exact he

/-- `e` computed once, by a declaration `t = e` before the first declaration of `ds` whose
expression contains `e` (or after all of them, if only the results `rs` contain it), and read
from `t` by every later declaration and every result in place of `e`. `none` if neither a
declaration nor a result contains `e`, or if a declaration from the inserted one on declares
a name that `e` reads, so that `e` would have another value there. -/
def shareBlock (e : Expr) (t : String) : List (String × Expr) → List Expr →
    Option (List (String × Expr) × List Expr)
  | [], rs =>
    if rs.any (·.contains e) then some ([(t, e)], rs.map (·.replace e (.var t))) else none
  | (n, x) :: ds, rs =>
    if x.contains e then
      if ((n, x) :: ds).all (fun d => !e.reads d.1) then
        some ((t, e) :: ((n, x) :: ds).map (fun d => (d.1, d.2.replace e (.var t))),
          rs.map (·.replace e (.var t)))
      else none
    else (shareBlock e t ds rs).map fun r => ((n, x) :: r.1, r.2)

/-- Sharing keeps the values, provided that `e` does not read `t`, that no declaration
declares `t`, and that no declaration or result reads `t`. Where `e` has no value, the first
declaration or result that contains it has none either: both have no value. -/
theorem declsEval_shareBlock (e : Expr) (t : String) (he : e.reads t = false) :
    ∀ (ds : List (String × Expr)) (rs : List Expr) (r : List (String × Expr) × List Expr) (env : Env),
      (∀ d ∈ ds, d.1 ≠ t ∧ d.2.reads t = false) → (∀ r ∈ rs, r.reads t = false) →
      shareBlock e t ds rs = some r → declsEval env r.1 r.2 = declsEval env ds rs
  | [], rs, r, env, _, hr, h => by
    simp only [shareBlock] at h
    split at h
    · next hc =>
      cases h
      simp only [List.any_eq_true] at hc
      obtain ⟨x, hxm, hxc⟩ := hc
      rw [declsEval_cons]
      cases hv : e.eval env with
      | none =>
        rw [declsEval_nil, mapM_eq_none_of_mem rs x hxm (Expr.eval_eq_none_of_contains hv x hxc)]
        rfl
      | some v =>
        exact declsEval_replace (e := e) (t := t) [] rs env _ (fun m hm => by simp [Env.lookup, Ne.symm hm])
          (by simp [Env.lookup]) hv (by simp) hr
    · cases h
  | (n, x) :: ds, rs, r, env, hd, hr, h => by
    simp only [shareBlock] at h
    split at h
    · next hc =>
      split at h
      · next hg =>
        cases h
        simp only [List.all_eq_true, Bool.not_eq_true'] at hg
        rw [declsEval_cons]
        cases hv : e.eval env with
        | none =>
          rw [declsEval_cons, Expr.eval_eq_none_of_contains hv x hc]
          rfl
        | some v =>
          exact declsEval_replace ((n, x) :: ds) rs env _
            (fun m hm => by simp [Env.lookup, Ne.symm hm]) (by simp [Env.lookup]) hv
            (fun d hm => ⟨(hd d hm).1, (hd d hm).2, hg d hm⟩) hr
      · cases h
    · cases h' : shareBlock e t ds rs with
      | none => simp [h'] at h
      | some r' =>
        simp only [h', Option.map_some, Option.some.injEq] at h
        subst h
        simp only [declsEval_cons]
        congr 1
        funext v
        exact declsEval_shareBlock e t he ds rs r' _ (fun d hm => hd d (List.mem_cons_of_mem _ hm)) hr h'

/-! ## The passes on programs with several result words -/

/-- `e` computed once by a declaration `t = e`, inserted among the declarations at the end of
the body (`splitDecls`) before the first one that contains `e`, or after them, and read from
`t` in place of `e` by the declarations after it and by the results (`shareBlock`); if `e`
does not read `t`, no declaration there declares or reads `t`, and no result reads `t`. The
program unchanged otherwise. -/
def ArrayProgram.share (p : ArrayProgram) (e : Expr) (t : String) : ArrayProgram :=
  if !e.reads t && (splitDecls p.body).2.all (fun d => d.1 != t && !d.2.reads t) &&
      p.results.all (!·.reads t) then
    match shareBlock e t (splitDecls p.body).2 p.results with
    | some r => ⟨p.params, (splitDecls p.body).1 ++ declStmts r.1, r.2⟩
    | none => p
  else p

theorem ArrayProgram.eval_share (p : ArrayProgram) (e : Expr) (t : String) (args : List (BitVec 32)) :
    (p.share e t).eval args = p.eval args := by
  unfold ArrayProgram.share
  split
  · next h =>
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
    split
    · next r hr =>
      rw [ArrayProgram.eval_of_body _ (splitDecls p.body).1 r.1 rfl,
        ArrayProgram.eval_of_body p _ _ (splitDecls_eq p.body).symm]
      simp only
      split
      · congr 1
        funext env
        exact declsEval_shareBlock e t h.1.1 _ _ r env (fun d hm => h.1.2 d hm) h.2 hr
      · rfl
    · rfl
  · rfl

/-- The name bound by the `k`-th shared subexpression. -/
def shareName (k : Nat) : String := "cse_" ++ toString k

/-- The non-leaf subexpressions that occur at least twice among `rs`, each once, largest
first, and among those of the same size in the order of their first occurrence
(`Array.insertionSort` is stable). -/
def shareCandidates (rs : List Expr) : List Expr :=
  let all := rs.flatMap Expr.subterms
  ((all.eraseDups.filter (fun e => 2 ≤ all.count e)).toArray.insertionSort
    (fun a b => b.ops < a.ops)).toList

/-- The expressions that sharing rewrites: those of the declarations at the end of the body
(`splitDecls`), and the results. -/
def ArrayProgram.shareable (p : ArrayProgram) : List Expr :=
  (splitDecls p.body).2.map (·.2) ++ p.results

/-- Repeatedly share the first candidate whose sharing gives a checked program, binding the
names `shareName k`, `shareName (k + 1)`, ...; at most `fuel` times. The candidates are taken
from the declarations at the end of the body and the results (`shareable`), including the
declarations that earlier sharings inserted, so a subexpression of a shared expression is
shared too. Returns the program and the names bound, in order. -/
def ArrayProgram.shareAll (p : ArrayProgram) (k : Nat) : Nat → ArrayProgram × List String
  | 0 => (p, [])
  | fuel + 1 =>
    let t := shareName k
    match (shareCandidates p.shareable).find? (fun e => (p.share e t).checked && p.share e t != p) with
    | some e =>
      let r := (p.share e t).shareAll (k + 1) fuel
      (r.1, t :: r.2)
    | none => (p, [])

theorem ArrayProgram.eval_shareAll (args : List (BitVec 32)) :
    ∀ (fuel : Nat) (p : ArrayProgram) (k : Nat), (p.shareAll k fuel).1.eval args = p.eval args
  | 0, _, _ => rfl
  | fuel + 1, p, k => by
    simp only [ArrayProgram.shareAll]
    split
    · next e _ => rw [ArrayProgram.eval_shareAll args fuel, ArrayProgram.eval_share]
    · rfl

theorem ArrayProgram.checked_shareAll :
    ∀ (fuel : Nat) (p : ArrayProgram) (k : Nat), p.checked = true → (p.shareAll k fuel).1.checked = true
  | 0, _, _, h => h
  | fuel + 1, p, k, h => by
    simp only [ArrayProgram.shareAll]
    split
    · next e he =>
      have := List.find?_some he
      simp only [Bool.and_eq_true] at this
      exact ArrayProgram.checked_shareAll fuel _ _ this.1
    · exact h

theorem shareBlock_length (e : Expr) (t : String) :
    ∀ (ds : List (String × Expr)) (rs : List Expr) (r : List (String × Expr) × List Expr),
      shareBlock e t ds rs = some r → r.2.length = rs.length
  | [], rs, r, h => by
    simp only [shareBlock] at h
    split at h
    · cases h; simp
    · cases h
  | (n, x) :: ds, rs, r, h => by
    simp only [shareBlock] at h
    split at h
    · split at h
      · cases h; simp
      · cases h
    · cases h' : shareBlock e t ds rs with
      | none => simp [h'] at h
      | some r' =>
        simp only [h', Option.map_some, Option.some.injEq] at h
        subst h
        exact shareBlock_length e t ds rs r' h'

theorem ArrayProgram.length_share (p : ArrayProgram) (e : Expr) (t : String) :
    (p.share e t).results.length = p.results.length := by
  unfold ArrayProgram.share
  split
  · split
    · next r hr => exact shareBlock_length e t _ _ r hr
    · rfl
  · rfl

/-! ## The rewrite and its record -/

/-- What a rewrite applied: the number of operations folded into literals, the names bound
to shared subexpressions, in the order of their declarations in the rewritten program, and the
number of polynomials written in Horner's form (`Evidentc.Ir.Horner`; `0` for the rewrites
of `f32` and indexed programs, which do not apply it). -/
structure Log where
  folded : Nat := 0
  shared : List String := []
  horner : Nat := 0
  deriving Repr, DecidableEq

/-- Folding of the body and the results. -/
def ArrayProgram.foldConstants (p : ArrayProgram) : ArrayProgram :=
  ⟨p.params, foldStmts p.body, p.results.map Expr.fold⟩

/-- The number of operations that `foldConstants` folds. -/
def ArrayProgram.foldCount (p : ArrayProgram) : Nat :=
  foldStmtsCount p.body + (p.results.map fun e => e.ops - e.fold.ops).sum

theorem ArrayProgram.eval_foldConstants (p : ArrayProgram) (args : List (BitVec 32)) :
    p.foldConstants.eval args = p.eval args := by
  simp only [ArrayProgram.eval, ArrayProgram.foldConstants, execStmts_foldStmts]
  split
  · congr 1
    funext env
    exact mapM_map_congr p.results fun e _ => Expr.eval_fold env e
  · rfl

/-! ## Horner's form -/

/-- Horner's form (`Expr.horner`) in the body and the results. -/
def ArrayProgram.hornerForm (p : ArrayProgram) : ArrayProgram :=
  ⟨p.params, hornerStmts p.body, p.results.map Expr.horner⟩

/-- The number of subexpressions that `hornerForm` writes in Horner's form. -/
def ArrayProgram.hornerCount (p : ArrayProgram) : Nat :=
  hornerStmtsCount p.body + (p.results.map Expr.hornerCount).sum

theorem ArrayProgram.eval_hornerForm (p : ArrayProgram) (args : List (BitVec 32)) :
    p.hornerForm.eval args = p.eval args := by
  simp only [ArrayProgram.eval, ArrayProgram.hornerForm, execStmts_hornerStmts]
  split
  · congr 1
    funext env
    exact mapM_map_congr p.results fun e _ => Expr.eval_horner env e
  · rfl

/-- `a` is below `b` in the static cost measure (`Evidentc.Cost`): no kind of operation is
counted more often in `a` than in `b`, in `static` or in `per_call`, and some kind less often. -/
def costBelow (a b : Cost.FnCost) : Bool :=
  Cost.Op.all.all (fun op => Cost.count a.static op ≤ Cost.count b.static op &&
    Cost.count a.tally.ops op ≤ Cost.count b.tally.ops op) &&
  Cost.Op.all.any (fun op => Cost.count a.static op < Cost.count b.static op ||
    Cost.count a.tally.ops op < Cost.count b.tally.ops op)

/-- The functions lowered from `q` are below those lowered from `p` in the static cost measure,
in Rust and in WGSL (`costBelow`, on the lowerings as arrays; the name does not change the
counts). -/
def ArrayProgram.cheaper (q p : ArrayProgram) : Bool :=
  costBelow (Cost.ofRustArray (q.toRust "f")) (Cost.ofRustArray (p.toRust "f")) &&
    costBelow (Cost.ofWgslArray (q.toWgsl "f")) (Cost.ofWgslArray (p.toWgsl "f"))

/-! ## Sharing, after Horner's form where it is cheaper -/

/-- Sharing (`shareAll`, bounded by the number of non-leaf subexpressions of the expressions it
rewrites, `shareable`, which each sharing decreases), and the bound names in the order of their
declarations in the rewritten body, which is the order in which the lowered code declares
them; a name bound later may be declared earlier, when its expression is part of an
expression shared before. -/
def ArrayProgram.shared (p : ArrayProgram) : ArrayProgram × List String :=
  let r := p.shareAll 0 (p.shareable.flatMap Expr.subterms).length
  (r.1, (declNames r.1.body).filter r.2.contains)

/-- Sharing, after Horner's form where that gives a cheaper program: the program in Horner's
form (`hornerForm`) is kept if it is checked, Horner's form applies somewhere, and, after
sharing, its lowered functions are below those of the program shared without it in the static
cost measure (`cheaper`); otherwise the program is shared as it is. Sharing is compared after
the fact because Horner's form removes the powers of the variable, which sharing could have
computed once for other expressions too. With the bound names, and the number of
subexpressions written in Horner's form (`0` where it is not kept). -/
def ArrayProgram.shareHorner (p : ArrayProgram) : ArrayProgram × List String × Nat :=
  let r := p.shared
  if 0 < p.hornerCount && p.hornerForm.checked then
    let r2 := p.hornerForm.shared
    if r2.1.cheaper r.1 then (r2.1, r2.2, p.hornerCount) else (r.1, r.2, 0)
  else (r.1, r.2, 0)

theorem ArrayProgram.eval_shareHorner (p : ArrayProgram) (args : List (BitVec 32)) :
    p.shareHorner.1.eval args = p.eval args := by
  simp only [ArrayProgram.shareHorner]
  split
  · by_cases hc : p.hornerForm.shared.fst.cheaper p.shared.fst = true
    · rw [if_pos hc]; simp only [ArrayProgram.shared]
      rw [ArrayProgram.eval_shareAll, ArrayProgram.eval_hornerForm]
    · rw [if_neg hc]; simp only [ArrayProgram.shared]; rw [ArrayProgram.eval_shareAll]
  · simp only [ArrayProgram.shared]; rw [ArrayProgram.eval_shareAll]

theorem ArrayProgram.checked_shareHorner (p : ArrayProgram) (h : p.checked = true) :
    p.shareHorner.1.checked = true := by
  simp only [ArrayProgram.shareHorner]
  split
  · next hh =>
    simp only [Bool.and_eq_true] at hh
    by_cases hc : p.hornerForm.shared.fst.cheaper p.shared.fst = true
    · rw [if_pos hc]; simp only [ArrayProgram.shared]; exact ArrayProgram.checked_shareAll _ _ _ hh.2
    · rw [if_neg hc]; simp only [ArrayProgram.shared]; exact ArrayProgram.checked_shareAll _ _ _ h
  · simp only [ArrayProgram.shared]; exact ArrayProgram.checked_shareAll _ _ _ h

/-- The rewrite and its record, computed together: folding, kept if the result is checked,
then sharing, after Horner's form where that is cheaper (`shareHorner`). Use
`ArrayProgram.rewrite`. -/
def ArrayProgram.rewriteCore (p : ArrayProgram) : ArrayProgram × Log :=
  let (p1, n) := if p.foldConstants.checked then (p.foldConstants, p.foldCount) else (p, 0)
  let r := p1.shareHorner
  (r.1, ⟨n, r.2.1, r.2.2⟩)

/-- The rewritten program (`rewriteCore`), as a definition of its own: see `rewrite`. -/
def ArrayProgram.rewritten (p : ArrayProgram) : ArrayProgram := p.rewriteCore.1

/-- The rewrite (`rewriteCore`): the rewritten program and the record of what it applied.

The pair is a constructor whose first component is `p.rewritten`, a constant applied to `p`,
so that `p.rewrite.1` reduces to `p.rewritten` without evaluating the rewrite. A program named
by `def q := p.rewrite.1` (or `abbrev`) then unfolds to the same term as `p.rewrite.1` in a
few steps, and the kernel checks a theorem about `q` proven by a theorem about `p.rewrite.1`
(`rewrite_checked`, `rewrite_eval`, ...) without running the rewrite. Were the pair the result
of the computation itself (`rewriteCore`), the kernel would compare `q` with `p.rewrite.1` by
reducing the projection, that is, by evaluating the whole rewrite: for a program with 18
`u32` products (two `u64` products of `Evidentc.Ir.U64`, as in experiments/splitmix64) that
ran out of 8 GB (Lean v4.19.0 on x86_64 Linux, a run by hand). In compiled code, the rewrite is computed once per component
that is used. -/
def ArrayProgram.rewrite (p : ArrayProgram) : ArrayProgram × Log :=
  (p.rewritten, p.rewriteCore.2)

/-- The rewritten program returns what the program returns, on every list of arguments. -/
theorem ArrayProgram.rewrite_eval (p : ArrayProgram) (args : List (BitVec 32)) :
    p.rewrite.1.eval args = p.eval args := by
  simp only [ArrayProgram.rewrite, ArrayProgram.rewritten, ArrayProgram.rewriteCore]
  split
  · rw [ArrayProgram.eval_shareHorner, ArrayProgram.eval_foldConstants]
  · rw [ArrayProgram.eval_shareHorner]

/-- A checked program stays checked. -/
theorem ArrayProgram.rewrite_checked (p : ArrayProgram) (h : p.checked = true) :
    p.rewrite.1.checked = true := by
  simp only [ArrayProgram.rewrite, ArrayProgram.rewritten, ArrayProgram.rewriteCore]
  split
  · next hf => exact ArrayProgram.checked_shareHorner _ hf
  · exact ArrayProgram.checked_shareHorner _ h

/-- The rewrite keeps the number of results. -/
theorem ArrayProgram.length_shareAll :
    ∀ (fuel : Nat) (p : ArrayProgram) (k : Nat), (p.shareAll k fuel).1.results.length = p.results.length
  | 0, _, _ => rfl
  | fuel + 1, p, k => by
    simp only [ArrayProgram.shareAll]
    split
    · rw [ArrayProgram.length_shareAll, ArrayProgram.length_share]
    · rfl

theorem ArrayProgram.length_shareHorner (p : ArrayProgram) :
    p.shareHorner.1.results.length = p.results.length := by
  simp only [ArrayProgram.shareHorner]
  split
  · by_cases hc : p.hornerForm.shared.fst.cheaper p.shared.fst = true
    · rw [if_pos hc]; simp only [ArrayProgram.shared]
      rw [ArrayProgram.length_shareAll]; simp [ArrayProgram.hornerForm]
    · rw [if_neg hc]; simp only [ArrayProgram.shared]; rw [ArrayProgram.length_shareAll]
  · simp only [ArrayProgram.shared]; rw [ArrayProgram.length_shareAll]

theorem ArrayProgram.length_rewrite (p : ArrayProgram) : p.rewrite.1.results.length = p.results.length := by
  simp only [ArrayProgram.rewrite, ArrayProgram.rewritten, ArrayProgram.rewriteCore]
  split
  · rw [ArrayProgram.length_shareHorner]; simp [ArrayProgram.foldConstants]
  · rw [ArrayProgram.length_shareHorner]

/-- Composed with the checked lowering: the Rust function lowered from the rewritten program
returns what the original program returns. -/
theorem ArrayProgram.rewrite_toRust?_eval (name : String) (p : ArrayProgram) (f : Rust.ArrayFnDef)
    (hf : p.rewrite.1.toRust? name = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args := by
  rw [Ir.ArrayProgram.toRust?_eval name _ f hf, ArrayProgram.rewrite_eval]

/-- Composed with the checked lowering: the WGSL function lowered from the rewritten program
returns what the original program returns. -/
theorem ArrayProgram.rewrite_toWgsl?_eval (name : String) (p : ArrayProgram) (f : Wgsl.ArrayFnDef)
    (hf : p.rewrite.1.toWgsl? name = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args := by
  rw [Ir.ArrayProgram.toWgsl?_eval name _ f hf, ArrayProgram.rewrite_eval]

/-! ## Programs with one result -/

/-- The program with its result as the only result word. -/
def Program.toArray (p : Program) : ArrayProgram := ⟨p.params, p.body, [p.result]⟩

theorem Program.toArray_eval (p : Program) (args : List (BitVec 32)) :
    p.toArray.eval args = (p.eval args).map ([·]) := by
  by_cases hc : p.params.Nodup ∧ args.length = p.params.length
  · simp only [ArrayProgram.eval, Program.eval, Program.toArray, hc, and_self, ↓reduceIte]
    cases execStmts (paramEnv p.params args) p.body with
    | none => rfl
    | some env =>
      simp only [Option.bind_eq_bind, Option.bind_some, List.mapM_cons, List.mapM_nil]
      cases p.result.eval env <;> rfl
  · simp only [ArrayProgram.eval, Program.eval, Program.toArray, hc, ↓reduceIte]; rfl

/-- The rewrite of the program with the one result (`ArrayProgram.rewrite`), kept if it is
checked, and its record, computed together. Use `Program.rewrite`. -/
def Program.rewriteCore (p : Program) : Program × Log :=
  let r := p.toArray.rewrite
  match r.1.results with
  | [x] =>
    let q : Program := ⟨r.1.params, r.1.body, x⟩
    if q.checked then (q, r.2) else (p, {})
  | _ => (p, {})

/-- The rewritten program (`rewriteCore`), as a definition of its own: see `rewrite`. -/
def Program.rewritten (p : Program) : Program := p.rewriteCore.1

/-- The rewrite (`rewriteCore`): the rewritten program and the record of what it applied. As
for `ArrayProgram.rewrite`, the first component is the constant `p.rewritten`, so that a
program named by `def q := p.rewrite.1` unfolds to `p.rewrite.1` in a few steps, and the
kernel checks a theorem about `q` proven by `rewrite_checked` or `rewrite_eval` without
evaluating the rewrite (`Evidentc.Ir.U64.mixHiRewritten_checked`). -/
def Program.rewrite (p : Program) : Program × Log :=
  (p.rewritten, p.rewriteCore.2)

theorem Program.rewrite_eval (p : Program) (args : List (BitVec 32)) :
    p.rewrite.1.eval args = p.eval args := by
  simp only [Program.rewrite, Program.rewritten, Program.rewriteCore]
  split
  · next x hx =>
    split
    · have h1 := Program.toArray_eval ⟨p.toArray.rewrite.1.params, p.toArray.rewrite.1.body, x⟩ args
      have h2 : (Program.toArray ⟨p.toArray.rewrite.1.params, p.toArray.rewrite.1.body, x⟩) =
          p.toArray.rewrite.1 := by
        simp only [Program.toArray, ← hx]
      rw [h2, ArrayProgram.rewrite_eval, Program.toArray_eval] at h1
      cases ha : p.eval args <;>
        cases hb : (Program.eval ⟨p.toArray.rewrite.1.params, p.toArray.rewrite.1.body, x⟩ args) <;>
        simp_all
    · rfl
  · rfl

theorem Program.rewrite_checked (p : Program) (h : p.checked = true) : p.rewrite.1.checked = true := by
  simp only [Program.rewrite, Program.rewritten, Program.rewriteCore]
  split
  · split
    · next hq => exact hq
    · exact h
  · exact h

theorem Program.rewrite_toRust?_eval (name : String) (p : Program) (f : Rust.U32FnDef)
    (hf : p.rewrite.1.toRust? name = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args := by
  rw [Ir.Program.toRust?_eval name _ f hf, Program.rewrite_eval]

theorem Program.rewrite_toWgsl?_eval (name : String) (p : Program) (f : Wgsl.U32FnDef)
    (hf : p.rewrite.1.toWgsl? name = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args := by
  rw [Ir.Program.toWgsl?_eval name _ f hf, Program.rewrite_eval]

/-! ## The record in the manifest -/

/-- The record of one function as an inline object: the number of operations folded
(`fold_constants`), the number of subexpressions shared (`share_subexpression`) and the names
bound to them (`bound`), and, only where Horner's form was kept, the number of subexpressions
written in it (`horner`), so that the record of a function without it is as before. -/
def Log.json (l : Log) : String :=
  Json.inlineObject ([("fold_constants", toString l.folded),
    ("share_subexpression", toString l.shared.length),
    ("bound", "[" ++ ", ".intercalate (l.shared.map Json.str) ++ "]")] ++
    if l.horner = 0 then [] else [("horner", toString l.horner)])

/-- What the record means, written into it. -/
def Log.note : String :=
  "rewrites applied before lowering (Evidentc.Ir.Rewrite), each proven to keep the value of the program on every list of arguments in BitVec 32 (Evidentc.Ir.ArrayProgram.rewrite_eval, Evidentc.Ir.Program.rewrite_eval): fold_constants, the operations whose operands are all literals replaced by the literal of their value; share_subexpression, the subexpressions that occur more than once in the results and the declarations after the last assignment or loop computed once, by a declaration of the names in bound, listed in the order of their declarations"

/-- What the member `horner` of the record means, appended to `Log.note` where a function has it. -/
def Log.hornerNote : String :=
  "; horner, the polynomials in one variable (sums and products of the variable and literals, with wrapping arithmetic) written in Horner's form, x * (...) + c, with the coefficients computed in BitVec 32 (Evidentc.Ir.Expr.eval_horner), kept only where, after sharing, no kind of operation counts more and one kind counts fewer in the Rust and the WGSL lowering, both statically and per call (Evidentc.Ir.ArrayProgram.shareHorner); for a polynomial of degree one this only collects like terms; absent where none was"

/-- The manifest member `rewrites` at nesting depth `depth`: the note, then one line per
function, in the order given. -/
def Log.manifestMember (depth : Nat) (fns : List (String × Log)) : String :=
  let note := if fns.any (·.2.horner != 0) then Log.note ++ Log.hornerNote else Log.note
  Json.objectLines depth (("note", Json.str note) :: fns.map fun (n, l) => (n, l.json))

/-! ## Checks on small programs -/

-- Folding: an operation of literals becomes a literal, and nothing else changes.
#guard (Expr.xor (.var "a") (.xor (.lit 5) (.lit 3))).fold = .xor (.var "a") (.lit 6)
#guard (Expr.and (.var "a") (.or (.lit 5) (.not (.lit 0xFFFFFFF0)))).fold =
  .and (.var "a") (.lit 0xF)
#guard (Expr.select .lt (.lit 1) (.lit 2) (.lit 7) (.lit 9)).fold = .lit 7
#guard (Expr.rem (.var "a") (.lit 0)).fold = .rem (.var "a") (.lit 0)
#guard (Expr.div (.lit 100) (.lit 7)).fold = .lit 14
#guard (Expr.div (.lit 100) (.lit 0)).fold = .lit 0
#guard (Expr.shlBy (.var "a") (.and (.lit 35) (.lit 31))).fold = .shlBy (.var "a") (.lit 3)
#guard (Expr.shrBy (.lit 0x80) (.lit 33)).fold = .lit 0
#guard (Expr.xor (.var "a") (.var "a")).fold = .xor (.var "a") (.var "a")

-- Sharing: `a * 5` occurs in both results; it is computed once.
private def twice : ArrayProgram :=
  ⟨["a", "b"], [], [.xor (.mul (.var "a") (.lit 5)) (.var "b"), .rotl (.mul (.var "a") (.lit 5)) 7]⟩

#guard twice.rewrite =
  (⟨["a", "b"], [.decl "cse_0" (.mul (.var "a") (.lit 5))],
    [.xor (.var "cse_0") (.var "b"), .rotl (.var "cse_0") 7]⟩, ⟨0, ["cse_0"], 0⟩)
#guard twice.rewrite.1.checked
#guard [[1, 2], [0, 0], [0xFFFFFFFF, 7]].all fun args => twice.rewrite.1.eval args = twice.eval args

-- The divisor of a `%` must stay a non-zero expression (`Expr.nonZero`): sharing it would
-- leave the program unchecked, so it is not shared.
private def guarded : ArrayProgram :=
  let d : Expr := .select .eq (.var "b") (.lit 0) (.lit 1) (.var "b")
  ⟨["a", "b"], [], [.rem (.var "a") d, .rem (.var "b") d]⟩

#guard guarded.checked && guarded.rewrite = (guarded, {})

-- A name that a result already reads is not bound: the results read `cse_0`, so sharing
-- under that name would change their value.
private def taken : ArrayProgram :=
  ⟨["a", "cse_0"], [], [.xor (.mul (.var "a") (.var "a")) (.var "cse_0"), .mul (.var "a") (.var "a")]⟩

#guard (taken.share (.mul (.var "a") (.var "a")) "cse_0") = taken

-- Sharing between a declaration and a result, and inside a shared expression: `a * b` occurs
-- in the declaration of `y` and in a result, and `(a * b) + 1` in two results. The larger is
-- shared first (`cse_0`), after the declaration of `y`; then `a * b`, which now occurs in `y`
-- and in `cse_0`, is declared before `y` (`cse_1`), so the record lists `cse_1` first.
private def across : ArrayProgram :=
  let ab : Expr := .mul (.var "a") (.var "b")
  ⟨["a", "b"], [.decl "y" (.xor ab (.lit 7))],
    [.var "y", .rotl (.add ab (.lit 1)) 3, .xor (.add ab (.lit 1)) (.var "b")]⟩

#guard across.rewrite =
  (⟨["a", "b"], [.decl "cse_1" (.mul (.var "a") (.var "b")), .decl "y" (.xor (.var "cse_1") (.lit 7)),
      .decl "cse_0" (.add (.var "cse_1") (.lit 1))],
    [.var "y", .rotl (.var "cse_0") 3, .xor (.var "cse_0") (.var "b")]⟩, ⟨0, ["cse_1", "cse_0"], 0⟩)
#guard [[1, 2], [0, 0], [0xFFFFFFFF, 7]].all fun args => across.rewrite.1.eval args = across.eval args

-- The rewrite reduces in the kernel (structural recursion only), so `decide` checks what it
-- does to a concrete program, here that it shares two expressions and stays checked.
example : across.rewrite.2.shared = ["cse_1", "cse_0"] ∧ across.rewrite.1.checked = true := by
  decide +kernel

-- An assignment ends the part of the body that sharing rewrites: `x * 3` is read by the
-- declaration of `y` after `x = x * x`, so it is declared after the assignment, not before.
private def reassigned : ArrayProgram :=
  ⟨["a"], [.decl "x" (.add (.var "a") (.lit 1)), .assign "x" (.mul (.var "x") (.var "x")),
      .decl "y" (.xor (.mul (.var "x") (.lit 3)) (.var "a"))],
    [.var "y", .mul (.var "x") (.lit 3)]⟩

#guard reassigned.checked
#guard reassigned.rewrite.1.body.take 3 = reassigned.body.take 2 ++ [.decl "cse_0" (.mul (.var "x") (.lit 3))]
#guard [[1], [0], [0xFFFFFFFF], [12345]].all fun args => reassigned.rewrite.1.eval args = reassigned.eval args

-- A declaration that declares a name that the shared expression reads, after the place where
-- it would be declared, stops the sharing (`shareBlock`): there, `x * 3` has another value.
-- (Such a program, which declares `x` twice, is not checked; the pass is sound on it anyway.)
private def shadowed : ArrayProgram :=
  ⟨["a"], [.decl "x" (.add (.var "a") (.lit 1)), .decl "y" (.xor (.mul (.var "x") (.lit 3)) (.var "a")),
      .decl "x" (.add (.var "a") (.lit 5))],
    [.var "y", .mul (.var "x") (.lit 3)]⟩

#guard shadowed.share (.mul (.var "x") (.lit 3)) "cse_0" = shadowed

-- Horner's form: `3x³ + 5x² + 7x + 11` written as a sum of terms. As written, the lowered
-- functions have 6 products and 3 sums; sharing alone computes `x * x` once (5 products); in
-- Horner's form, `x * (x * (x * 3 + 5) + 7) + 11`, they have 3 products and 3 sums.
private def cubic : Program :=
  let x : Expr := .var "x"
  ⟨["x"], [], .add (.add (.add (.mul (.mul (.mul x x) x) (.lit 3)) (.mul (.mul x x) (.lit 5)))
    (.mul x (.lit 7))) (.lit 11)⟩

/-- The numbers of `u32` products and sums that one call evaluates. -/
private def mulsAdds (f : Cost.FnCost) : Nat × Nat :=
  (Cost.count f.tally.ops .mulU32, Cost.count f.tally.ops .addU32)

#guard cubic.checked
#guard mulsAdds (Cost.ofRustU32 (cubic.toRust "f")) = (6, 3)
#guard mulsAdds (Cost.ofRustArray (cubic.toArray.shared.1.toRust "f")) = (5, 3)
#guard cubic.rewrite.2 = { horner := 1 }
#guard cubic.rewrite.1.result =
  .add (.mul (.var "x") (.add (.mul (.var "x") (.add (.mul (.var "x") (.lit 3)) (.lit 5))) (.lit 7)))
    (.lit 11)
#guard mulsAdds (Cost.ofRustU32 (cubic.rewrite.1.toRust "f")) = (3, 3)
#guard mulsAdds (Cost.ofWgslU32 (cubic.rewrite.1.toWgsl "f")) = (3, 3)
#guard cubic.rewrite.1.checked
#guard [0, 1, 2, 0x10000, 0xFFFFFFFF].all fun v => cubic.rewrite.1.eval [v] = cubic.eval [v]
-- The record has the member `horner`, and the note says what it means; without it, neither
-- changes.
#guard ((Log.manifestMember 0 [("f", cubic.rewrite.2)]).splitOn "horner").length = 4
#guard ((Log.manifestMember 0 [("f", twice.rewrite.2)]).splitOn "horner").length = 1

-- Not kept: `x³ + x²` next to `x²`. Sharing computes `x * x` once for both (2 products and 1
-- sum); in Horner's form, `x * (x * (x + 1))`, the first no longer contains `x * x`, and the
-- program would have 3 products.
private def squareToo : ArrayProgram :=
  let x : Expr := .var "x"
  ⟨["x"], [], [.add (.mul (.mul x x) x) (.mul x x), .mul x x]⟩

#guard squareToo.hornerCount = 1
#guard squareToo.rewrite.2 = { shared := ["cse_0"] }
#guard mulsAdds (Cost.ofRustArray (squareToo.rewrite.1.toRust "f")) = (2, 1)
#guard mulsAdds (Cost.ofRustArray (squareToo.hornerForm.shared.1.toRust "f")) = (3, 1)

/-! ## Negative controls

The theorems above are what makes a rewrite sound; these checks show that the samples below
tell a wrong rule apart. `agreesOn rule` evaluates `rule` against the IR's semantics on a few
expressions and environments: the folding passes, and three wrong rules fail: removing a mask
(`(x << k) >> k` as `x`), folding `>>` as an arithmetic shift, and sharing without checking
that the name is free. A test on samples is not a proof; the proofs are the theorems. -/

/-- On every sample expression and environment, `rule` keeps the value. -/
def agreesOn (rule : Expr → Expr) (es : List Expr) (envs : List Env) : Bool :=
  es.all fun e => envs.all fun env => (rule e).eval env == e.eval env

private def sampleExprs : List Expr :=
  [.shr (.shl (.var "x") 8) 8, .shr (.lit 0x80000000) 4, .xor (.lit 0xFF) (.var "x"),
    .add (.var "x") (.mul (.lit 3) (.lit 7)), .select .lt (.lit 2) (.lit 1) (.var "x") (.lit 4),
    .rem (.lit 7) (.lit 0), .rotl (.lit 0x80000001) 1]

private def sampleEnvs : List Env :=
  [[("x", false, 0)], [("x", false, 0xFFFFFFFF)], [("x", false, 0x12345678)], []]

#guard agreesOn Expr.fold sampleExprs sampleEnvs

/-- Wrong: `(x << k) >> k` is `x` with its high `k` bits cleared, not `x`. -/
private def dropMask : Expr → Expr
  | .shr (.shl a k) k' => if k = k' then a else .shr (.shl a k) k'
  | e => e

#guard !agreesOn dropMask sampleExprs sampleEnvs

/-- Wrong: `>>` of the IR is logical; folding it as an arithmetic shift copies the sign bit. -/
private def foldArithmetic : Expr → Expr
  | .shr (.lit v) k => .lit (v.sshiftRight k)
  | e => e.fold

#guard !agreesOn foldArithmetic sampleExprs sampleEnvs

/-- Wrong: sharing under a name that a result already reads. -/
private def shareUnchecked (p : ArrayProgram) (e : Expr) (t : String) : ArrayProgram :=
  { p with body := p.body ++ [.decl t e], results := p.results.map (·.replace e (.var t)) }

#guard (shareUnchecked taken (.mul (.var "a") (.var "a")) "cse_0").eval [3, 1] ≠ taken.eval [3, 1]
#guard (taken.share (.mul (.var "a") (.var "a")) "cse_0").eval [3, 1] = taken.eval [3, 1]

/-- Wrong: `t = e` declared before the `i`-th statement of the body, and `e` read from `t` in
every later statement and every result, without the conditions of `shareBlock`. -/
private def hoistAt (p : ArrayProgram) (e : Expr) (t : String) (i : Nat) : ArrayProgram :=
  let r : Stmt → Stmt
    | .decl n x => .decl n (x.replace e (.var t))
    | .assign n x => .assign n (x.replace e (.var t))
    | s => s
  { p with body := p.body.take i ++ .decl t e :: (p.body.drop i).map r,
           results := p.results.map (·.replace e (.var t)) }

-- Hoisted past the assignment `x = x * x`, `x * 3` reads the old `x`; the pass declares it
-- after the assignment and keeps the value.
#guard (hoistAt reassigned (.mul (.var "x") (.lit 3)) "cse_0" 1).eval [1] ≠ reassigned.eval [1]
#guard reassigned.rewrite.1.eval [1] = reassigned.eval [1]
-- Hoisted past the second declaration of `x`, the result reads the first `x`; the pass does not
-- share there.
#guard (hoistAt shadowed (.mul (.var "x") (.lit 3)) "cse_0" 1).eval [1] ≠ shadowed.eval [1]
#guard (shadowed.share (.mul (.var "x") (.lit 3)) "cse_0").eval [1] = shadowed.eval [1]

end Evidentc.Ir
