import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower
import Evidentc.Json

/-!
# Rewrites of `u32` programs that preserve their value

Two rewrites of `Ir.Program` and `Ir.ArrayProgram`, applied before lowering, each proven to
keep the value of the program on every list of arguments in the IR's semantics, which is
`BitVec 32` (the finite model of `u32`), so that composed with the lowering theorems, the
lowered function returns what the original program returns:

* **constant folding** (`Expr.fold`): an operation whose operands are all literals (after
  folding them) is replaced by the literal of its value, computed with the IR's own
  operations: `^`, `<<`, `>>`, wrapping `+` and `*`, rotation, `%` (where `a % 0 = a`, as in
  the IR) and `select`. Only operations whose operands are all literals are folded, so every
  operand that has no value still has none: `Expr.eval_fold` holds in every environment,
  without any assumption. Statements are folded too, including loop bodies
  (`execStmts_foldStmts`). In a checked program, shifts, rotations, `+` and `*` already read
  a variable on the left (`hasVar`), so only `^`, `%` and `select` can be folded there.
  Folding can make an unchecked program checked (`a % (3 ^ 0)` becomes `a % 3`); the value
  is the IR's either way, and the generators check the rewritten program.
* **shared subexpressions** (`ArrayProgram.share`): an expression `e` that occurs in the
  results is computed once, by a declaration `t = e` appended to the body, and every
  occurrence of `e` in the results reads `t`. It applies only when no result reads `t`
  already and some result contains `e`, so that a result that had no value (because `e` has
  none) still has none (`mapM_eval_share`). The pass (`ArrayProgram.shareAll`) takes the
  largest expression that occurs at least twice among the non-leaf subexpressions of the
  results, binds it to the name `cse_N` (`shareName`), and repeats; only the results are
  rewritten, not the body.

`ArrayProgram.rewrite` applies the folding, then the sharing, and returns the rewritten
program with a record of what it applied (`Log`: the number of folded operations and the
names bound by sharing), which the generators write into their manifests (`Log.json`).
Each step is kept only when its result is `ArrayProgram.checked`, and the program is otherwise
left as it was, so that a checked program stays checked (`ArrayProgram.rewrite_checked`):
the checked lowerings succeed on the rewritten program, and the lowered function returns the
value of the original program (`ArrayProgram.rewrite_toRust?_eval`,
`ArrayProgram.rewrite_toWgsl?_eval`). `Program.rewrite` does the same for a single result,
through the program with that one result (`Program.rewrite_eval`, `Program.rewrite_checked`).

The value is all that is preserved. The rewritten program is a different program: a
declaration is added, and a result reads it; the cost measure of the printed functions
(`Evidentc.Cost`) counts the operations that remain.

What is not here: rewrites of `f32` programs (`Evidentc.Ir.F32Rewrite` has those that keep
every rounding; Horner's form and division by a constant as a multiplication change the
rounding of binary32 and need a statement of that change); rewrites of indexed programs, of loop bodies beyond folding, and of the in-place
lowering of a state update (`ArrayProgram.inPlaceChecked`, which the rewrite does not
recheck).

Searched before defining: Lean core v4.19.0 (`Init/Data/List`, `Init/Data/BitVec`) has
`List.mapM_cons` and `List.mergeSort`, but no lemma that `List.mapM` of a mapped list equals
`List.mapM` of a pointwise equal function, nor that it is `none` when one element is; both are
proven below (`mapM_map_congr`, `mapM_eq_none_of_mem`).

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
  | .shl a k => fold1 (· <<< k) (.shl · k) a.fold
  | .shr a k => fold1 (· >>> k) (.shr · k) a.fold
  | .add a b => fold2 (· + ·) .add a.fold b.fold
  | .mul a b => fold2 (· * ·) .mul a.fold b.fold
  | .rotl a k => fold1 (·.rotateLeft k) (.rotl · k) a.fold
  | .rem a b => fold2 (· % ·) .rem a.fold b.fold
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
  | .mul a b => by
    rw [Expr.fold, fold2_eval _ _ _ _ _ fun x y hx hy => by
      simp [Expr.eval, Expr.eval_of_asLit hx, Expr.eval_of_asLit hy]]
    simp only [Expr.eval, Expr.eval_fold env a, Expr.eval_fold env b]
  | .rotl a k => by
    rw [Expr.fold, fold1_eval _ _ _ _ fun x hx => by simp [Expr.eval, Expr.eval_of_asLit hx]]
    simp only [Expr.eval, Expr.eval_fold env a]
  | .rem a b => by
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
  | .shl a k => .shl a k :: a.subterms
  | .shr a k => .shr a k :: a.subterms
  | .add a b => .add a b :: (a.subterms ++ b.subterms)
  | .mul a b => .mul a b :: (a.subterms ++ b.subterms)
  | .rotl a k => .rotl a k :: a.subterms
  | .rem a b => .rem a b :: (a.subterms ++ b.subterms)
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
  | .shl a k => .shl a k == e || a.contains e
  | .shr a k => .shr a k == e || a.contains e
  | .add a b => .add a b == e || a.contains e || b.contains e
  | .mul a b => .mul a b == e || a.contains e || b.contains e
  | .rotl a k => .rotl a k == e || a.contains e
  | .rem a b => .rem a b == e || a.contains e || b.contains e
  | .select op a b t f =>
    .select op a b t f == e || a.contains e || b.contains e || t.contains e || f.contains e

/-- Every occurrence of `e` in an expression, outermost first, replaced by `x`. -/
def Expr.replace (r e x : Expr) : Expr :=
  match r with
  | .var n => if .var n = e then x else .var n
  | .lit v => if .lit v = e then x else .lit v
  | .xor a b => if .xor a b = e then x else .xor (a.replace e x) (b.replace e x)
  | .shl a k => if .shl a k = e then x else .shl (a.replace e x) k
  | .shr a k => if .shr a k = e then x else .shr (a.replace e x) k
  | .add a b => if .add a b = e then x else .add (a.replace e x) (b.replace e x)
  | .mul a b => if .mul a b = e then x else .mul (a.replace e x) (b.replace e x)
  | .rotl a k => if .rotl a k = e then x else .rotl (a.replace e x) k
  | .rem a b => if .rem a b = e then x else .rem (a.replace e x) (b.replace e x)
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
  | .xor a b, h | .add a b, h | .mul a b, h | .rem a b, h => by
    simp only [Expr.reads, Bool.or_eq_false_iff] at h
    simp only [Expr.eval, Expr.eval_cons_of_not_reads env a h.1, Expr.eval_cons_of_not_reads env b h.2]
  | .shl a _, h | .shr a _, h | .rotl a _, h => by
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
  | .add a b, hr => by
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
  | .rem a b, hr => by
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
  | .xor a b, hr | .add a b, hr | .mul a b, hr | .rem a b, hr => by
    simp only [Expr.contains, Bool.or_eq_true, beq_iff_eq] at hr
    rcases hr with (h | h) | h
    · rw [h, he]
    · simp [Expr.eval, Expr.eval_eq_none_of_contains he a h]
    · cases a.eval env <;> simp [Expr.eval, Expr.eval_eq_none_of_contains he b h, *]
  | .shl a k, hr | .shr a k, hr | .rotl a k, hr => by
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

/-- Declaring `t = e`, then evaluating the results with `e` replaced by `t`, gives the values
of the results, provided that no result reads `t` and some result contains `e` (when `e` has
no value, neither has that result, nor the declaration). -/
theorem mapM_eval_share (env : Env) (e : Expr) (t : String) (rs : List Expr)
    (hr : ∀ r ∈ rs, r.reads t = false) (hc : ∃ r ∈ rs, r.contains e = true) :
    ((Stmt.decl t e).exec env).bind (fun env' => (rs.map (·.replace e (.var t))).mapM (·.eval env')) =
      rs.mapM (·.eval env) := by
  cases hv : e.eval env with
  | none =>
    obtain ⟨r, hrm, hrc⟩ := hc
    rw [mapM_eq_none_of_mem rs r hrm (Expr.eval_eq_none_of_contains hv r hrc)]
    simp [Stmt.exec, hv]
  | some v =>
    simp only [Stmt.exec, hv, Option.bind_eq_bind, Option.some_bind, Option.pure_def]
    exact mapM_map_congr rs fun r hm => Expr.eval_replace env true hv r (hr r hm)

/-- A list of statements followed by one more. -/
theorem execStmts_append_one {α : Type} (env : Env) (body : List Stmt) (s : Stmt)
    (k : Env → Option α) :
    (execStmts env (body ++ [s])).bind k = (execStmts env body).bind fun env' => (s.exec env').bind k := by
  rw [execStmts_append]
  cases execStmts env body with
  | none => rfl
  | some env' =>
    simp only [Option.some_bind, execStmts, Option.bind_eq_bind]
    cases s.exec env' <;> rfl

/-! ## The passes on programs with several result words -/

/-- `e` computed once, by a declaration `t = e` after the body, and read by the results in
place of `e`, if no result reads `t` and some result contains `e`; the program unchanged
otherwise. -/
def ArrayProgram.share (p : ArrayProgram) (e : Expr) (t : String) : ArrayProgram :=
  if p.results.all (·.reads t == false) && p.results.any (·.contains e) then
    { p with body := p.body ++ [.decl t e], results := p.results.map (·.replace e (.var t)) }
  else p

theorem ArrayProgram.eval_share (p : ArrayProgram) (e : Expr) (t : String) (args : List (BitVec 32)) :
    (p.share e t).eval args = p.eval args := by
  unfold ArrayProgram.share
  split
  · next h =>
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.any_eq_true] at h
    simp only [ArrayProgram.eval]
    split
    · simp only [Option.bind_eq_bind]
      rw [execStmts_append_one]
      congr 1
      funext env
      exact mapM_eval_share env e t p.results h.1 h.2
    · rfl
  · rfl

/-- The name bound by the `k`-th shared subexpression. -/
def shareName (k : Nat) : String := "cse_" ++ toString k

/-- The non-leaf subexpressions that occur at least twice among `rs`, each once, largest
first (`List.mergeSort` is stable: among those of the same size, in the order of their first
occurrence). -/
def shareCandidates (rs : List Expr) : List Expr :=
  let all := rs.flatMap Expr.subterms
  ((all.eraseDups).filter (fun e => 2 ≤ all.count e)).mergeSort fun a b => b.ops ≤ a.ops

/-- Repeatedly share the first candidate whose sharing gives a checked program, binding the
names `shareName k`, `shareName (k + 1)`, ...; at most `fuel` times. Returns the program and
the names bound, in order. -/
def ArrayProgram.shareAll (p : ArrayProgram) (k : Nat) : Nat → ArrayProgram × List String
  | 0 => (p, [])
  | fuel + 1 =>
    let t := shareName k
    match (shareCandidates p.results).find? (fun e => (p.share e t).checked && p.share e t != p) with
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

/-! ## The rewrite and its record -/

/-- What a rewrite applied: the number of operations folded into literals, and the names bound
to shared subexpressions, in order. -/
structure Log where
  folded : Nat := 0
  shared : List String := []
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

/-- The rewrite: folding, kept if the result is checked, then sharing (`shareAll`, bounded by
the number of non-leaf subexpressions of the results, which each sharing decreases). -/
def ArrayProgram.rewrite (p : ArrayProgram) : ArrayProgram × Log :=
  let (p1, n) := if p.foldConstants.checked then (p.foldConstants, p.foldCount) else (p, 0)
  let r := p1.shareAll 0 (p1.results.flatMap Expr.subterms).length
  (r.1, ⟨n, r.2⟩)

/-- The rewritten program returns what the program returns, on every list of arguments. -/
theorem ArrayProgram.rewrite_eval (p : ArrayProgram) (args : List (BitVec 32)) :
    p.rewrite.1.eval args = p.eval args := by
  simp only [ArrayProgram.rewrite]
  split
  · rw [ArrayProgram.eval_shareAll, ArrayProgram.eval_foldConstants]
  · rw [ArrayProgram.eval_shareAll]

/-- A checked program stays checked. -/
theorem ArrayProgram.rewrite_checked (p : ArrayProgram) (h : p.checked = true) :
    p.rewrite.1.checked = true := by
  simp only [ArrayProgram.rewrite]
  split
  · next hf => exact ArrayProgram.checked_shareAll _ _ _ hf
  · exact ArrayProgram.checked_shareAll _ _ _ h

/-- The rewrite keeps the number of results. -/
theorem ArrayProgram.length_shareAll :
    ∀ (fuel : Nat) (p : ArrayProgram) (k : Nat), (p.shareAll k fuel).1.results.length = p.results.length
  | 0, _, _ => rfl
  | fuel + 1, p, k => by
    simp only [ArrayProgram.shareAll]
    split
    · rw [ArrayProgram.length_shareAll]
      unfold ArrayProgram.share
      split
      · simp
      · rfl
    · rfl

theorem ArrayProgram.length_rewrite (p : ArrayProgram) : p.rewrite.1.results.length = p.results.length := by
  simp only [ArrayProgram.rewrite]
  split
  · rw [ArrayProgram.length_shareAll]; simp [ArrayProgram.foldConstants]
  · rw [ArrayProgram.length_shareAll]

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
  simp only [ArrayProgram.eval, Program.eval, Program.toArray]
  split
  · cases execStmts (paramEnv p.params args) p.body with
    | none => rfl
    | some env =>
      simp only [Option.bind_eq_bind, Option.some_bind, List.mapM_cons, List.mapM_nil]
      cases p.result.eval env <;> rfl
  · rfl

/-- The rewrite of the program with the one result (`ArrayProgram.rewrite`), kept if it is
checked. -/
def Program.rewrite (p : Program) : Program × Log :=
  let r := p.toArray.rewrite
  match r.1.results with
  | [x] =>
    let q : Program := ⟨r.1.params, r.1.body, x⟩
    if q.checked then (q, r.2) else (p, {})
  | _ => (p, {})

theorem Program.rewrite_eval (p : Program) (args : List (BitVec 32)) :
    p.rewrite.1.eval args = p.eval args := by
  simp only [Program.rewrite]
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
  simp only [Program.rewrite]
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
bound to them (`bound`). -/
def Log.json (l : Log) : String :=
  Json.inlineObject [("fold_constants", toString l.folded),
    ("share_subexpression", toString l.shared.length),
    ("bound", "[" ++ ", ".intercalate (l.shared.map Json.str) ++ "]")]

/-- What the record means, written into it. -/
def Log.note : String :=
  "rewrites applied before lowering (Evidentc.Ir.Rewrite), each proven to keep the value of the program on every list of arguments in BitVec 32 (Evidentc.Ir.ArrayProgram.rewrite_eval, Evidentc.Ir.Program.rewrite_eval): fold_constants, the operations whose operands are all literals replaced by the literal of their value; share_subexpression, the subexpressions that occur more than once in the results computed once, by a declaration of the names in bound"

/-- The manifest member `rewrites` at nesting depth `depth`: the note, then one line per
function, in the order given. -/
def Log.manifestMember (depth : Nat) (fns : List (String × Log)) : String :=
  Json.objectLines depth (("note", Json.str Log.note) :: fns.map fun (n, l) => (n, l.json))

/-! ## Checks on small programs -/

-- Folding: an operation of literals becomes a literal, and nothing else changes.
#guard (Expr.xor (.var "a") (.xor (.lit 5) (.lit 3))).fold = .xor (.var "a") (.lit 6)
#guard (Expr.select .lt (.lit 1) (.lit 2) (.lit 7) (.lit 9)).fold = .lit 7
#guard (Expr.rem (.var "a") (.lit 0)).fold = .rem (.var "a") (.lit 0)
#guard (Expr.xor (.var "a") (.var "a")).fold = .xor (.var "a") (.var "a")

-- Sharing: `a * 5` occurs in both results; it is computed once.
private def twice : ArrayProgram :=
  ⟨["a", "b"], [], [.xor (.mul (.var "a") (.lit 5)) (.var "b"), .rotl (.mul (.var "a") (.lit 5)) 7]⟩

#guard twice.rewrite =
  (⟨["a", "b"], [.decl "cse_0" (.mul (.var "a") (.lit 5))],
    [.xor (.var "cse_0") (.var "b"), .rotl (.var "cse_0") 7]⟩, ⟨0, ["cse_0"]⟩)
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

end Evidentc.Ir
