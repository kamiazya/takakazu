import Binary32Real.Expr
import Evidentc.Ir

/-!
# From the shared IR's f32 expressions to `Expr`

`Expr.ofIr` translates an `f32` expression of the shared IR (`Evidentc.Ir.FExpr`) to an
`Expr`: a variable (an `f32` parameter or declaration) becomes the input of that name, and
literals, `*` and `/` are kept, and a power becomes its tree of `*`. `+`, `-` and the conversion from `u32` have no `Expr`
counterpart, so an expression that contains one has no translation. `ofIrProgram` translates
the declarations and the result of an `F32Program`.

The translation keeps the value: whenever the IR expression has a value over a binary32
interface, it is the value of the translation, on inputs that agree with the IR's `f32`
environment (`Expr.ofIr_evalWith`). A power `x ^ n` becomes its tree of `*`
(`Evidentc.Ir.powSq`), with the input `x` at each leaf, so each product of the tree is an
operation of the translation, as it is one of the generated code. For a program with one `f32` parameter, no `u32`
statements and one declaration `let n = d; r`, the IR's value is the value of the
translation of `r` with `n` read as the one value of the translation of `d`
(`ofIrProgram_evalWith_let`), which is the reading of `Expr.AllowedLet` with one allowed
result per operation.

This module depends on the shared evidentc library (for the IR); evidentc does not depend on
this package or on mathlib.
-/

namespace Binary32Real

open Evidentc

/-- The IR's `f32` expression as an `Expr`; `none` if it contains `+`, `-`, a square root, a
truncation, a conversion from `u32` or a bit cast. -/
def Expr.ofIr : Ir.FExpr → Option Expr
  | .var n => some (.input n)
  | .lit m e => some (.lit m e)
  | .mul a b => do pure (.mul (← Expr.ofIr a) (← Expr.ofIr b))
  | .div a b => do pure (.div (← Expr.ofIr a) (← Expr.ofIr b))
  | .pow x n => some (Evidentc.Ir.powSq Expr.mul (.lit 1 0) (.input x) n)
  | .add _ _ | .sub _ _ | .ofU32 _ | .sqrt _ | .trunc _ | .ofBits _ => none

/-- The IR's `f32` declarations, each initializer translated by `Expr.ofIr`. -/
def declsOfIr (ds : List (String × Ir.FExpr)) : Option (List (String × Expr)) :=
  ds.mapM fun d => do pure (d.1, ← Expr.ofIr d.2)

/-- The declarations and the result of an `F32Program`, translated by `Expr.ofIr`. -/
def ofIrProgram (p : Ir.F32Program) : Option (List (String × Expr) × Expr) := do
  pure (← declsOfIr p.decls, ← Expr.ofIr p.result)

/-- **The translation keeps the value**: on inputs `σ` that agree with every binding of the
IR's `f32` environment `fenv`, a value of the IR expression over `ops` is the value of its
translation. -/
theorem Expr.ofIr_evalWith {F : Type} (ops : Binary32Ops F) (env : Ir.Env)
    (fenv : List (String × F)) (σ : String → F) (hσ : ∀ n x, fenv.lookup n = some x → σ n = x) :
    ∀ (e : Ir.FExpr) (e' : Expr), Expr.ofIr e = some e' →
      ∀ x, e.evalWith ops env fenv = some x → x = e'.evalF32 ops σ := by
  intro e
  induction e with
  | var n =>
    intro e' h x hx
    simp only [Expr.ofIr, Option.some.injEq] at h
    subst h
    exact (hσ n x hx).symm
  | lit m k =>
    intro e' h x hx
    simp only [Expr.ofIr, Option.some.injEq] at h
    subst h
    simp only [Ir.FExpr.evalWith, Option.some.injEq] at hx
    exact hx.symm
  | mul a b iha ihb =>
    intro e' h x hx
    cases ha : Expr.ofIr a <;> cases hb : Expr.ofIr b <;> simp [Expr.ofIr, ha, hb] at h
    subst h
    cases hva : a.evalWith ops env fenv <;> cases hvb : b.evalWith ops env fenv <;>
      simp [Ir.FExpr.evalWith, hva, hvb] at hx
    subst hx
    simp [Expr.evalF32, iha _ ha _ hva, ihb _ hb _ hvb]
  | div a b iha ihb =>
    intro e' h x hx
    cases ha : Expr.ofIr a <;> cases hb : Expr.ofIr b <;> simp [Expr.ofIr, ha, hb] at h
    subst h
    cases hva : a.evalWith ops env fenv <;> cases hvb : b.evalWith ops env fenv <;>
      simp [Ir.FExpr.evalWith, hva, hvb] at hx
    subst hx
    simp [Expr.evalF32, iha _ ha _ hva, ihb _ hb _ hvb]
  | pow n k =>
    intro e' h x hx
    simp only [Expr.ofIr, Option.some.injEq] at h
    subst h
    simp only [Ir.FExpr.evalWith] at hx
    cases hl : fenv.lookup n with
    | none => rw [hl] at hx; cases hx
    | some v =>
      rw [hl] at hx
      cases hx
      rw [Ir.powSq_map Expr.mul ops.mul (Expr.evalF32 ops σ) _ _ (fun _ => True) trivial
        (fun _ _ _ _ => trivial) (fun _ _ _ _ => rfl)]
      simp only [Expr.evalF32, hσ n v hl]
  | add a b => intro e' h; simp [Expr.ofIr] at h
  | sub a b => intro e' h; simp [Expr.ofIr] at h
  | ofU32 a => intro e' h; simp [Expr.ofIr] at h
  | sqrt a _ => intro e' h; simp [Expr.ofIr] at h
  | trunc a _ => intro e' h; simp [Expr.ofIr] at h
  | ofBits w => intro e' h; simp [Expr.ofIr] at h

/-- **A program `fn(param: f32) -> f32 { let n = d; r }` and its translation**: if the
translation of its declaration and result is `([(n, d')], r')`, every value the program
returns over `ops` on the argument `x` is the value of `r'` with `n` read as the one value of
`d'`, every other input read as `x`. -/
theorem ofIrProgram_evalWith_let {F : Type} (ops : Binary32Ops F) (param n : String)
    (d r : Ir.FExpr) (d' r' : Expr)
    (h : ofIrProgram { params := [(param, .f32)], body := [], decls := [(n, d)], result := r } =
      some ([(n, d')], r'))
    (x z : F)
    (hz : Ir.F32Program.evalWith ops
      { params := [(param, .f32)], body := [], decls := [(n, d)], result := r } [.inr x] = some z) :
    z = r'.evalF32 ops (Function.update (fun _ => x) n (d'.evalF32 ops fun _ => x)) := by
  have hd : Expr.ofIr d = some d' ∧ Expr.ofIr r = some r' := by
    cases hd : Expr.ofIr d <;> cases hr : Expr.ofIr r <;>
      simp [ofIrProgram, declsOfIr, hd, hr] at h ⊢
    exact ⟨h.1, h.2⟩
  have hp : ∀ m y, [(param, x)].lookup m = some y → (fun _ => x : String → F) m = y := by
    intro m y hm
    by_cases hmp : m = param
    · subst hmp; simpa [List.lookup] using hm
    · have : (m == param) = false := by simp [hmp]
      simp [List.lookup, this] at hm
  cases hvd : d.evalWith ops [] [(param, x)] with
  | none =>
    simp [Ir.F32Program.evalWith, Ir.bindParams, Ir.execStmts, Ir.execFDecls, hvd] at hz
  | some y =>
    have hy := Expr.ofIr_evalWith ops [] _ _ hp d d' hd.1 y hvd
    simp only [Ir.F32Program.evalWith, Ir.bindParams, Ir.execStmts, Ir.execFDecls, hvd,
      List.map, List.nodup_cons, List.mem_nil_iff, not_false_eq_true, List.nodup_nil, and_self,
      if_true, Option.bind_eq_bind, Option.some_bind, Option.bind_some, Option.pure_def] at hz
    apply Expr.ofIr_evalWith ops [] ((n, y) :: [(param, x)]) _ _ r r' hd.2 z hz
    intro m v hm
    by_cases hmn : m = n
    · subst hmn
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hm
      subst hm
      simp [hy]
    · have : (m == n) = false := by simp [hmn]
      simp only [List.lookup, this] at hm
      rw [Function.update_of_ne hmn]
      exact hp m v hm

end Binary32Real
