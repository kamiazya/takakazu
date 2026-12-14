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
result per operation. For any program whose declarations and result translate, with any
parameters and `u32` statements, the value is that of the translated result with the
translated declarations inlined (`Expr.substDecls`), on inputs `σ` that agree with the `f32`
arguments (`ArgsAgree`): `ofIrProgram_evalWith` over every binary32 interface, and
`ofIrProgram_allowed_rne` as a result that `rneAllowed` allows, for `Expr.allowed_rel` with
`rneModel`. The inlined expression repeats each declaration at every use; an error bound of a
model is computed on it once, by `norm_num`, and the kernel does not evaluate the program.

This module depends on the shared evidentc library (for the IR); evidentc does not depend on
this package or on mathlib.
-/

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace Binary32Real

open Evidentc

/-- The IR's `f32` expression as an `Expr`; `none` if it contains `+`, `-`, a negation, a square
root, a truncation, a floor, a conversion from `u32`, a bit cast, an exponent field or a choice
(`selectLt`). -/
def Expr.ofIr : Ir.FExpr → Option Expr
  | .var n => some (.input n)
  | .lit m e => some (.lit m e)
  | .mul a b => do pure (.mul (← Expr.ofIr a) (← Expr.ofIr b))
  | .div a b => do pure (.div (← Expr.ofIr a) (← Expr.ofIr b))
  | .pow x n => some (Evidentc.Ir.powSq Expr.mul (.lit 1 0) (.input x) n)
  | .add _ _ | .sub _ _ | .neg _ | .ofU32 _ | .sqrt _ | .trunc _ | .floor _ | .ofBits _
  | .exponentField _ | .selectLt _ _ _ _ => none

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
  | neg a _ => intro e' h; simp [Expr.ofIr] at h
  | ofU32 a => intro e' h; simp [Expr.ofIr] at h
  | sqrt a _ => intro e' h; simp [Expr.ofIr] at h
  | trunc a _ => intro e' h; simp [Expr.ofIr] at h
  | floor a _ => intro e' h; simp [Expr.ofIr] at h
  | ofBits w => intro e' h; simp [Expr.ofIr] at h
  | exponentField x => intro e' h; simp [Expr.ofIr] at h
  | selectLt a b t f => intro e' h; simp [Expr.ofIr] at h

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
      if_true, Option.bind_eq_bind, Option.bind_some, Option.bind_some, Option.pure_def] at hz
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


/-! ## Programs with declarations and several arguments -/

/-- The inputs `σ` agree with the arguments `args`: every `f32` parameter that
`Ir.bindParams` binds reads its argument in `σ`. -/
def ArgsAgree {F : Type} (params : List (String × Ir.Ty)) (args : List (BitVec 32 ⊕ F))
    (σ : String → F) : Prop :=
  ∀ env fenv, Ir.bindParams params args = some (env, fenv) →
    ∀ n x, fenv.lookup n = some x → σ n = x

/-- One `f32` parameter: every input read as the argument. -/
theorem argsAgree_single {F : Type} (param : String) (x : F) :
    ArgsAgree [(param, .f32)] [.inr x] (fun _ => x) := by
  intro env fenv hb n y hn
  simp only [Ir.bindParams, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨-, rfl⟩ := hb
  by_cases hnp : n = param
  · subst hnp; simpa [List.lookup] using hn
  · have : (n == param) = false := by simp [hnp]
    simp [List.lookup, this] at hn

/-- `f32` parameters only, one argument each: the parameter `n` reads its argument
(`(names.zip xs).lookup n`; with repeated names the program has no value). -/
theorem argsAgree_f32 {F : Type} (d : F) :
    ∀ (names : List String) (xs : List F), names.length = xs.length →
      ArgsAgree (names.map (·, Ir.Ty.f32)) (xs.map Sum.inr)
        (fun n => ((names.zip xs).lookup n).getD d)
  | [], [], _ => by
    intro env fenv hb n y hn
    simp only [List.map, Ir.bindParams, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, rfl⟩ := hb
    simp [List.lookup] at hn
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | m :: names, x :: xs, h => by
    intro env fenv hb n y hn
    simp only [List.map, Ir.bindParams, Option.bind_eq_bind, Option.pure_def] at hb
    cases hr : Ir.bindParams (names.map (·, Ir.Ty.f32)) (xs.map Sum.inr) with
    | none => rw [hr] at hb; cases hb
    | some ef =>
      obtain ⟨env', fenv'⟩ := ef
      rw [hr] at hb
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨-, rfl⟩ := hb
      by_cases hnm : n = m
      · subst hnm
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hn
        subst hn
        simp [List.zip, List.lookup]
      · have hb' : (n == m) = false := by simp [hnm]
        simp only [List.lookup, hb'] at hn
        have := argsAgree_f32 d names xs (by simpa using h) env' fenv' hr n y hn
        simpa [List.zip, List.lookup, hb'] using this

theorem declsOfIr_cons {n : String} {d : Ir.FExpr} {ds : List (String × Ir.FExpr)}
    {ds' : List (String × Expr)} (h : declsOfIr ((n, d) :: ds) = some ds') :
    ∃ d' ds'', Expr.ofIr d = some d' ∧ declsOfIr ds = some ds'' ∧ ds' = (n, d') :: ds'' := by
  rw [declsOfIr, List.mapM_cons, ← declsOfIr] at h
  cases hd : Expr.ofIr d <;> cases hds : declsOfIr ds <;> simp_all

/-- Reading the declaration `n` bound to `y` keeps the agreement of `σ` with the environment. -/
theorem agree_cons {F : Type} {fenv : List (String × F)} {σ : String → F}
    (hσ : ∀ n x, fenv.lookup n = some x → σ n = x) (n : String) (y : F) :
    ∀ m v, ((n, y) :: fenv).lookup m = some v → Function.update σ n y m = v := by
  intro m v hm
  by_cases hmn : m = n
  · subst hmn
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hm
    subst hm
    simp
  · have : (m == n) = false := by simp [hmn]
    simp only [List.lookup, this] at hm
    rw [Function.update_of_ne hmn]
    exact hσ m v hm

/-- **The declarations, inlined**: running the IR's `f32` declarations `ds` and then `r`
over `ops`, on inputs `σ` that agree with the environment, gives the value of `r'` with the
translated declarations inlined (`Expr.substDecls`). -/
theorem execFDecls_substDecls {F : Type} (ops : Binary32Ops F) (env : Ir.Env) (r : Ir.FExpr)
    (r' : Expr) (hr : Expr.ofIr r = some r') :
    ∀ (ds : List (String × Ir.FExpr)) (ds' : List (String × Expr)), declsOfIr ds = some ds' →
      ∀ (fenv : List (String × F)) (σ : String → F),
        (∀ n x, fenv.lookup n = some x → σ n = x) → ∀ z,
          (Ir.execFDecls ops env ds fenv).bind (r.evalWith ops env) = some z →
          z = (Expr.substDecls ds' r').evalF32 ops σ
  | [], ds', h, fenv, σ, hσ, z, hz => by
    simp only [declsOfIr, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp only [Ir.execFDecls, Option.bind_eq_bind, Option.bind_some] at hz
    exact Expr.ofIr_evalWith ops env fenv σ hσ r r' hr z hz
  | (n, d) :: ds, ds', h, fenv, σ, hσ, z, hz => by
    obtain ⟨d', ds'', hd, hds, rfl⟩ := declsOfIr_cons h
    cases hvd : d.evalWith ops env fenv with
    | none => simp [Ir.execFDecls, hvd] at hz
    | some y =>
      have hy := Expr.ofIr_evalWith ops env fenv σ hσ d d' hd y hvd
      simp only [Ir.execFDecls, hvd, Option.bind_eq_bind, Option.bind_some] at hz
      rw [execFDecls_substDecls ops env r r' hr ds ds'' hds _ _ (agree_cons hσ n y) z hz, hy]
      simp only [Expr.substDecls, Expr.evalF32_subst]

/-- A value of the program comes from its parameters bound, its `u32` statements run, then its
declarations and its result. -/
theorem F32Program.evalWith_some {F : Type} (ops : Binary32Ops F) (p : Ir.F32Program)
    (args : List (BitVec 32 ⊕ F)) (z : F) (hz : p.evalWith ops args = some z) :
    ∃ env fenv env', Ir.bindParams p.params args = some (env, fenv) ∧
      Ir.execStmts env p.body = some env' ∧
      (Ir.execFDecls ops env' p.decls fenv).bind (p.result.evalWith ops env') = some z := by
  unfold Ir.F32Program.evalWith at hz
  split at hz
  · cases hb : Ir.bindParams p.params args with
    | none => simp [hb] at hz
    | some ef =>
      obtain ⟨env, fenv⟩ := ef
      cases hs : Ir.execStmts env p.body with
      | none => simp [hb, hs] at hz
      | some env' =>
        simp only [hb, hs, Option.bind_eq_bind, Option.bind_some] at hz
        exact ⟨env, fenv, env', rfl, hs, hz⟩
  · cases hz

theorem ofIrProgram_some {p : Ir.F32Program} {ds' : List (String × Expr)} {r' : Expr}
    (h : ofIrProgram p = some (ds', r')) :
    declsOfIr p.decls = some ds' ∧ Expr.ofIr p.result = some r' := by
  cases hd : declsOfIr p.decls <;> cases hr : Expr.ofIr p.result <;>
    simp [ofIrProgram, hd, hr] at h ⊢
  exact ⟨h.1, h.2⟩

/-- **A program with declarations and several arguments, and its translation**: if the
translation of the declarations and the result of `p` is `(ds', r')`, every value that `p`
returns over `ops` on `args` is the value of `r'` with the declarations `ds'` inlined
(`Expr.substDecls`), on inputs `σ` that agree with the arguments. -/
theorem ofIrProgram_evalWith {F : Type} (ops : Binary32Ops F) (p : Ir.F32Program)
    (ds' : List (String × Expr)) (r' : Expr) (h : ofIrProgram p = some (ds', r'))
    (args : List (BitVec 32 ⊕ F)) (σ : String → F) (hσ : ArgsAgree p.params args σ) (z : F)
    (hz : p.evalWith ops args = some z) : z = (Expr.substDecls ds' r').evalF32 ops σ := by
  have hp := ofIrProgram_some h
  obtain ⟨env, fenv, env', hb, -, he⟩ := F32Program.evalWith_some ops p args z hz
  exact execFDecls_substDecls ops env' p.result r' hp.2 p.decls ds' hp.1 fenv σ
    (hσ env fenv hb) z he

/-- **The same with round-to-nearest-even, as an allowed result**: every value that `p`
returns in the IR's semantics is a result that `rneAllowed` allows of the inlined translation,
so every bound that `Expr.allowed_rel` proves for it with `rneModel` holds for `p`. -/
theorem ofIrProgram_allowed_rne (p : Ir.F32Program) (ds' : List (String × Expr)) (r' : Expr)
    (h : ofIrProgram p = some (ds', r')) (args : List (BitVec 32 ⊕ BitVec 32))
    (σ : String → BitVec 32) (hσ : ArgsAgree p.params args σ) (z : BitVec 32)
    (hz : p.eval args = some z) : (Expr.substDecls ds' r').Allowed rneAllowed σ z := by
  rw [ofIrProgram_evalWith Binary32.rne p ds' r' h args σ hσ z hz]
  exact Expr.allowed_rne σ _

end Binary32Real
