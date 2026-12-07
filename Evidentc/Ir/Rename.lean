import Evidentc.Ir

/-!
# Renaming the `f32` variables of declarations

A list of `f32` declarations (`F32Program.decls`) written once, as `Exp.program`'s, can be
spliced into a program only once: a second copy declares the same names, which
`F32Program.checked` refuses (`declNamesFresh`). `FExpr.rename f` renames every `f32` variable
that an expression reads (variables, bases of powers, variables of words) by `f`; the `u32`
expressions of conversions read `u32` variables only and are kept. `renameDecls f` renames the
declared names and their initializers, and `prefixDecls p` is the renaming `n ↦ p ++ n`, so
that two copies with different prefixes declare different names.

`execFDecls_rename`: for an injective `f`, renamed declarations followed by a renamed result
have the value of the original declarations followed by the original result, over every
binary32 interface, when the original ones read only names in scope (`fDeclsInScope`, the
scope rule of `F32Program.checked`) and the renamed environment agrees through `f` with the
original one on the names in scope before the declarations. Injectivity is needed: a renaming
that merges two names lets a declaration hide a name that a later declaration reads. The
renamed environment may hold other names (the caller's own declarations); only the names in
scope are compared.

This module depends on Lean core only.
-/

namespace Evidentc.Ir

/-- A renaming of the `f32` variable of a word. -/
def FWord.rename (f : String → String) : FWord → FWord
  | .ofF32 x => .ofF32 (f x)
  | .shl w k => .shl (w.rename f) k

/-- A renaming of the `f32` variables of an expression: every variable, the base of every
power, of every exponent field and of every word. The `u32` expressions of conversions read `u32`
variables only and are kept. -/
def FExpr.rename (f : String → String) : FExpr → FExpr
  | .var n => .var (f n)
  | .lit m e => .lit m e
  | .add a b => .add (a.rename f) (b.rename f)
  | .sub a b => .sub (a.rename f) (b.rename f)
  | .mul a b => .mul (a.rename f) (b.rename f)
  | .div a b => .div (a.rename f) (b.rename f)
  | .ofU32 a => .ofU32 a
  | .pow x n => .pow (f x) n
  | .sqrt a => .sqrt (a.rename f)
  | .trunc a => .trunc (a.rename f)
  | .floor a => .floor (a.rename f)
  | .ofBits w => .ofBits (w.rename f)
  | .exponentField x => .exponentField (f x)
  | .selectLt a b t e => .selectLt (a.rename f) (b.rename f) (t.rename f) (e.rename f)
  | .neg a => .neg (a.rename f)

/-- The declarations with every declared name and every `f32` variable that they read renamed
by `f`. -/
def renameDecls (f : String → String) (ds : List (String × FExpr)) : List (String × FExpr) :=
  ds.map fun d => (f d.1, d.2.rename f)

/-- The declarations with the prefix `p` on every declared name and every `f32` variable that
they read. -/
def prefixDecls (p : String) (ds : List (String × FExpr)) : List (String × FExpr) :=
  renameDecls (p ++ ·) ds

/-- Adding a prefix is injective. -/
theorem prefix_injective (p : String) : ∀ a b : String, p ++ a = p ++ b → a = b := by
  intro a b h
  have h' := congrArg String.data h
  simp only [String.data_append, List.append_cancel_left_eq] at h'
  cases a; cases b
  simp_all

section Rename

variable {F : Type} (ops : Binary32Ops F)

theorem FWord.evalWith_rename (f : String → String) (fs : List String)
    (fenv fenv' : List (String × F)) (h : ∀ n ∈ fs, fenv'.lookup (f n) = fenv.lookup n) :
    ∀ w : FWord, w.within fs = true → (w.rename f).evalWith ops fenv' = w.evalWith ops fenv
  | .ofF32 x, hw => by
    simp only [FWord.rename, FWord.evalWith, h x (List.contains_iff_mem.mp hw)]
  | .shl w k, hw => by
    simp only [FWord.rename, FWord.evalWith, FWord.evalWith_rename f fs fenv fenv' h w hw]

/-- A renamed expression has the value of the expression, in an environment that agrees
through `f` with the original one on the `f32` names in scope. -/
theorem FExpr.evalWith_rename (f : String → String) (us fs : List String) (env : Env)
    (fenv fenv' : List (String × F)) (h : ∀ n ∈ fs, fenv'.lookup (f n) = fenv.lookup n) :
    ∀ e : FExpr, e.within us fs = true →
      (e.rename f).evalWith ops env fenv' = e.evalWith ops env fenv
  | .var n, he => by
    simp only [FExpr.rename, FExpr.evalWith, h n (List.contains_iff_mem.mp he)]
  | .lit _ _, _ => rfl
  | .add a b, he | .sub a b, he | .mul a b, he | .div a b, he => by
    simp only [FExpr.within, Bool.and_eq_true] at he
    simp only [FExpr.rename, FExpr.evalWith, FExpr.evalWith_rename f us fs env fenv fenv' h a he.1,
      FExpr.evalWith_rename f us fs env fenv fenv' h b he.2]
  | .ofU32 _, _ => rfl
  | .pow x _, he | .exponentField x, he => by
    simp only [FExpr.rename, FExpr.evalWith, h x (List.contains_iff_mem.mp he)]
  | .sqrt a, he | .trunc a, he | .floor a, he | .neg a, he => by
    simp only [FExpr.within] at he
    simp only [FExpr.rename, FExpr.evalWith, FExpr.evalWith_rename f us fs env fenv fenv' h a he]
  | .ofBits w, he => by
    simp only [FExpr.within] at he
    simp only [FExpr.rename, FExpr.evalWith, FWord.evalWith_rename ops f fs fenv fenv' h w he]
  | .selectLt a b t e, he => by
    simp only [FExpr.within, Bool.and_eq_true] at he
    simp only [FExpr.rename, FExpr.evalWith,
      FExpr.evalWith_rename f us fs env fenv fenv' h a he.1.1.1,
      FExpr.evalWith_rename f us fs env fenv fenv' h b he.1.1.2,
      FExpr.evalWith_rename f us fs env fenv fenv' h t he.1.2,
      FExpr.evalWith_rename f us fs env fenv fenv' h e he.2]

/-- Renamed declarations compute the same values: for an injective `f`, running the renamed
declarations and evaluating the renamed result `r` gives the value of running the declarations
and evaluating `r`, over every binary32 interface, when the declarations and `r` read only
names in scope (`fDeclsInScope us fs r ds`, as `F32Program.checked` requires) and the renamed
environment `fenv'` agrees through `f` with `fenv` on the `f32` names `fs` in scope before
them. -/
theorem execFDecls_rename (f : String → String) (hf : ∀ a b, f a = f b → a = b) (env : Env)
    (us : List String) (r : FExpr) :
    ∀ (fs : List String) (ds : List (String × FExpr)) (fenv fenv' : List (String × F)),
      fDeclsInScope us fs r ds = true →
      (∀ n ∈ fs, fenv'.lookup (f n) = fenv.lookup n) →
      (execFDecls ops env (renameDecls f ds) fenv').bind ((r.rename f).evalWith ops env) =
        (execFDecls ops env ds fenv).bind (r.evalWith ops env)
  | fs, [], fenv, fenv', hs, h => by
    simp only [fDeclsInScope] at hs
    simp only [renameDecls, List.map_nil, execFDecls, Option.bind_some]
    exact FExpr.evalWith_rename ops f us fs env fenv fenv' h r hs
  | fs, (n, e) :: ds, fenv, fenv', hs, h => by
    simp only [fDeclsInScope, Bool.and_eq_true] at hs
    have he := FExpr.evalWith_rename ops f us fs env fenv fenv' h e hs.1
    simp only [renameDecls, List.map_cons, execFDecls] at he ⊢
    rw [he]
    cases e.evalWith ops env fenv with
    | none => rfl
    | some v =>
      refine execFDecls_rename f hf env us r (n :: fs) ds ((n, v) :: fenv) ((f n, v) :: fenv')
        hs.2 ?_
      intro m hm
      by_cases hmn : m = n
      · subst hmn
        simp [List.lookup_cons]
      · have hfm : f m ≠ f n := fun hfe => hmn (hf m n hfe)
        have ht : m ∈ fs := by
          cases hm with
          | head => exact absurd rfl hmn
          | tail _ ht => exact ht
        simp only [List.lookup_cons, beq_false_of_ne hmn, beq_false_of_ne hfm, h m ht]

end Rename

-- A prefix renames every name, declared or read; the words and powers too.
#guard prefixDecls "a_" [("t", .add (.var "x") (.pow "x" 2)), ("s", .ofBits (.shl (.ofF32 "t") 23))] =
  [("a_t", .add (.var "a_x") (.pow "a_x" 2)), ("a_s", .ofBits (.shl (.ofF32 "a_t") 23))]
-- A renaming that merges `t` and `x` changes the value: `t = x * 2` hides `x`, which `s` reads.
#guard (execFDecls Binary32.rne [] [("t", .mul (.var "x") (.lit 2 0)), ("s", .add (.var "x") (.var "t"))]
    [("x", 0x3F800000)]).bind ((FExpr.var "s").evalWith Binary32.rne []) = some 0x40400000
#guard (execFDecls Binary32.rne [] (renameDecls (fun _ => "y")
    [("t", .mul (.var "x") (.lit 2 0)), ("s", .add (.var "x") (.var "t"))]) [("y", 0x3F800000)]).bind
    ((FExpr.var "y").evalWith Binary32.rne []) = some 0x40800000

end Evidentc.Ir
