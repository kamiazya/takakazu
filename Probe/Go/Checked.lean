import Probe.Go.Lower
import Probe.Go.Print
import Evidentc.Transform.Program
import Evidentc.Transform.Repr
import Evidentc.Transform.Refusal
import Evidentc.Backend.Open

/-!
# The Go lowering as instances of the existing interfaces (H1)

Nothing in `Evidentc.Transform` or `Evidentc.Backend` is changed. The instances are:

* `goCheckedE name : CheckedE irU32 goU32 (Refusal.Kind × String)`: the checked lowering with
  the existing refusal kinds: `capability` for a rotation or a loop (not realized by this Go
  lowering), `precondition` for a program that fails the IR's check or uses a Go reserved word.
* `goChecked name : Checked irU32 goU32`, its rendering (`CheckedE.toChecked`), and
  `goArrayChecked name : Checked irArray goArray` for several result words (`irArray` is the
  existing language of `Evidentc.Transform.Repr`).
  The relation of inputs and of observations is equality (`Checked.Exact`).
* `goChain name`: the existing rewrite (`Transform.rewriteChecked`) composed with
  `goChecked` (`Checked.comp`); `rewrite_toGo_eval` follows from `Checked.Exact.comp` and
  `Checked.Exact.eval_eq` without a new proof about the rewrite.
* `goOpenAdapter`: an `Evidentc.Backend.OpenAdapter` (own issue type, offers `exact`).
-/

namespace Probe.Go

open Evidentc Evidentc.Transform

/-- The `u32` functions of the Go AST. -/
abbrev goU32 : Lang (List (BitVec 32)) (Option (BitVec 32)) := ⟨U32FnDef, U32FnDef.eval⟩

/-- The array functions of the Go AST. -/
abbrev goArray : Lang (List (BitVec 32)) (Option (List (BitVec 32))) :=
  ⟨ArrayFnDef, ArrayFnDef.eval⟩

def capabilityMessage : String :=
  "the Go lowering does not realize rotate_left (rotl) or loop"

def goNamesMessage : String :=
  "a parameter or declared name is a Go keyword or predeclared identifier"

/-- The checked lowering with typed refusals. The order of the tests fixes which refusal a
program with several problems gets: capability first. -/
def toGoE? (name : String) (p : Ir.Program) : Except (Refusal.Kind × String) U32FnDef :=
  if !(goSupportedStmts p.body && goSupportedExpr p.result) then .error (.capability, capabilityMessage)
  else if !p.checked then .error (.precondition, Ir.Program.uncheckedMessage)
  else if !goNamesOk (p.params ++ Ir.declNames p.body) then .error (.precondition, goNamesMessage)
  else .ok (toGo name p)

def toGoArrayE? (name : String) (p : Ir.ArrayProgram) :
    Except (Refusal.Kind × String) ArrayFnDef :=
  if !(goSupportedStmts p.body && p.results.all goSupportedExpr) then
    .error (.capability, capabilityMessage)
  else if !p.checked then .error (.precondition, Ir.Program.uncheckedMessage)
  else if !goNamesOk (p.params ++ Ir.declNames p.body) then .error (.precondition, goNamesMessage)
  else .ok (toGoArray name p)

theorem toGoE?_ok {name : String} {p : Ir.Program} {f : U32FnDef} (h : toGoE? name p = .ok f) :
    p.checked = true ∧ goOk p = true ∧ f = toGo name p := by
  unfold toGoE? at h
  by_cases h1 : goSupportedStmts p.body && goSupportedExpr p.result
  · by_cases h2 : p.checked
    · by_cases h3 : goNamesOk (p.params ++ Ir.declNames p.body)
      · simp only [h1, h2, h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Except.ok.injEq] at h
        refine ⟨h2, ?_, h.symm⟩
        simp only [goOk, Bool.and_eq_true] at h1 ⊢
        exact ⟨h1, h3⟩
      · simp [h1, h2, h3] at h
    · simp [h1, h2] at h
  · simp [h1] at h

theorem toGoArrayE?_ok {name : String} {p : Ir.ArrayProgram} {f : ArrayFnDef}
    (h : toGoArrayE? name p = .ok f) :
    p.checked = true ∧ goOkArray p = true ∧ f = toGoArray name p := by
  unfold toGoArrayE? at h
  by_cases h1 : goSupportedStmts p.body && p.results.all goSupportedExpr
  · by_cases h2 : p.checked
    · by_cases h3 : goNamesOk (p.params ++ Ir.declNames p.body)
      · simp only [h1, h2, h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Except.ok.injEq] at h
        refine ⟨h2, ?_, h.symm⟩
        simp only [goOkArray, Bool.and_eq_true] at h1 ⊢
        exact ⟨h1, h3⟩
      · simp [h1, h2, h3] at h
    · simp [h1, h2] at h
  · simp [h1] at h

/-- Whatever the checked lowering accepts returns what the IR program returns. -/
theorem toGoE?_eval (name : String) (p : Ir.Program) (f : U32FnDef) (hf : toGoE? name p = .ok f)
    (args : List (BitVec 32)) : f.eval args = p.eval args := by
  obtain ⟨h, hg, rfl⟩ := toGoE?_ok hf
  exact toGo_eval name p h hg args

theorem toGoArrayE?_eval (name : String) (p : Ir.ArrayProgram) (f : ArrayFnDef)
    (hf : toGoArrayE? name p = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args := by
  obtain ⟨h, hg, rfl⟩ := toGoArrayE?_ok hf
  exact toGoArray_eval name p h hg args

/-! ## Instances -/

def goCheckedE (name : String) : CheckedE irU32 goU32 (Refusal.Kind × String) where
  run p := toGoE? name p
  inRel y x := y = x
  outRel a b := a = b
  sound p q hq y x hyx := by subst hyx; exact (toGoE?_eval name p q hq y).symm

def renderRefusal : Refusal.Kind × String → String
  | (k, m) => reprStr k ++ ": " ++ m

def goChecked (name : String) : Checked irU32 goU32 := (goCheckedE name).toChecked renderRefusal

def goArrayCheckedE (name : String) : CheckedE irArray goArray (Refusal.Kind × String) where
  run p := toGoArrayE? name p
  inRel y x := y = x
  outRel a b := a = b
  sound p q hq y x hyx := by subst hyx; exact (toGoArrayE?_eval name p q hq y).symm

def goArrayChecked (name : String) : Checked irArray goArray :=
  (goArrayCheckedE name).toChecked renderRefusal

theorem goChecked_exact (name : String) : (goChecked name).Exact := ⟨fun _ => rfl, fun _ _ h => h⟩

theorem goArrayChecked_exact (name : String) : (goArrayChecked name).Exact :=
  ⟨fun _ => rfl, fun _ _ h => h⟩

/-! ## Composition with the existing rewrite -/

def goChain (name : String) : Checked irU32 goU32 := rewriteChecked.comp (goChecked name)

theorem goChain_exact (name : String) : (goChain name).Exact :=
  (Checked.ofTotal_exact _ _).comp (goChecked_exact name)

/-- Rewrite (constant folding, sharing, Horner), then lower to Go: what is accepted returns what
the original program returns. From the composition only. -/
theorem rewrite_toGo_eval (name : String) (p : Ir.Program) (f : U32FnDef)
    (hf : (goChain name).run p = .ok f) (args : List (BitVec 32)) : f.eval args = p.eval args :=
  (goChain_exact name).eval_eq (S := irU32) (T := goU32) hf args

/-! ## As an open adapter -/

def goLegal (p : Ir.Program) : Bool := p.checked && goOk p

def goOpenAdapter : Backend.OpenAdapter where
  Issue := Refusal.Kind × String
  issues p := if goLegal p then [] else
    match toGoE? "f" p with
    | .error e => [e]
    | .ok _ => [(.internal, "inconsistent")]
  legal := goLegal
  legal_iff p := by
    by_cases h : goLegal p
    · simp [h]
    · simp only [h, Bool.false_eq_true, false_iff, ↓reduceIte]
      split <;> simp
  Ast := U32FnDef
  lower := toGo
  eval := U32FnDef.eval
  print := U32FnDef.print
  sound name p h args := by
    simp only [goLegal, Bool.and_eq_true] at h
    exact toGo_eval name p h.1 h.2 args
  offers := .exact
  offers_sound name p h args := by
    simp only [goLegal, Bool.and_eq_true] at h
    rw [toGo_eval name p h.1 h.2 args]
    exact Backend.Relation.relates_exact_iff.mpr rfl

end Probe.Go
