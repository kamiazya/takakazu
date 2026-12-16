import Evidentc.Ir.F32ArrayProgram.Defs

/-!
# `F32Program` as a program with one result

`F32Program.toArray` keeps the parameters, the statements and the declarations, and makes the
result a list of one. It keeps the value, as a list of one (`F32Program.toArray_evalWith`), and
the check (`F32Program.toArray_checked`).
-/

namespace Evidentc.Ir

def F32Program.toArray (p : F32Program) : F32ArrayProgram :=
  ⟨p.params, p.body, p.decls, [p.result]⟩

/-- `toArray` keeps the value, as a list of one, over every binary32 interface and on every
list of arguments. -/
theorem F32Program.toArray_evalWith {F : Type} (ops : Binary32Ops F) (p : F32Program)
    (args : List (BitVec 32 ⊕ F)) : p.toArray.evalWith ops args = (p.evalWith ops args).map ([·]) := by
  simp only [F32ArrayProgram.evalWith, F32Program.evalWith, F32Program.toArray]
  split
  · rename_i h
    simp only [h, ite_true]
    cases bindParams p.params args with
    | none => rfl
    | some ef =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases execStmts ef.1 p.body with
      | none => rfl
      | some env =>
        simp only [Option.bind_some]
        cases execFDecls ops env p.decls ef.2 with
        | none => rfl
        | some fenv =>
          simp only [Option.bind_some, List.mapM_cons, List.mapM_nil]
          cases p.result.evalWith ops env fenv <;> rfl
  · rename_i h
    simp only [h, ite_false]
    rfl

theorem fDeclsInScopeBy_single (us : List String) (r : FExpr) :
    ∀ (fs : List String) (ds : List (String × FExpr)),
      fDeclsInScopeBy us (fun fs => r.within us fs) fs ds = fDeclsInScope us fs r ds
  | fs, [] => rfl
  | fs, (n, e) :: ds => by
    simp only [fDeclsInScopeBy, fDeclsInScope, fDeclsInScopeBy_single us r (n :: fs) ds]

theorem declsReadBy_single (r : FExpr) :
    ∀ ds : List (String × FExpr), declsReadBy (fun n => r.reads n) ds = declsRead r ds
  | [] => rfl
  | (n, _) :: ds => by simp only [declsReadBy, declsRead, declsReadBy_single r ds]

/-- `toArray` keeps the check. -/
theorem F32Program.toArray_checked (p : F32Program) : p.toArray.checked = p.checked := by
  simp only [F32ArrayProgram.checked, F32Program.checked, F32Program.toArray,
    F32ArrayProgram.declsUsed, F32Program.declsUsed, declsReadBy_single,
    F32ArrayProgram.inScope, F32Program.inScope, F32ArrayProgram.f32Params, F32Program.f32Params,
    fDeclsInScopeBy_single, F32ArrayProgram.valuesRead, F32Program.valuesRead,
    F32ArrayProgram.declNamesFresh, F32Program.declNamesFresh, F32ArrayProgram.declNames,
    F32Program.declNames, List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.or_false,
    Bool.and_true, List.isEmpty_cons, Bool.not_false, declsReadBy_single, fDeclsInScopeBy_single]
  rfl

/-- Kernel-decided: a program with no results is not checked. -/
theorem F32ArrayProgram.noResults_not_checked :
    (F32ArrayProgram.mk [("x", .f32)] [] [] []).checked = false := by decide +kernel

end Evidentc.Ir
