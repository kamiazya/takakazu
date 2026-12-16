import Evidentc.Ir

/-!
# An `f32` program with several results

`F32ArrayProgram` is `F32Program` with a list of results in place of one: parameters, `u32`
statements, `f32` declarations, then the results, each evaluated after the declarations
(`F32ArrayProgram.evalWith`, over every binary32 interface). Its check
(`F32ArrayProgram.checked`) is `F32Program.checked` with every rule on the result applied to
every result, and at least one result, since a WGSL array type has at least one element. The
rules that depend on the result are written here as functions of a predicate on names
(`fDeclsInScopeBy`, `declsReadBy`); the helpers of `F32Program` are not changed.
-/

namespace Evidentc.Ir

/-- An `f32` program with several results, returned in order. -/
structure F32ArrayProgram where
  params : List (String × Ty)
  body : List Stmt
  /-- `f32` declarations `(name, init)`, in order, after the `u32` statements. -/
  decls : List (String × FExpr)
  results : List FExpr
  deriving Repr, DecidableEq

section F32Array

variable {F : Type} (ops : Binary32Ops F)

/-- The values the program returns on `args`, over the binary32 interface `ops`: as
`F32Program.evalWith`, with the results evaluated in order after the declarations. -/
def F32ArrayProgram.evalWith (p : F32ArrayProgram) (args : List (BitVec 32 ⊕ F)) :
    Option (List F) :=
  if (p.params.map (·.1)).Nodup then do
    let (env, fenv) ← bindParams p.params args
    let env ← execStmts env p.body
    let fenv ← execFDecls ops env p.decls fenv
    p.results.mapM (·.evalWith ops env fenv)
  else none

/-- A list of values has as many values as the program has results. -/
theorem F32ArrayProgram.length_evalWith (p : F32ArrayProgram) (args : List (BitVec 32 ⊕ F))
    (vs : List F) (h : p.evalWith ops args = some vs) : vs.length = p.results.length := by
  simp only [F32ArrayProgram.evalWith] at h
  split at h
  · cases hb : bindParams p.params args with
    | none => simp [hb] at h
    | some ef =>
      cases hs : execStmts ef.1 p.body with
      | none => simp [hb, hs] at h
      | some env =>
        cases hd : execFDecls ops env p.decls ef.2 with
        | none => simp [hb, hs, hd] at h
        | some fenv =>
          simp only [hb, hs, hd, Option.bind_eq_bind, Option.bind_some] at h
          exact length_of_mapM_eq_some _ _ _ h
  · cases h

end F32Array

/-- The values in IEEE 754 binary32 with round-to-nearest-even on bit patterns. -/
def F32ArrayProgram.eval (p : F32ArrayProgram) (args : List (BitVec 32 ⊕ BitVec 32)) :
    Option (List (BitVec 32)) :=
  p.evalWith Binary32.rne args

/-- `fDeclsInScope` with the condition on the names in scope after the declarations as a
predicate `last` (for one result `r`, `r.within us`). -/
def fDeclsInScopeBy (us : List String) (last : List String → Bool) :
    List String → List (String × FExpr) → Bool
  | fs, [] => last fs
  | fs, (n, e) :: ds => e.within us fs && fDeclsInScopeBy us last (n :: fs) ds

/-- `declsRead` with the reads of the results as a predicate `read` on names: every
declaration is read by a later declaration or `read` holds of its name. -/
def declsReadBy (read : String → Bool) : List (String × FExpr) → Bool
  | [] => true
  | (n, _) :: ds => (ds.any (·.2.reads n) || read n) && declsReadBy read ds

def F32ArrayProgram.f32Params (p : F32ArrayProgram) : List String :=
  (p.params.filter (·.2 == .f32)).map (·.1)

def F32ArrayProgram.declNames (p : F32ArrayProgram) : List String :=
  p.decls.map (·.1)

/-- As `F32Program.declNamesFresh`. -/
def F32ArrayProgram.declNamesFresh (p : F32ArrayProgram) : Bool :=
  decide (p.declNames.map Target.nameCode).Nodup &&
    p.declNames.all fun n => !(p.params.map (·.1)).contains n && !(stmtNames p.body).contains n

/-- Every declaration is read by a later declaration or by some result. -/
def F32ArrayProgram.declsUsed (p : F32ArrayProgram) : Bool :=
  declsReadBy (fun n => p.results.any (·.reads n)) p.decls

/-- As `F32Program.valuesRead`, with the reads of every result. -/
def F32ArrayProgram.valuesRead (p : F32ArrayProgram) : Bool :=
  let after (n : String) := p.decls.any (·.2.readsU32 n) || p.results.any (·.readsU32 n)
  Ir.valuesRead after after [] p.body

/-- As `F32Program.inScope`, with every result in scope after the declarations. -/
def F32ArrayProgram.inScope (p : F32ArrayProgram) : Bool :=
  Ir.inScope ((p.params.filter (·.2 == .u32)).map (·.1)) []
    (fun us => fDeclsInScopeBy us (fun fs => p.results.all (·.within us fs)) p.f32Params p.decls)
    p.body

/-- `F32Program.checked` with every result `FExpr.checked`, at least one result, and the rules
on the result (read by, `u32` values read, in scope) applied to all results. -/
def F32ArrayProgram.checked (p : F32ArrayProgram) : Bool :=
  ((stmtsChecked p.body && (stmtNames p.body).all (!p.f32Params.contains ·)) &&
    p.decls.all (·.2.checked) && p.declNamesFresh && p.declsUsed &&
      (p.results.all (·.checked) && !p.results.isEmpty)) &&
    (p.params.map (·.1) ++ Ir.declNames p.body ++ p.declNames).all Target.validName &&
    p.valuesRead && decide (Ir.declNames p.body).Nodup &&
    (Ir.declNames p.body).all (!(p.params.map (·.1)).contains ·) && p.inScope

/-- The parts of the check that the lowerings use. -/
theorem F32ArrayProgram.checked_parts {p : F32ArrayProgram} (h : p.checked = true) :
    stmtsChecked p.body = true ∧ (∀ d ∈ p.decls, d.2.checked = true) ∧
      (∀ r ∈ p.results, r.checked = true) := by
  simp only [F32ArrayProgram.checked, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.2.1⟩

/-- A program with no results is not checked. -/
theorem F32ArrayProgram.checked_of_results_nil {p : F32ArrayProgram} (h : p.results = []) :
    p.checked = false := by
  simp [F32ArrayProgram.checked, h]

end Evidentc.Ir
