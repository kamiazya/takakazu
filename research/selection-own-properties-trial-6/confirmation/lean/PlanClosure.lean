import Lean
import Evidentc.Realization.Plan
import Evidentc.Realization.Select

/-!
# Does `Plan.check` reach `Select`? (E′'s `Plan.lean`, the same blob as main's, `a418474b…`)

Walks every constant reached from `Evidentc.Realization.Plan.check` (types and values,
transitively, through definitions, theorems, opaque constants and the constructors and
recursors of inductive types) and reports the modules reached, and every reached constant of
the module `Evidentc.Realization.Select`.
-/
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let root := ``Evidentc.Realization.Plan.check
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | logInfo m!"unknown constant {n}"; continue
    let mut cs := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then cs := cs ++ v.getUsedConstants
    match ci with
    | .inductInfo i => cs := cs ++ i.ctors.toArray
    | _ => pure ()
    for c in cs do
      unless seen.contains c do todo := todo.push c
  let mods := seen.toList.filterMap fun n =>
    (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let modSet := mods.foldl (fun (s : NameSet) m => s.insert m) {}
  logInfo m!"Plan.check reaches {seen.size} constants in {modSet.size} modules"
  logInfo m!"modules reached under Evidentc.Realization: \
    {modSet.toList.filter (fun m => (`Evidentc.Realization).isPrefixOf m)}"
  let sel := seen.toList.filter fun n =>
    (env.getModuleIdxFor? n).any fun i => env.header.moduleNames[i.toNat]! == `Evidentc.Realization.Select
  logInfo m!"constants of Evidentc.Realization.Select reached: {sel.length} {sel}"
  logInfo m!"Candidate.profile reached: {seen.contains ``Evidentc.Realization.Selection.Candidate.profile}; \
    Candidate.facts reached: {seen.contains ``Evidentc.Realization.Selection.Candidate.facts}"
