import F4.Reg
/-!
F4 selection step (meta code, run with `lean --run`). For every Export of `F4.Exports.all`:
read the plan for `(model, need)` from F2's registry (`F2.R.planFor`, `F2.R.plans`), and take the
selected realization's runtime roots from its `impl` field: the fixture definitions (prefix `F4`,
not constructors or projections) that occur in `impl` after `whnf` of the realization.
Prints one JSON object per Export.
-/
open Lean Meta

def fixtureRoots (r : Name) : MetaM (Array Name) := do
  let v ← whnf (mkConst r)
  unless v.getAppFn.isConstOf ``F2.Realization.mk && v.getAppNumArgs == 7 do
    throwError "realization {r} is not Realization.mk after whnf: {v}"
  let impl := v.getAppArgs[6]!
  let env ← getEnv
  let cs := impl.getUsedConstants.filter fun c =>
    (`F4).isPrefixOf c && (match env.find? c with | some (.defnInfo _) => true | _ => false) &&
      !env.isProjectionFn c
  return cs.qsort (·.toString < ·.toString)

def esc (s : String) : String := (Json.str s).compress

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `F4.Reg }] {} (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := { fileName := "<f4-select>", fileMap := default }
  for e in F4.Exports.all do
    let act : MetaM String := do
      let verdict ← F2.R.planFor e.model e.need
      match ← F2.R.plans e.model e.need with
      | [(r, d)] =>
        let roots ← fixtureRoots r
        return s!"\{\"export\":{esc e.name},\"model\":{esc e.model.toString},\"need\":{esc e.need.toString}," ++
          s!"\"device\":{esc e.device},\"claims\":[{",".intercalate (e.claims.map (esc ·.toString))}]," ++
          s!"\"extras\":[{",".intercalate (e.extras.map esc)}],\"control\":{e.control}," ++
          s!"\"verdict\":{esc verdict},\"plan\":{esc d.toString},\"realization\":{esc r.toString}," ++
          s!"\"runtime_roots\":[{",".intercalate (roots.toList.map (esc ·.toString))}]}"
      | _ => return s!"\{\"export\":{esc e.name},\"verdict\":{esc verdict},\"realization\":null}"
    let (s, _) ← (act.run' {} {}).toIO ctx { env }
    IO.println s
  return 0
