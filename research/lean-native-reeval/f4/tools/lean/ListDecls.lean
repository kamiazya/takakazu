import F4.Reg
open Lean

/-! Prints `#print axioms <name>` for every theorem and definition of the `F4` modules (adapted from lnf/f2 tools/lean/ListDecls.lean) that is
not compiler-internal, sorted by name. -/

#eval show CoreM Unit from do
  let env ← getEnv
  let mut out : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`F4).isPrefixOf mod do continue
    if n.isInternalDetail then continue
    match ci with
    | .thmInfo _ | .defnInfo _ | .axiomInfo _ => out := out.push s!"#print axioms {n}"
    | _ => pure ()
  IO.println ("\n".intercalate (out.qsort (· < ·)).toList)
