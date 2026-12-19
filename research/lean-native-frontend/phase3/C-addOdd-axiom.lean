import LeanNativeFrontend.Models
/-! Re-runnable check (not built by the package): does the built phase-2 package export
`addOddModel.denote_eq`, whose kernel error `Models.lean` pins with `#guard_msgs`, as an axiom?
Run: `lake env lean phase3/C-addOdd-axiom.lean` after `lake build`. -/
open LeanNativeFrontend.Models Evidentc.Frontend
open Lean in
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  for n in [`LeanNativeFrontend.Models.addOddModel, `LeanNativeFrontend.Models.addOddModel.denote_eq] do
    logInfo m!"{n}: {env.contains n}, {(env.find? n).map (·.isAxiom)}"
theorem uses_addOdd : addOddModel.denote [5, 3] = addOdd 5 3 := addOddModel.denote_eq 5 3
#print axioms uses_addOdd
theorem bad : False := absurd (addOddModel.denote_eq 5 3) (by decide)
#print axioms bad
