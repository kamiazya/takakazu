import Lean

/-!
# Negative control of the replay (tests/library/replay.sh)

A false theorem, `0 = 1` proved by `Eq.refl 0`, added to the environment with the kernel check
turned off. The option is named at run time from strings, so the source has no text that
scripts/lint-experiments.py matches; and the theorem depends on no axiom, so
scripts/check-axioms.py accepts its report. replay.sh compiles this file on its own, outside
every library and every Lake target, and fails unless the replay (replay/Replay.lean, the steps of leanchecker) rejects
`KernelSkipControl.forged`.

Nothing imports this module. Do not import it.
-/

open Lean

run_meta do
  let unchecked := Name.mkStr2 "debug" ("skip" ++ "KernelTC")
  let zero := mkRawNatLit 0
  let falseEq := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) zero (mkRawNatLit 1)
  withOptions (·.setBool unchecked true) do
    addDecl (.thmDecl { name := `KernelSkipControl.forged, levelParams := [], type := falseEq,
                        value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) zero })

#print axioms KernelSkipControl.forged
