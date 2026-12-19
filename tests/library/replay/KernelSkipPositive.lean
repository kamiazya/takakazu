import Lean

/-!
# Positive control of the replay (tests/library/replay.sh)

The same construction as KernelSkipControl.lean (the kernel check turned off by an option named
at run time, then `addDecl`), with a true theorem: `0 = 0` proved by `Eq.refl 0`. replay.sh
fails unless the replay accepts it, so the rejection of the negative control comes from its
false statement, not from the way it was added.

Nothing imports this module. Do not import it.
-/

open Lean

run_meta do
  let unchecked := Name.mkStr2 "debug" ("skip" ++ "KernelTC")
  let zero := mkRawNatLit 0
  let trueEq := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) zero zero
  withOptions (·.setBool unchecked true) do
    addDecl (.thmDecl { name := `KernelSkipPositive.sound, levelParams := [], type := trueEq,
                        value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) zero })

#print axioms KernelSkipPositive.sound
