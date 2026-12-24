import Lean

/-!
# Evidence: the axioms a gated constant may depend on

`#generate_with_evidence` (`Evidentc.Realization.Evidence.Gate`) refuses unless every constant
it evaluates or asks the kernel to reduce depends on Lean's three standard axioms only
(`standardAxioms`); `Internal.outsideAxioms` collects the others. The mark scan (`MarkScan`)
judges a `@[csimp]` theorem by the same list.

The public part is the list `standardAxioms`. No theorem is stated here: that the command
collects the axioms of its roots with `Internal.outsideAxioms` is meta-level, recorded in the
report's `axioms` verdict.
-/

namespace Evidentc.Realization.Evidence

open Lean

/-- The axioms a gated constant may depend on: Lean's three standard axioms. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

namespace Internal

/-- The axioms of `axs` outside the standard ones, in the order of their names. -/
def outsideStandard (axs : Array Name) : List Name :=
  (axs.toList.filter fun a => !standardAxioms.contains a).mergeSort fun a b =>
    a.toString ≤ b.toString

/-- **The axioms outside the standard ones** that the constants `cs` depend on, each once, in
the order of `cs`. -/
def outsideAxioms {m : Type → Type} [Monad m] [MonadEnv m] (cs : List Name) : m (List Name) := do
  let mut out : List Name := []
  for c in cs do
    out := out ++ outsideStandard (← collectAxioms c)
  return out.eraseDups

end Internal

end Evidentc.Realization.Evidence
