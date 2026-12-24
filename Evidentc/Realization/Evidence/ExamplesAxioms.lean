import Evidentc.Realization.Evidence.Examples

/-!
# The gate on axioms outside the standard ones

Three controls whose constants depend on an axiom outside `standardAxioms`: an entry whose
proof names a theorem that does not exist (the elaboration error leaves `sorryAx`), an entry
whose fit is proved by `native_decide` (which adds an axiom of its own), and a `@[csimp]`
equation that rests on an elaboration error. Each is refused. They stay in a module of their
own that nothing imports, so that no module another one imports carries `sorryAx` or a
`native_decide` axiom. Compiled code runs the command; the result is a test of these inputs,
not a theorem.
-/

namespace Evidentc.Realization.Evidence.ExamplesAxioms

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization
  Evidentc.Realization.Examples Evidentc.Realization.OfferExamples
  Evidentc.Realization.Evidence Evidentc.Realization.Evidence.Examples

/-! ## A reference to a theorem that does not exist -/

/-- error: Unknown identifier `noSuchTheorem` -/
#guard_msgs in
/-- The entry of `direct` with a proof that names a theorem that does not exist. -/
def brokenEntry : Entry scale needSmall direct.impl .rust :=
  { directEntry .rust with proof := some ⟨noSuchTheorem⟩ }

/-- `direct` in Rust with the broken entry. -/
def brokenOffer : Offer scale needSmall wordConvention :=
  { directAt .rust with entries := [brokenEntry] }

def brokenInput : GenerationInput scale needSmall wordConvention :=
  { goodInput with offers := [brokenOffer] }

def brokenJob : Job scale needSmall wordConvention :=
  { input := brokenInput, submission := goodSub }

-- The broken offer passes the judgement (compiled code): the hole the axiom verdict closes.
#guard (match deriveClaims brokenInput refs envs [runOf goodFile] with
  | .ok d => match judge d (some (issued 1)) [] with | .ok _ => true | _ => false
  | .error _ => false)

/--
error: refuse Evidentc.Realization.Evidence.ExamplesAxioms.brokenJob: not verified: axioms fail: depends on [sorryAx]
-/
#guard_msgs in
#generate_with_evidence brokenJob

/-! ## An axiom outside the standard ones -/

/-- The entry of `direct` with its fit proved by native evaluation. -/
def nativeEntry : Entry scale needSmall direct.impl .rust :=
  { directEntry .rust with
    fit := .fits ⟨fun a (h : a < 65536) =>
      Nat.lt_of_le_of_lt (by omega : 7 * a ≤ 7 * 65535) (by native_decide : 7 * 65535 < 2 ^ 32),
      rfl, rfl⟩ }

def nativeInput : GenerationInput scale needSmall wordConvention :=
  { goodInput with offers := [{ directAt .rust with entries := [nativeEntry] }] }

def nativeJob : Job scale needSmall wordConvention :=
  { input := nativeInput, submission := goodSub }

/--
error: refuse Evidentc.Realization.Evidence.ExamplesAxioms.nativeJob: not verified: axioms fail: depends on [Evidentc.Realization.Evidence.ExamplesAxioms.nativeEntry._native.native_decide.ax_2]
-/
#guard_msgs in
#generate_with_evidence nativeJob

/-! ## A `@[csimp]` equation that rests on an elaboration error -/

/-- A function the printer reaches, whose `@[csimp]` equation rests on an elaboration error (it
leaves `sorryAx`). The equation is a `def`, which `@[csimp]` accepts: a `theorem` resting on
`sorryAx` would be refused by the library's own axiom check, which a control may not weaken. -/
def badName (_ : Unit) : String := "scale"
def badNameFast (_ : Unit) : String := "scale"

/-- error: Unknown identifier `noSuchEquation` -/
#guard_msgs in
@[csimp] def badName_eq : @badName = @badNameFast := noSuchEquation

def badCsimpJob : Job scale needSmall wordConvention :=
  { goodJob with input := { goodInput with name := badName () } }

/--
error: refuse Evidentc.Realization.Evidence.ExamplesAxioms.badCsimpJob: not verified: axioms fail: depends on [sorryAx]; printed text unchecked: substitution marks csimp Evidentc.Realization.Evidence.ExamplesAxioms.badName (its theorem Evidentc.Realization.Evidence.ExamplesAxioms.badName_eq depends on [sorryAx])
-/
#guard_msgs in
#generate_with_evidence badCsimpJob

end Evidentc.Realization.Evidence.ExamplesAxioms
