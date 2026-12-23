import Evidentc.Realization.GenerateExamples
import Lean

/-!
# Research: an axiom gate for offers

Research prototype, outside the `Evidentc` library (its globs do not select this directory), so
the library check and its axiom shards do not read it. Run from the repository root after
`lake build Evidentc.Realization.GenerateExamples`:

    lake env lean tests/research/offer-gate/OfferAxiomGate.lean

**The hole.** An `Entry` holds its proof as a value, `proof : Option (PLift (contract.Holds _))`,
and `Offer.generate` reads only whether it is present (`Offer.plan?`). An offer whose proof is
`sorry` is therefore accepted, and since proofs are irrelevant it is even definitionally equal
to the offer with the real proof (`sorryOffer_eq`). The library's axiom check
(`tests/library/Axioms.lean`) lists theorems only, and the nested proofs that Lean abstracts
out of a definition (`*.proof_1`) are internal details it skips, so no check reads the axioms of
an offer definition.

**The gate.** `#offer_axiom_gate c₁ c₂ …` collects, for each named constant, the axioms it
depends on (`Lean.collectAxioms`, transitive over the value and the type of every constant
reached), and logs an error, failing the file, when any of them is outside
`{propext, Classical.choice, Quot.sound}`. It is an allowlist: `sorryAx`, the auxiliary axiom
that `native_decide` adds (in this toolchain `<decl>._native.native_decide.ax_*`; no
`Lean.ofReduceBool` is reported) and an axiom a user declares (`userAxOffer`) are all outside
it. Otherwise it logs one `accept` line per constant. The controls below pin each verdict with
`#guard_msgs`, so this file itself builds.

**These controls are evidence only when run by hand**: no `check.sh` and no CI job runs this
directory.

What the gate does not cover:

* **Only the constants named to it.** An offer written inline inside an unnamed term is covered
  only by naming a constant that contains it, as `sorryInput` shows. **Open requirement**: the
  gate must name the exact `GenerationInput` constant passed to `Offer.generate`, and a test or
  CI step must enforce that it does; nothing here enforces it.
* **The source and its metaprograms are trusted.** A metaprogram in the same file can add a
  false theorem with `debug.skipKernelTC`; `collectAxioms` then reports nothing for it and the
  gate accepts an offer built on it (`KernelBypass.lean` pins this). The remedy is to replay the
  environment with the kernel, for example with the toolchain's `lean4checker` (LeanChecker),
  which this prototype does not do.
* **Compiled code.** `collectAxioms` reads kernel terms, not the code that runs: under
  `@[implemented_by]` or `@[extern]` the gate accepts while `#eval` computes something else
  (for a field whose kernel term is `5`, `#eval` gives `6`). Every `#guard` in this directory
  runs compiled code and shares this gap.
* **Imported `.olean` files**, whose axiom lists `collectAxioms` reads as recorded when they
  were written.
-/

open Lean Elab Command

namespace OfferGate

/-- The axioms an offer may depend on: Lean's three standard axioms. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The axioms of `axs` outside the standard ones, in the order of their names. -/
def outsideStandard (axs : Array Name) : List Name :=
  (axs.toList.filter fun a => !standardAxioms.contains a).mergeSort fun a b =>
    a.toString ≤ b.toString

/-- `#offer_axiom_gate c₁ c₂ …`: accept each constant whose axioms are all standard, refuse
(an error) each that depends on any other. -/
syntax (name := offerAxiomGate) "#offer_axiom_gate" (ppSpace ident)+ : command

@[command_elab offerAxiomGate] def elabOfferAxiomGate : CommandElab
  | `(#offer_axiom_gate $ids*) => do
    for id in ids do
      let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
      let axs ← collectAxioms name
      match outsideStandard axs with
      | [] => logInfo m!"accept {name}: {axs.toList.map (·.toString) |>.mergeSort}"
      | out => logErrorAt id m!"refuse {name}: depends on {out}"
  | _ => throwUnsupportedSyntax

end OfferGate

namespace OfferGate.Controls

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization
  Evidentc.Realization.Examples Evidentc.Realization.RangeExamples
  Evidentc.Realization.OfferExamples Evidentc.Realization.FeasibleExamples

/-! ## Accepted: the existing examples and the generation itself -/

/--
info: accept Evidentc.Realization.OfferExamples.directAt: [Quot.sound, propext]
---
info: accept Evidentc.Realization.OfferExamples.splitRust: [Quot.sound, propext]
---
info: accept Evidentc.Realization.OfferExamples.directTestedAt: [Quot.sound, propext]
---
info: accept Evidentc.Realization.GenerateExamples.narrowOffer: [Quot.sound, propext]
---
info: accept Evidentc.Realization.FeasibleExamples.directClaims: [propext]
---
info: accept Evidentc.Realization.FeasibleExamples.input: [Quot.sound, propext]
---
info: accept Evidentc.Realization.Offer.generate: [Classical.choice, Quot.sound, propext]
-/
#guard_msgs in
#offer_axiom_gate OfferExamples.directAt OfferExamples.splitRust OfferExamples.directTestedAt
  GenerateExamples.narrowOffer directClaims input Offer.generate

/-! ## Refused: a proof by `sorry` -/

/-- warning: declaration uses `sorry` -/
#guard_msgs in
/-- The entry of `direct` in Rust with its proof replaced by `sorry`. -/
def sorryEntry : Entry scale needSmall direct.impl .rust :=
  { directEntry .rust with proof := some ⟨sorry⟩ }

/-- `direct` in Rust with the `sorry` entry. -/
def sorryOffer : Offer scale needSmall wordConvention :=
  { directAt .rust with entries := [sorryEntry] }

/-- **The hole, as a theorem**: proofs are irrelevant, so the offer with a `sorry` proof is the
offer with the real one, and no function of an offer, `Offer.generate` included, can tell them
apart. (Its axiom report names `sorryAx`, through `sorryOffer` in the statement; the proof is
`rfl`.) -/
theorem sorryOffer_eq : sorryOffer = directAt .rust := rfl

/-- The input with the `sorry` offer and the claims of `direct`. -/
def sorryInput : GenerationInput scale needSmall wordConvention := input [sorryOffer] directClaims

/-- The generation of `sorryInput` is that of the input with the proved offer. -/
theorem sorryInput_generate :
    Offer.generate sorryInput = Offer.generate (input [directAt .rust] directClaims) := by
  rw [sorryInput, sorryOffer_eq]

-- The generation of the `sorry` offer succeeds, choosing it (compiled code).
#guard match Offer.generate sorryInput with
  | .ok g => g.record.chosen == (directAt .rust).candidateId
  | .error _ => false

/--
error: refuse OfferGate.Controls.sorryOffer: depends on [sorryAx]
---
error: refuse OfferGate.Controls.sorryInput: depends on [sorryAx]
-/
#guard_msgs in
#offer_axiom_gate sorryOffer sorryInput

/-! ## Refused: a proof by native evaluation -/

/-- The entry of `direct` in Rust with its fit proved by `native_decide`. -/
def nativeEntry : Entry scale needSmall direct.impl .rust :=
  { directEntry .rust with
    fit := .fits ⟨fun a (h : a < 65536) =>
      Nat.lt_of_le_of_lt (by omega : 7 * a ≤ 7 * 65535) (by native_decide : 7 * 65535 < 2 ^ 32),
      rfl, rfl⟩ }

/-- `direct` in Rust with the `native_decide` entry. -/
def nativeOffer : Offer scale needSmall wordConvention :=
  { directAt .rust with entries := [nativeEntry] }

-- The generation accepts the native offer too, choosing it (compiled code).
#guard match Offer.generate (input [nativeOffer] directClaims) with
  | .ok g => g.record.chosen == (directAt .rust).candidateId
  | .error _ => false

/--
error: refuse OfferGate.Controls.nativeOffer: depends on [OfferGate.Controls.nativeEntry._native.native_decide.ax_2]
-/
#guard_msgs in
#offer_axiom_gate nativeOffer

/-! ## Refused: an axiom a user declares -/

/-- A user axiom, here stating the contract of `direct` outright. -/
axiom directHoldsAx : direct.contract.Holds direct.impl.impl

/-- `direct` in Rust with its proof replaced by the user axiom. -/
def userAxOffer : Offer scale needSmall wordConvention :=
  { directAt .rust with entries := [{ directEntry .rust with proof := some ⟨directHoldsAx⟩ }] }

/--
error: refuse OfferGate.Controls.userAxOffer: depends on [OfferGate.Controls.directHoldsAx]
-/
#guard_msgs in
#offer_axiom_gate userAxOffer

end OfferGate.Controls
