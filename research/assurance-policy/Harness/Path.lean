import Evidentc.Realization.PolicyExamples

/-!
# The path under test, as one argument

The grid harness (`Harness.Grid`) and the single cases (`Harness.Cases`) take the policy path as
one value of `PathOps`, specialised to the fixture of section 3 (`scale`, `needBoth`,
`wordConvention`). `product` is the library at T. The zero copy and each mutant build their own
value from `Copy/Path.lean` or `Mutants/M<k>.lean` (`Main/*.lean`).

The selection record, and with it its strict view, is read only from what `selectUnder`
returns: when the selection is refused, `selectUnder` returns the decision and no record.
-/

namespace AssurancePolicyTrial.Harness

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization
open Evidentc.Realization.OfferExamples (needBoth)
open Evidentc.Realization.Examples (scale)

/-- An offer of the fixture. -/
abbrev O := Offer scale needBoth wordConvention

/-- The policy path under test. -/
structure PathOps where
  /-- `Policy.request`. -/
  request : Policy → Request
  /-- The strict entry `Plan.check`. -/
  check : Request → List Assurance.Claim → List Site → (p : Plan scale needBoth) →
    Lowering wordConvention p.chosen → Bounds needBoth wordConvention → String →
    Except (List Refusal) Code
  /-- `Plan.checkUnder`. -/
  checkUnder : Policy → List Assurance.Claim → List Site → (p : Plan scale needBoth) →
    Lowering wordConvention p.chosen → Bounds needBoth wordConvention → String →
    Except (List Refusal) Generated
  /-- `Offer.selectUnder`. -/
  selectUnder : Policy → Quality.Requirement → Bounds needBoth wordConvention →
    List Assurance.Claim → List Site → String → List O →
    Except Selection.Decision (Offer.PolicySelected scale needBoth wordConvention)
  /-- `Offer.generateUnder`. -/
  generateUnder : Policy → Quality.Requirement → Bounds needBoth wordConvention →
    List Assurance.Claim → List Site → String → List O →
    Except (Selection.Decision ⊕ List Refusal)
      (Offer.PolicySelected scale needBoth wordConvention × Generated)

/-- The library at T. -/
def product : PathOps where
  request := Policy.request
  check := Plan.check
  checkUnder := Plan.checkUnder
  selectUnder := Offer.selectUnder
  generateUnder := Offer.generateUnder

end AssurancePolicyTrial.Harness
