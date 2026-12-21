import Evidentc.Realization.Feasible
import Evidentc.Realization.OfferExamples

/-!
# The counterexample of selection time and plan time, under one policy

`OfferExamples` keeps the stage 1 limit: `selectWithAllowing` with `reviewModel` allowed in a
caller profile chooses `direct`, and the strict `Plan.check` then refuses its plan on the
further requirement `reviewedAbout`. Here the same requirement, with the same claims, is put in
one policy (`reviewedPolicy`) that allows `reviewModel` for `reviewedAbout` only, and
`Offer.generateUnder` reads it at selection and at plan time: `direct` is chosen and its code is
returned, with `reviewModel` adopted for `reviewedAbout` and nothing for the own claim. Under the
strict policy of the same request nothing is chosen.

What is evaluated (`#guard`, compiled code): the decisions and the generated text, which depend
on the printer. That the policy is the one stated and that the chosen offer's plan passes the
check under it are theorems for every input (`Offer.generateUnder_adopted`,
`Offer.selectUnder_check`).
-/

namespace Evidentc.Realization.PolicyExamples

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization.Examples
open Evidentc.Realization.OfferExamples

/-- The request `askReviewedAbout` as a policy that allows `reviewModel` for `reviewedAbout`
only. -/
def reviewedPolicy : Policy :=
  { evidence := .proven, further := [{ toFurther := reviewedAbout, allowed := ["reviewModel"] }] }

/-- From the offers to code under `pol`, with the claims `reviewAssumed :: claims`. -/
def generate (pol : Policy) :
    Except (Selection.Decision ⊕ List Refusal)
      (Offer.PolicySelected scale needBoth wordConvention × Generated) :=
  Offer.generateUnder pol accuracyFirst boundsBoth (reviewAssumed :: claims) [.rust, .wgsl]
    "scale" [splitOffer, fixedOffer, directOffer]

-- Under the policy: `direct` is chosen, its Rust text is returned, and `reviewModel` is adopted
-- for `reviewedAbout`, nothing for the own claim.
#guard match generate reviewedPolicy with
  | .ok (s, g) =>
    s.record.record.decision == .chosen "direct" (some Metrics.divisions) &&
      (match g.code with
       | .rust f => f.print == directRust
       | .wgsl _ => false) &&
      g.adopted.map (·.2) == [[], ["reviewModel"]] &&
      s.record.adopted == some ("direct", ["reviewModel"]) &&
      s.record.record.profile == none
  | .error _ => false

-- Under the strict policy of the same request: nothing is chosen.
#guard match generate askReviewedAbout.strict with
  | .error (.inl .refused) => true
  | _ => false

end Evidentc.Realization.PolicyExamples
