import Evidentc.Realization.Feasible
import Evidentc.Realization.CollectExamples

/-!
# Examples of the selection among feasible offers

On the fixtures of `Evidentc.Realization.OfferExamples` and `CollectExamples`, with the range of
`needSmall`, a proven request and two claims about the Rust text of `direct` (its claim and the
code link):

* `direct` in Rust is chosen, and its plan passes `Plan.check` (the `#guard`s);
* `split` in Rust fits and has its proof, but has no claim: dropped as `unmetAssurance`;
* `direct` in WGSL does not fit `needSmall`: dropped as `unfit .site`;
* without the code link, `direct` is dropped too, and nothing is chosen;
* an offer whose one entry is unknown is dropped as `fitUnknown`, not as `unfit`.
-/

namespace Evidentc.Realization.FeasibleExamples

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization.Examples
  Evidentc.Realization.RangeExamples Evidentc.Realization.OfferExamples
  Evidentc.Realization.CollectExamples

/-- The claim of `direct`, and the code link, about its Rust text below `65536`. -/
def directClaims : List Assurance.Claim :=
  [provenAbout "direct" .rust directRust 0 65535,
    provenAbout codeLinkClaim .rust directRust 0 65535]

/-- The input with the offers `offers` and the claims `claims`. -/
def input (offers : List (Offer scale needSmall wordConvention)) (claims : List Assurance.Claim) :
    GenerationInput scale needSmall wordConvention where
  request := askProven
  range := smallRange
  claims
  available := [.rust, .wgsl]
  name := "scale"
  quality := leastFirst
  profile := []
  offers

/-- The name of a drop reason, for the examples. -/
def reasonName : DropReason → String
  | .unfit _ => "unfit"
  | .fitUnknown _ => "fitUnknown"
  | .noFit => "noFit"
  | .ambiguous _ => "ambiguous"
  | .siteUnavailable _ => "siteUnavailable"
  | .noProof => "noProof"
  | .notGenerated _ => "notGenerated"
  | .unmetAssurance _ => "unmetAssurance"

-- `direct` in Rust is chosen; `split` is dropped for its evidence and `direct` in WGSL as unfit.
#guard match
    Offer.selectFeasible (input [splitRust, directAt .wgsl, directAt .rust] directClaims) with
  | .ok s => s.chosen.offer.candidateId == (directAt .rust).candidateId &&
      s.dropped.map (reasonName ·.2) == ["unmetAssurance", "unfit"]
  | .error _ => false

-- The chosen plan passes `Plan.check` with the code.
#guard match Offer.selectFeasible (input [splitRust, directAt .rust] directClaims) with
  | .ok s => match Plan.check askProven directClaims [.rust, .wgsl] s.chosen.plan
      s.chosen.offer.lowering smallRange.bounds "scale" with
    | .ok _ => true
    | .error _ => false
  | .error _ => false

-- Without the code link nothing is feasible, and nothing is chosen.
#guard match
    Offer.selectFeasible (input [directAt .rust] [provenAbout "direct" .rust directRust 0 65535])
    with
  | .ok _ => false
  | .error r => r.dropped.map (reasonName ·.2) == ["unmetAssurance"]

-- An unknown fit is its own reason.
#guard match Offer.selectFeasible (input [directWith .exact "unknown"] directClaims) with
  | .ok _ => false
  | .error r => r.dropped.map (reasonName ·.2) == ["fitUnknown"]

end Evidentc.Realization.FeasibleExamples
