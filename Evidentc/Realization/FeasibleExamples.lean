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
* an offer whose one entry is unknown is dropped as `fitUnknown`, not as `unfit`;
* an offer with an entry with the claim id of the code link is dropped as `reservedClaim`, also
  at an unavailable site, and the other offers proceed;
* a refusal by a check before the selection has a record that chose nothing.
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

/-- The selection on the offers of `i`, collected; a collision refuses with nothing selected. -/
def sel (i : GenerationInput scale needSmall wordConvention) :
    Except Offer.Refused (Offer.Selected scale needSmall wordConvention) :=
  match Collected.of i.offers with
  | .ok c => Offer.selectFeasible i c
  | .error _ => .error ⟨unrunRecord [], [], .notChosen⟩

/-- The name of a drop reason, for the examples. -/
def reasonName : DropReason → String
  | .reservedClaim _ => "reservedClaim"
  | .unfit _ => "unfit"
  | .fitUnknown _ => "fitUnknown"
  | .noFit => "noFit"
  | .ambiguous _ => "ambiguous"
  | .siteUnavailable _ => "siteUnavailable"
  | .noProof => "noProof"
  | .notGenerated _ => "notGenerated"
  | .unmetAssurance _ => "unmetAssurance"
  | .profileDomain _ => "profileDomain"

-- `direct` in Rust is chosen; `split` is dropped for its evidence and `direct` in WGSL as unfit.
#guard match sel (input [splitRust, directAt .wgsl, directAt .rust] directClaims) with
  | .ok s => s.chosen.offer.candidateId == (directAt .rust).candidateId &&
      s.dropped.map (reasonName ·.2) == ["unmetAssurance", "unfit"]
  | .error _ => false

-- The chosen plan passes `Plan.check` with the code.
#guard match sel (input [splitRust, directAt .rust] directClaims) with
  | .ok s => match Plan.check askProven directClaims [.rust, .wgsl] s.chosen.plan
      s.chosen.offer.lowering smallRange.bounds "scale" with
    | .ok _ => true
    | .error _ => false
  | .error _ => false

-- Without the code link nothing is feasible, and nothing is chosen.
#guard match sel (input [directAt .rust] [provenAbout "direct" .rust directRust 0 65535]) with
  | .ok _ => false
  | .error r => r.dropped.map (reasonName ·.2) == ["unmetAssurance"]

-- An unknown fit is its own reason.
#guard match sel (input [directWith .exact "unknown"] directClaims) with
  | .ok _ => false
  | .error r => r.dropped.map (reasonName ·.2) == ["fitUnknown"]

/-- The name of a refusal reason, for the examples. -/
def refusalName : Offer.RefusalReason → String
  | .profileUnsupported => "profileUnsupported"
  | .reservedClaim _ => "reservedClaim"
  | .missingObjective _ => "missingObjective"
  | .notChosen => "notChosen"

/-- Whether the decision of a record is `refused`, for the examples. -/
def isRefused (r : Offer.Refused) : Bool :=
  match r.record.decision with
  | .refused => true
  | _ => false

/-- The claim id named by a refusal for a reserved claim id, for the examples. -/
def reservedId (r : Offer.Refused) : Option String :=
  match r.reason with
  | .reservedClaim k => some k
  | _ => none

-- A non-empty profile refuses, and no selection is run.
#guard match sel { input [directAt .rust] directClaims with
    profile := [{ claim := "direct", required := .proven }] } with
  | .ok _ => false
  | .error r => refusalName r.reason == "profileUnsupported" && r.record.considered.isEmpty

/-- A proven request with a further requirement whose claim id is that of the code link. -/
def askLinkFurther : Request where
  evidence := .proven
  further := [{ requirement := { claim := codeLinkClaim, required := .proven }, level := .proven }]

-- A further requirement with the claim id of the code link refuses.
#guard match sel { input [directAt .rust] directClaims with request := askLinkFurther } with
  | .ok _ => false
  | .error r => reservedId r == some codeLinkClaim && isRefused r

-- An objective without a value refuses, also with one feasible offer.
#guard match sel { input [directAt .rust] directClaims with
    quality := { leastFirst with objectives := [{ name := "latency", lowerIsBetter := true }] } }
    with
  | .ok _ => false
  | .error r => refusalName r.reason == "missingObjective" && isRefused r &&
      r.record.considered.isEmpty

/-- `direct` in WGSL, with the claim id of its entry that of the code link. -/
def reservedWgsl : Offer scale needSmall wordConvention :=
  { directAt .wgsl with entries := [{ directEntry .wgsl with claim := codeLinkClaim }] }

-- An entry with the claim id of the code link drops its offer, named; `direct` in Rust is chosen.
#guard match sel (input [reservedWgsl, directAt .rust] directClaims) with
  | .ok s => s.chosen.offer.candidateId == (directAt .rust).candidateId &&
      s.dropped.map (fun d => (d.1 == reservedWgsl.candidateId, reasonName d.2)) ==
        [(true, "reservedClaim")]
  | .error _ => false

-- The reserved claim id is checked before the site: at an unavailable site, the drop is the same.
#guard match sel { input [reservedWgsl, directAt .rust] directClaims with available := [.rust] }
    with
  | .ok s => s.dropped.map (reasonName ·.2) == ["reservedClaim"]
  | .error _ => false

end Evidentc.Realization.FeasibleExamples
