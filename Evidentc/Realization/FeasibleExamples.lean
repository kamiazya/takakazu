import Evidentc.Realization.Feasible
import Evidentc.Realization.OfferExamples

/-!
# Examples of the selection among feasible offers

The offers of `Evidentc.Realization.OfferExamples` (`direct` and `split` in Rust, exact;
`fixed` in WGSL, within `2`), for inputs below `65536`, selected by `Offer.selectFeasible` and
checked by `Offer.check`, with one list of claims. Each case is evaluated (`#guard`, compiled
code, not kernel-checked facts); the theorems that hold for every input are those of
`Evidentc.Realization.Feasible`.

| case | result |
|---|---|
| accuracy first | `direct`, Rust text of `direct` |
| fewest divisions within `2` | `fixed`, WGSL text of `fixed` |
| fewest divisions, exact | `direct` (`fixed` outside the bound) |
| only Rust available | `direct` |
| only WGSL available | `fixed` |
| fewest divisions within `2`, only Rust | `direct`; `Offer.select` chooses `fixed` and `Plan.check` refuses it |
| a further requirement that no claim meets | refused, every candidate excluded; `Offer.select` chooses `direct` and `Plan.check` refuses it |
| the same requirement, with a claim that meets it | `direct` |
| no claim for `direct` | `split`; `direct` excluded on its own requirement |
| tie (`maxError` only), default rule | refused with `tie ["direct", "split"]`, in either order |
| tie, rule `leastName` | `direct`, rule recorded, in either order |
| no site available, or no claim | refused |

New data: the quality requirements below, the claim `reviewedClaim` and the request
`askReviewedMet`. The case of one offer alone failing a further requirement is not written:
the further requirements are the same for every offer (`Offer.selectFeasible_further`).
-/

namespace Evidentc.Realization.FeasibleExamples

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization.Examples
open Evidentc.Realization.OfferExamples
open Evident.Computation.Quality (Metric TieRule)
open Selection (Candidate Decision Record)

/- The profile passed to the selection below is `further` of `OfferExamples`, the further
requirements of `askProven` read as a profile. `askProven` has no further requirement, so that
profile is `[]`: the selection asks only each candidate's own requirements. -/
#guard further.isEmpty

/-- The three offers. -/
def offers : List (Offer scale needBoth wordConvention) := [splitOffer, fixedOffer, directOffer]

/-- The name of the offer selected among `os` and the tie rule applied. -/
def chosen (req : Request) (cs : List Assurance.Claim) (available : List Site)
    (q : Quality.Requirement) (os : List (Offer scale needBoth wordConvention)) :
    Except Decision (String × Option TieRule) :=
  (Offer.selectFeasible req boundsBoth cs available "scale" further q os).map
    fun s => (s.offer.chosen.name, s.tieRule)

/-- The selection among `os`, then the check of the selected offer's plan, with one list of
claims. -/
def run (req : Request) (cs : List Assurance.Claim) (available : List Site)
    (q : Quality.Requirement) (os : List (Offer scale needBoth wordConvention)) :
    Except Decision (Option (Except (List Refusal) Code)) :=
  (Offer.selectFeasible req boundsBoth cs available "scale" further q os).map
    (·.offer.check req cs available boundsBoth "scale")

/-- `Offer.select`, then the check, for the same inputs: the path that does not examine the
site and the further requirements. -/
def runOld (req : Request) (cs : List Assurance.Claim) (available : List Site)
    (q : Quality.Requirement) (os : List (Offer scale needBoth wordConvention)) :
    Except Decision (Option (Except (List Refusal) Code)) :=
  (Offer.select req boundsBoth cs "scale" further q os).map
    (·.check req cs available boundsBoth "scale")

/-- The fewest divisions, with a bound of the error at most `t`. -/
def cheapestWithin (t : Nat) : Quality.Requirement :=
  { hard := [{ metric := Metrics.maxError, limit := t }], objectives := [Metrics.divisions] }

/-- The bound of the error alone: `direct` and `split` are both exact. -/
def errorOnly (tie : TieRule) : Quality.Requirement :=
  { hard := [], objectives := [Metrics.maxError], tie }

/-! ## Accuracy, cost and sites -/

-- Accuracy first.
#guard match chosen askProven claims [.rust, .wgsl] accuracyFirst offers with
  | .ok ("direct", none) => true
  | _ => false
#guard match run askProven claims [.rust, .wgsl] accuracyFirst offers with
  | .ok (some (.ok (.rust f))) => f.print == directRust
  | _ => false

-- The fewest divisions within the tolerance `2`: `fixed`, with no division.
#guard match run askProven claims [.rust, .wgsl] (cheapestWithin 2) offers with
  | .ok (some (.ok (.wgsl f))) => f.print == fixedWgsl
  | _ => false

-- Exact: `fixed` is outside the bound, and `direct` has fewer divisions than `split`.
#guard match chosen askProven claims [.rust, .wgsl] (cheapestWithin 0) offers with
  | .ok ("direct", none) => true
  | _ => false

-- Only Rust available.
#guard match run askProven claims [.rust] accuracyFirst offers with
  | .ok (some (.ok (.rust f))) => f.print == directRust
  | _ => false

-- Only WGSL available.
#guard match run askProven claims [.wgsl] accuracyFirst offers with
  | .ok (some (.ok (.wgsl f))) => f.print == fixedWgsl
  | _ => false

-- The cheapest offer, `fixed`, is not runnable at the available site: the next one, `direct`,
-- is selected and passes the check.
#guard match run askProven claims [.rust] (cheapestWithin 2) offers with
  | .ok (some (.ok (.rust f))) => f.print == directRust
  | _ => false

-- `Offer.select` chooses `fixed` there, and the check refuses it on the site.
#guard match runOld askProven claims [.rust] (cheapestWithin 2) offers with
  | .ok (some (.error rs)) => rs == [.siteUnavailable .wgsl]
  | _ => false

/-! ## Assurance -/

-- A further requirement that no claim meets: every candidate is excluded on it, and nothing is
-- selected.
#guard (selectWith further accuracyFirst
    (Offer.feasibleCandidates askReviewed boundsBoth claims [.rust, .wgsl] "scale" offers)) ==
  { profile := some [], considered := ["direct", "fixed", "split"],
    excluded := [("direct", [.unmetAssurance [reviewed.requirement]]),
      ("fixed", [.unmetAssurance [reviewed.requirement]]),
      ("split", [.unmetAssurance [reviewed.requirement]])],
    comparison := [], decision := .refused : Record }

#guard match run askReviewed claims [.rust, .wgsl] accuracyFirst offers with
  | .error .refused => true
  | _ => false

-- `Offer.select` chooses `direct` there, and the check refuses it on the further requirement.
#guard match runOld askReviewed claims [.rust, .wgsl] accuracyFirst offers with
  | .ok (some (.error rs)) => rs == [.unmetAssurance reviewed.requirement]
  | _ => false

/-- A claim that meets `reviewed`. -/
def reviewedClaim : Assurance.Claim :=
  { id := "scale.reviewed", status := .proven, evidence := "", scope := "", premises := [],
    assumptions := [] }

-- With that claim, `direct` is selected again and passes.
#guard match run askReviewed (reviewedClaim :: claims) [.rust, .wgsl] accuracyFirst offers with
  | .ok (some (.ok (.rust f))) => f.print == directRust
  | _ => false

/-- The claims of `Examples` without that of `direct`. -/
def withoutDirect : List Assurance.Claim := claims.filter (·.id != direct.claim)

-- A candidate without its own guarantee: `direct` is excluded on its own requirement, and
-- `split` is selected.
#guard match chosen askProven withoutDirect [.rust, .wgsl] accuracyFirst offers with
  | .ok ("split", none) => true
  | _ => false

#guard ((selectWith further accuracyFirst (Offer.feasibleCandidates askProven boundsBoth
    withoutDirect [.rust, .wgsl] "scale" offers)).excluded.map (·.1)) == ["direct"]

/-! ## Ties -/

-- `direct` and `split` are both exact. By default the tie is refused.
#guard match chosen askProven claims [.rust, .wgsl] (errorOnly .refuse) offers with
  | .error (.tie ["direct", "split"]) => true
  | _ => false

#guard match chosen askProven claims [.rust, .wgsl] (errorOnly .refuse) offers.reverse with
  | .error (.tie ["direct", "split"]) => true
  | _ => false

-- Under the rule `leastName`: `direct`, the least of the tied names, with the rule recorded.
#guard match chosen askProven claims [.rust, .wgsl] (errorOnly .leastName) offers with
  | .ok ("direct", some .leastName) => true
  | _ => false

#guard match chosen askProven claims [.rust, .wgsl] (errorOnly .leastName) offers.reverse with
  | .ok ("direct", some .leastName) => true
  | _ => false

-- The rule decides only among the feasible tied candidates: without the claim of `direct`,
-- `split` is the only exact candidate left, and is chosen without a tie.
#guard match chosen askProven withoutDirect [.rust, .wgsl] (errorOnly .leastName) offers with
  | .ok ("split", none) => true
  | _ => false

/-! ## No candidate -/

#guard match chosen askProven claims [] accuracyFirst offers with
  | .error .refused => true
  | _ => false

#guard match chosen askProven [] [.rust, .wgsl] accuracyFirst offers with
  | .error .refused => true
  | _ => false

-- Without offers, nothing is considered and nothing is excluded.
#guard (selectWith further accuracyFirst
    (Offer.feasibleCandidates askProven boundsBoth claims [.rust, .wgsl] "scale"
      ([] : List (Offer scale needBoth wordConvention)))).considered.isEmpty

-- An offer whose site is not available is neither considered nor excluded: only `fixed`
-- (WGSL) is left when only WGSL is available.
#guard (selectWith further accuracyFirst
    (Offer.feasibleCandidates askProven boundsBoth claims [.wgsl] "scale" offers)).considered
    == ["fixed"]

end Evidentc.Realization.FeasibleExamples
