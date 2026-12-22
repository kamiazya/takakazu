import Evidentc.Realization.Generate
import Evidentc.Realization.FeasibleExamples

/-!
# Examples of the generation from offers

The offers of `Evidentc.Realization.FeasibleExamples` (`direct` and `split` in Rust, exact;
`fixed` in WGSL, within `2`), for inputs below `65536`, given to `Offer.generate` with one list
of claims. One call gives the code and its record, or a refusal; no plan is checked by the
caller. Each case is evaluated (`#guard`, compiled code, not kernel-checked facts); the theorems
that hold for every input are those of `Evidentc.Realization.Generate`.

| control | result |
|---|---|
| exact (`maxError ≤ 0`) | `direct`, Rust text of `direct`, supported by the claim of `direct`; `fixed` excluded by the bound (`violates`, `2`) |
| cheaper within the tolerance `2` | `fixed`, WGSL text of `fixed`, supported by the claim of `fixed` |
| the cheapest at a site that is not available | `direct`; `fixed` in the record's dropped offers, with `siteUnavailable .wgsl` |
| no claim for `direct` | `split`; `direct` excluded on its own requirement |
| another realization's evidence (the impostor) | beside `split`: `split`, the impostor excluded; alone: refused |
| a further requirement that no claim meets | refused, every candidate excluded, no code |
| a tie, default rule | refused with `tie ["direct", "split"]` |

No new data: the offers, the claims and the requirements are those of `OfferExamples` and
`FeasibleExamples`.
-/

namespace Evidentc.Realization.GenerateExamples

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization.Examples
open Evidentc.Realization.OfferExamples Evidentc.Realization.FeasibleExamples
open Selection (Decision)

/-- The generation from `os` for functions named `scale`, under the profile `further` of
`OfferExamples` (empty: only each candidate's own requirements are asked). -/
def gen (req : Request) (cs : List Assurance.Claim) (available : List Site)
    (q : Quality.Requirement) (os : List (Offer scale needBoth wordConvention)) :
    Except Offer.GenerationRefusal (Offer.Generated scale needBoth wordConvention) :=
  Offer.generate req boundsBoth cs available "scale" further q os

/-- The printed text of the code, with its site. -/
def text : Code → Site × String
  | .rust f => (.rust, f.print)
  | .wgsl f => (.wgsl, f.print)

/-- The name of the offer, the site and text of the code, the claim ids that support each
requirement checked, and whether the record's result of the check is the code. -/
def summary (g : Offer.Generated scale needBoth wordConvention) :
    String × (Site × String) × List (List String) × Bool :=
  (g.offer.chosen.name, text g.code, g.record.support.map (·.2.map (·.id)),
    match g.record.check with
    | .ok c => text c == text g.code
    | .error _ => false)

/-! ## Exact, and cheaper within the tolerance -/

-- Exact: `fixed` is outside the bound, and `direct` has fewer divisions than `split`.
#guard match gen askProven claims [.rust, .wgsl] (cheapestWithin 0) offers with
  | .ok g => summary g == ("direct", (.rust, directRust), [["scale.direct.realizes"]], true) &&
      g.record.dropped.isEmpty && g.record.tieRule.isNone &&
      g.record.selection.excluded ==
        [("fixed", [.violates { metric := Metrics.maxError, limit := 0 } 2])]
  | .error _ => false

-- Within the tolerance `2`: `fixed`, with no division.
#guard match gen askProven claims [.rust, .wgsl] (cheapestWithin 2) offers with
  | .ok g => summary g == ("fixed", (.wgsl, fixedWgsl), [["scale.fixed.realizes"]], true) &&
      g.record.dropped.isEmpty
  | .error _ => false

/-! ## A site that is not available -/

-- Only Rust: the cheapest, `fixed`, is left out before the selection, and the record says why.
#guard match gen askProven claims [.rust] (cheapestWithin 2) offers with
  | .ok g => summary g == ("direct", (.rust, directRust), [["scale.direct.realizes"]], true) &&
      g.record.dropped == [("fixed", .refused (.siteUnavailable .wgsl))] &&
      g.record.selection.considered == ["direct", "split"]
  | .error _ => false

/-! ## Assurance -/

-- No claim for `direct`: it is excluded on its own requirement, and `split` is returned.
#guard match gen askProven withoutDirect [.rust, .wgsl] accuracyFirst offers with
  | .ok g => summary g == ("split", (.rust, splitRust), [["scale.split.realizes"]], true) &&
      g.record.selection.excluded.map (·.1) == ["direct"]
  | .error _ => false

-- Another realization's evidence: the impostor states the claim id of `split`, and the only
-- claim at hand with that id is about the text of `split`. Beside `split`, the impostor is
-- excluded and `split` is returned, supported by that claim.
#guard match gen askProven [splitClaim] [.rust] accuracyFirst [impostorOffer, splitOffer] with
  | .ok g => summary g == ("split", (.rust, splitRust), [["scale.split.realizes"]], true) &&
      g.record.selection.excluded.map (·.1) == ["impostor"]
  | .error _ => false

-- Alone, the impostor is refused, and the refusal records why.
#guard match gen askProven [splitClaim] [.rust] accuracyFirst [impostorOffer] with
  | .error e => e.selection.decision == .refused &&
      e.selection.excluded.map (·.1) == ["impostor"] && e.dropped.isEmpty
  | .ok _ => false

/-! ## Refusals -/

-- A further requirement that no claim meets: every candidate is excluded on it, and nothing is
-- generated.
#guard match gen askReviewed claims [.rust, .wgsl] accuracyFirst offers with
  | .error e => e.selection.decision == .refused &&
      e.selection.excluded.map (·.1) == ["direct", "fixed", "split"]
  | .ok _ => false

-- With the claim that meets it, `direct` is returned, and the support lists that claim for the
-- further requirement.
#guard match gen askReviewed (reviewedClaim :: claims) [.rust, .wgsl] accuracyFirst offers with
  | .ok g => summary g ==
      ("direct", (.rust, directRust), [["scale.direct.realizes"], ["scale.reviewed"]], true)
  | .error _ => false

-- No site available: every offer is left out, each with its site.
#guard match gen askProven claims [] accuracyFirst offers with
  | .error e => e.selection.decision == .refused && e.selection.considered.isEmpty &&
      e.dropped == [("split", .refused (.siteUnavailable .rust)),
        ("fixed", .refused (.siteUnavailable .wgsl)), ("direct", .refused (.siteUnavailable .rust))]
  | .ok _ => false

/-! ## Ties -/

-- `direct` and `split` are both exact. By default the tie is refused, in either order.
#guard match gen askProven claims [.rust, .wgsl] (errorOnly .refuse) offers with
  | .error e => e.selection.decision == .tie ["direct", "split"]
  | .ok _ => false

#guard match gen askProven claims [.rust, .wgsl] (errorOnly .refuse) offers.reverse with
  | .error e => e.selection.decision == .tie ["direct", "split"]
  | .ok _ => false

-- Under the rule `leastName`, which the requirement states: `direct`, with the rule recorded.
#guard match gen askProven claims [.rust, .wgsl] (errorOnly .leastName) offers with
  | .ok g => g.offer.chosen.name == "direct" && g.record.tieRule == some .leastName
  | .error _ => false

end Evidentc.Realization.GenerateExamples
