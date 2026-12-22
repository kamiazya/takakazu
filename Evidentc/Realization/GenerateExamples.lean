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
| the record by reference | the impostor's own requirement, and a repeated subject, given by `Offer.subjectRef` of the text; the record of `selectWith` states the text |
| the support against `ServesSpec` | the claim of `direct` meets it; a claim about another text, the claim of `split` for the impostor's requirement `impostorAsked`, a weaker one, one over a narrower range, and the claim of `direct` beside a weaker record over its range do not, and `supportingClaims` lists none of them |

The offers, the claims and the requirements are those of `OfferExamples` and
`FeasibleExamples`; the section on `ServesSpec` adds the requirement `directAsked` and claims
one field away from the claim of `direct`. Its statements on `ServesSpec` are `example`s
checked by the kernel, and `servesSpec_illFormed` is a theorem: on a range that is not
well-formed, `ServesSpec` and `supportingClaims` differ. Those on `supportingClaims` are
`#guard`s.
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
requirement checked, and whether the first requirement of the support is about the text of
the code returned. -/
def summary (g : Offer.Generated scale needBoth wordConvention) :
    String × (Site × String) × List (List String) × Bool :=
  (g.offer.chosen.name, text g.code, g.record.support.map (·.2.map (·.id)),
    g.record.support.head?.map (·.1.subject) ==
      some (some (subject (text g.code).1 (text g.code).2)))

/-- The subjects of the failing requirements of the excluded candidates of a record. -/
def failingSubjects (r : Selection.Record) : List (Option String) :=
  r.excluded.flatMap fun e => e.2.flatMap fun
    | .unmetAssurance failing => failing.map (·.subject)
    | _ => []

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
      g.record.dropped == [("fixed", (.siteUnavailable .wgsl))] &&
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

-- Alone, the impostor is refused, and the refusal records why: its own requirement, with the
-- text generated for it given by reference only.
#guard match gen askProven [splitClaim] [.rust] accuracyFirst [impostorOffer] with
  | .error e => e.selection.decision == .refused &&
      e.selection.excluded ==
        [("impostor", [.unmetAssurance
          [{ impostorAsked with subject := some (Offer.subjectRef (subject .rust directRust)) }]])] &&
      e.dropped.isEmpty
  | .ok _ => false

-- The record of `selectWith` itself states that text; the refusal does not.
#guard failingSubjects (selectWith further accuracyFirst (Offer.feasibleCandidates askProven
    boundsBoth [splitClaim] [.rust] "scale" [impostorOffer])) == [some (subject .rust directRust)]

-- A successful record gives the excluded candidates' texts by reference as well.
#guard match gen askProven withoutDirect [.rust, .wgsl] accuracyFirst offers with
  | .ok g => failingSubjects g.record.selection ==
      [some (Offer.subjectRef (subject .rust directRust))]
  | .error _ => false

-- Two offers that print one text: the selection refuses on the repeated subject, which the
-- refusal gives by reference.
#guard match gen askProven claims [.rust] accuracyFirst [impostorOffer, directOffer] with
  | .error e => e.selection.decision ==
      .duplicateSubjects [Offer.subjectRef (subject .rust directRust)]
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
      e.dropped == [("split", (.siteUnavailable .rust)),
        ("fixed", (.siteUnavailable .wgsl)), ("direct", (.siteUnavailable .rust))]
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

/-! ## The support against its specification -/

/-- The requirement on the claim of `direct` about its Rust text, over the bounds: the first entry
of the support when `direct` is returned. -/
def directAsked : Assurance.Requirement :=
  { claim := "scale.direct.realizes", required := .proven,
    subject := some (subject .rust directRust), domain := some (inputs 0 65535) }

/-- The claim of `direct` in `claims`. -/
def directClaim : Assurance.Claim :=
  provenAbout "scale.direct.realizes" .rust directRust 0 613566756

/-- The claim of `direct`, about the text of `split`. -/
def otherTextClaim : Assurance.Claim :=
  { directClaim with subject := some (subject .rust splitRust) }

/-- The claim of `direct`, tested only. -/
def weakerClaim : Assurance.Claim := { directClaim with status := .tested }

/-- The claim of `direct`, over the inputs below `11` only. -/
def narrowerClaim : Assurance.Claim := { directClaim with domain := some (inputs 0 10) }

-- The computed support: the claim of `direct`, and none of the others.
#guard (supportingClaims claims directAsked).map (·.id) == ["scale.direct.realizes"]
#guard [otherTextClaim, weakerClaim, narrowerClaim].all fun k =>
  (supportingClaims [k] directAsked).isEmpty
#guard (supportingClaims [directClaim, weakerClaim] directAsked).isEmpty
#guard (supportingClaims [splitClaim] impostorAsked).isEmpty

-- The claim of `direct` meets the specification among `claims`.
example : ServesSpec claims directAsked directClaim := by
  refine ⟨rfl, rfl, fun x hx => ?_, ⟨rfl, by decide, rfl⟩, fun d hd hid _ _ => ?_⟩
  · intro q hq
    simp only [inputs, List.mem_singleton] at hq
    subst hq
    have := hx _ (List.mem_singleton.2 rfl)
    simp only [Assurance.Interval.Mem] at this ⊢
    omega
  · simp only [claims, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨rfl, by decide, rfl⟩
    · exact absurd hid (by decide)
    · exact absurd hid (by decide)

-- Another subject: the claim is about the text of `split`.
example : ¬ ServesSpec [otherTextClaim] directAsked otherTextClaim := fun h => by
  have h2 := h.2.1
  simp [otherTextClaim, directClaim, provenAbout, directAsked, subject, splitRust, directRust,
    siteName] at h2

-- The impostor of `OfferExamples`: the claim of `split` is about another text than the one
-- that the impostor asks for.
example : ¬ ServesSpec [splitClaim] impostorAsked splitClaim := fun h => by
  have h2 := h.2.1
  simp [splitClaim, provenAbout, impostorAsked, subject, splitRust, directRust, siteName] at h2

-- A weaker level: `tested` does not reach `proven`.
example : ¬ ServesSpec [weakerClaim] directAsked weakerClaim := fun h =>
  nomatch h.2.2.2.1.1

-- Another range: the input `11` is asked for and not claimed.
example : ¬ ServesSpec [narrowerClaim] directAsked narrowerClaim := fun h => by
  have hcov := h.2.2.1 (fun _ => 11) (fun q hq => by
    simp only [inputs, List.mem_singleton] at hq
    subst hq
    simp only [Assurance.Interval.Mem]
    omega)
  have := hcov _ (List.mem_singleton.2 rfl)
  simp only [Assurance.Interval.Mem] at this
  omega

-- A weaker record over the same range defeats the claim of `direct`.
example : ¬ ServesSpec [directClaim, weakerClaim] directAsked directClaim := fun h =>
  nomatch (h.2.2.2.2 weakerClaim (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) rfl rfl
    fun _ => Iff.rfl).1

/-! ## The specification on a range that is not well-formed -/

/-- **The two judgments differ on a range that is not well-formed.** A requirement over the
empty range `20 ≤ x ≤ 10` and a claim over `0 ≤ x ≤ 1`: by the meaning of a range the claim
covers it (an empty range is inside every range), and `ServesSpec` holds; `Domain.sub` answers
`false`, and `supportingClaims` lists nothing. The library documents this answer as the
conservative one, and refuses such a range (`Requirement.WellRanged`). -/
theorem servesSpec_illFormed :
    let r : Assurance.Requirement :=
      { claim := "c", required := .proven, domain := some ⟨[("x", ⟨20, 10⟩)]⟩ }
    let k : Assurance.Claim :=
      { id := "c", status := .proven, evidence := "", scope := "", premises := [],
        assumptions := [], domain := some ⟨[("x", ⟨0, 1⟩)]⟩ }
    ServesSpec [k] r k ∧ supportingClaims [k] r = [] := by
  refine ⟨⟨rfl, rfl, fun x hx => ?_, ⟨rfl, by decide, rfl⟩, ?_⟩, by decide⟩
  · have := hx _ (List.mem_singleton.2 rfl)
    simp only [Assurance.Interval.Mem] at this
    omega
  · intro d hd _ _ _
    rw [List.mem_singleton.1 hd]
    exact ⟨rfl, by decide, rfl⟩

end Evidentc.Realization.GenerateExamples
