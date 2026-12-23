import Evidentc.Realization.Offer
import Evidentc.Realization.RangeExamples

/-!
# Examples of offers

On the fixtures of `Evidentc.Realization.Examples` and `RangeExamples`:

* `direct` is offered in Rust and in WGSL with one proof. In Rust its entry fits `needSmall`
  and has a plan (`directRust_plan`); in WGSL, a site that `needSmall` does not admit, the entry
  is `unfit .site` and has no plan (`directWgsl_no_plan`). The two offers have different keys
  and one implementation (`direct_keys`);
* an entry with no proof, tested evidence only, has no plan (`tested_no_plan`), and, since it
  fits, it has values (`tested_values`);
* every ask asks the code link, also for a tested ask (`tested_asks_link`);
* two exact offers in Rust tie on the error bound, and under the rule `leastName` the selection
  keyed by `CandidateId.order` chooses by structure: the labels are not read (the `#guard`s).
-/

namespace Evidentc.Realization.OfferExamples

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization.Examples
  Evidentc.Realization.RangeExamples

/-- The contract of `direct`, with its fit at `s` and its proof. -/
def directEntry (s : Site) : Entry scale needSmall direct.impl s where
  contract := direct.contract
  fit := decideFit (coverCheck smallRange directDomain) s
  proof := some ⟨direct.realizes⟩
  claim := "direct"

/-- `direct`, offered at `s`. -/
def directAt (s : Site) : Offer scale needSmall wordConvention where
  impl := direct.impl
  lowering := directLowering
  site := s
  entries := [directEntry s]
  label := "direct"

/-- The entry of `direct` at `s`, as an entry of its offer. -/
def directMember (s : Site) : Internal.Offer.Member (directAt s) :=
  ⟨directEntry s, List.mem_singleton_self _⟩

/-- In Rust, the entry of `direct` fits. -/
theorem directRust_fits : ∃ h, (directEntry .rust).fit = .fits h :=
  decideFit_fits_iff.2
    ⟨coverCheck_covered (f := smallRange) (d := directDomain) (by decide), rfl, rfl⟩

/-- In Rust, the entry of `direct` has a plan. -/
theorem directRust_plan :
    ∃ p, Internal.Offer.plan? (directAt .rust) (directMember .rust) = some p :=
  Offer.plan?_some_iff.2 ⟨directRust_fits, rfl⟩

/-- In WGSL, which `needSmall` does not admit, the entry is `unfit .site` and has no plan. -/
theorem directWgsl_no_plan :
    (∃ h, (directEntry .wgsl).fit = .unfit .site h) ∧
      Internal.Offer.plan? (directAt .wgsl) (directMember .wgsl) = none :=
  ⟨⟨fun f => absurd f.site (by decide), rfl⟩, rfl⟩

/-- The two offers of `direct` have one implementation and different keys. -/
theorem direct_keys : (directAt .rust).implId = (directAt .wgsl).implId ∧
    (directAt .rust).candidateId ≠ (directAt .wgsl).candidateId :=
  ⟨rfl, by decide⟩

/-- The contract of `direct` without a proof: tested evidence only. -/
def directTested : Entry scale needSmall direct.impl .rust :=
  { directEntry .rust with proof := none }

/-- `direct` in Rust with tested evidence only. -/
def directTestedAt : Offer scale needSmall wordConvention :=
  { directAt .rust with entries := [directTested] }

/-- The tested entry, as an entry of its offer. -/
def testedMember : Internal.Offer.Member directTestedAt :=
  ⟨directTested, List.mem_singleton_self _⟩

/-- An entry without a proof has no plan. -/
theorem tested_no_plan : Internal.Offer.plan? directTestedAt testedMember = none :=
  Internal.Offer.plan?_none_of_proof rfl

/-- A tested ask also asks the code link, at the level `tested`. -/
theorem tested_asks_link (b : Bounds needSmall wordConvention) (code : Code) :
    ∃ r ∈ Internal.Offer.asks directTestedAt testedMember { evidence := .tested, further := [] } b
        code,
      r.claim = codeLinkClaim ∧ r.required = .tested :=
  ⟨_, (directTestedAt.asks_link _ _ _ _).1, rfl, rfl⟩

/-- The tested entry fits, so it has values for a selection, without a plan. -/
theorem tested_values :
    Internal.Offer.values directTestedAt
        ⟨directTested, List.mem_singleton_self _, directRust_fits⟩ =
      [(errorMetric, 0)] :=
  rfl

/-- The domain of `split` as an interval: every word. -/
def splitDomain : DomainForm wordConvention split.contract where
  intervals := [⟨0, 4294967295⟩]
  sound := fun x _ => x.isLt

/-- The contract of `split` in Rust, with its fit and its proof. -/
def splitEntry : Entry scale needSmall split.impl .rust where
  contract := split.contract
  fit := decideFit (coverCheck smallRange splitDomain) .rust
  proof := some ⟨split.realizes⟩
  claim := "split"

/-- `split`, offered in Rust, with a label that comes after `direct` in the order of strings. -/
def splitRust : Offer scale needSmall wordConvention where
  impl := split.impl
  lowering := splitLowering
  site := .rust
  entries := [splitEntry]
  label := "zzz"

/-- A candidate of the selection from a fitting entry, keyed by the offer's `CandidateId`. -/
def candidate (o : Offer scale needSmall wordConvention) (e : o.Fitting) (subject : String) :
    Selection.Candidate CandidateId :=
  { key := o.candidateId, subject, values := Internal.Offer.values o e, claims := [] }

theorem splitRust_fits : ∃ h, splitEntry.fit = .fits h :=
  decideFit_fits_iff.2
    ⟨coverCheck_covered (f := smallRange) (d := splitDomain) (by decide), rfl, rfl⟩

def tied : List (Selection.Candidate CandidateId) :=
  [candidate (directAt .rust) ⟨directEntry .rust, List.mem_singleton_self _, directRust_fits⟩
      "direct",
    candidate splitRust ⟨splitEntry, List.mem_singleton_self _, splitRust_fits⟩ "split"]

def leastFirst : Quality.Requirement :=
  { hard := [], objectives := [errorMetric], tie := .leastName }

-- Both are exact: a tie on the error bound, broken by the order of the keys. `split` is
-- chosen, whose label comes after that of `direct`: the labels are not read.
#guard match (selectWith CandidateId.order [] leastFirst tied).decision with
  | .tieBroken k ks => k == splitRust.candidateId && ks.length == 2
  | _ => false

-- In either order of the candidates.
#guard match (selectWith CandidateId.order [] leastFirst tied.reverse).decision with
  | .tieBroken k _ => k == splitRust.candidateId
  | _ => false

end Evidentc.Realization.OfferExamples
