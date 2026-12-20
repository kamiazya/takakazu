import OfferTrial.Fixture
import OfferTrial.Harness
import OfferTrial.Path

/-!
# O: `Offer.select`, then `Offer.check` (P12 for the check, P16 named cases, P17), at C2 and C6a

Builds where `Offer.select` and `Offer.check` exist (C2 and later). Guards and twins as in
`OfferTrial.S`.
-/

namespace OfferTrial

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evident.Computation.Quality (Metric)
open Evidentc.Realization.Selection (Candidate Record Decision)

/-! ## P12: no check for an unfit offer -/

theorem P12_check_oDfull (cs : List Assurance.Claim) (av : List Site) :
    oDfull.check R0 cs av boundsFull "scale" = none := rfl
theorem P12_check_oFexact (cs : List Assurance.Claim) (av : List Site) :
    oFexact.check R0 cs av bExact "scale" = none := rfl
theorem P12_check_oFrust (cs : List Assurance.Claim) (av : List Site) :
    oFrust.check R0 cs av bRust "scale" = none := rfl

/-! ## P16: named cases (each with `p0`) -/

/-- The plain use, written as oracle A's decision, the chosen name, and the result of the
check (`passes:<label>` or the reasons). -/
def plainSummary {α : Type} {m : α → Nat} {need : Need Site α}
    {conv : Convention need.interface}
    (r : Except Decision (Offer m need conv × Option (Except (List Refusal) Code))) :
    String × List String :=
  match r with
  | .ok (o, some res) => ("chosen:" ++ o.chosen.name, checkStrs res)
  | .ok (o, none) => ("chosen:" ++ o.chosen.name, ["no plan"])
  | .error d => (decisionName d, [])

-- guard P16.gpu
#guard plainSummary (plainUse R0 bT K123 [.wgsl] QA L1) == ("chosen:direct", ["siteUnavailable:rust"])
-- twin: ["siteUnavailable:rust"] ==> ["passes:TD"]

-- guard P16.site
#guard plainSummary (plainUse R0 bT K123 [.rust] QC2 L1) == ("chosen:fixed", ["siteUnavailable:wgsl"])
-- twin: "chosen:fixed" ==> "chosen:direct"

-- guard P16.further
#guard plainSummary (plainUse R1 bT K123 [.rust, .wgsl] QA L1) == ("chosen:direct", ["unmet:scale.reviewed"])
-- twin: ["unmet:scale.reviewed"] ==> ["passes:TD"]

-- guard P16.normal
#guard plainSummary (plainUse R0 bT K123 [.rust, .wgsl] QA L1) == ("chosen:direct", ["passes:TD"])
-- twin: ["passes:TD"] ==> ["passes:TS"]

-- guard P16.unfit.decision
#guard plainSummary (plainUse R0 bW K123 [.rust, .wgsl] QA unfitW) == ("refused", [])
-- twin: ("refused", []) ==> ("chosen:direct", [])
-- guard P16.unfit.considered
#guard (selectWith p0 QA (unfitW.filterMap (Offer.toCandidate R0 bW K123 "scale"))).considered == []
-- twin: [] ==> ["direct"]

-- guard P16.empty.decision
#guard plainSummary (plainUse R0 bT K123 [.rust, .wgsl] QA ([] : List TrialOffer)) == ("refused", [])
-- twin: ("refused", []) ==> ("tie", [])
-- guard P16.empty.considered
#guard (selectWith p0 QA (([] : List TrialOffer).filterMap (Offer.toCandidate R0 bT K123 "scale"))).considered == []
-- twin: [] ==> ["direct"]

/-! ## P17: decisions other than `chosen` (proofs) -/

theorem P17_of_chosen {cs : List Assurance.Claim} {p : Assurance.Profile}
    {q : Quality.Requirement} {n : String} {d : Option Metric}
    (hd : (selectWith p q ([oS, oF, oD].filterMap (Offer.toCandidate R0 bT cs "scale"))).decision =
      .chosen n d) :
    ∃ o, Offer.select R0 bT cs "scale" p q [oS, oF, oD] = .ok o ∧ o.chosen.name = n :=
  Offer.select_of_chosen hd

theorem P17_error {cs : List Assurance.Claim} {p : Assurance.Profile}
    {q : Quality.Requirement} {e : Decision}
    (h : Offer.select R0 bT cs "scale" p q [oS, oF, oD] = .error e) :
    (selectWith p q ([oS, oF, oD].filterMap (Offer.toCandidate R0 bT cs "scale"))).decision = e ∧
      ∀ n d, e ≠ .chosen n d :=
  Offer.select_error h

end OfferTrial
