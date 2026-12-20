import OfferTrial.Fixture
import OfferTrial.Harness
import OfferTrial.Path
import Evidentc.Realization.Feasible

/-!
# F: the feasible path (P20(a), P22), at C6a

Builds where `Evidentc.Realization.Feasible` exists. Guards and twins as in `OfferTrial.S`.
-/

namespace OfferTrial

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evident.Computation.Quality (Metric TieRule)
open Evidentc.Realization.Selection (Candidate Record Decision)

/-! ## P20(a): the library's theorems, instantiated for `L1` -/

theorem P20a_ok {req : Request} {cs : List Assurance.Claim} {av : List Site}
    {p : Assurance.Profile} {q : Quality.Requirement}
    {s : Offer.Selected Examples.scale needTrial wordConvention}
    (h : Offer.selectFeasible req bT cs av "scale" p q L1 = .ok s) :
    s.offer ∈ L1 ∧
      s.record = selectWith p q (Offer.feasibleCandidates req bT cs av "scale" L1) ∧
      ∃ c, s.offer.feasibleCandidate req bT cs av "scale" = some c ∧
        c.name = s.offer.chosen.name ∧ c.claims = cs ∧ exclusions q (c.facts p) = [] ∧
        ((∃ d, s.record.decision = .chosen c.name d ∧ s.tieRule = none) ∨
          (∃ names, s.record.decision = .tieBroken c.name names ∧ q.tie = .leastName ∧
            s.tieRule = some .leastName)) ∧
        ∃ (hf : Fit needTrial s.offer.chosen) (code : Code),
          s.offer.fit = .fits hf ∧
          Plan.code? ⟨s.offer.chosen, hf⟩ s.offer.lowering "scale" = .ok code ∧
          s.offer.chosen.site ∈ av ∧
          (Plan.claimRequirement req ⟨s.offer.chosen, hf⟩ s.offer.lowering bT code).Satisfied cs ∧
          (∀ f ∈ req.further, f.requirement.Satisfied cs) ∧
          Plan.check req cs av ⟨s.offer.chosen, hf⟩ s.offer.lowering bT "scale" = .ok code ∧
          s.offer.check req cs av bT "scale" = some (.ok code) :=
  Offer.selectFeasible_ok h

theorem P20a_code {req : Request} {cs : List Assurance.Claim} {av : List Site}
    {p : Assurance.Profile} {q : Quality.Requirement}
    {s : Offer.Selected Examples.scale needTrial wordConvention}
    (h : Offer.selectFeasible req bT cs av "scale" p q L1 = .ok s) :
    ∃ (hf : Fit needTrial s.offer.chosen) (code : Code),
      s.offer.code? "scale" = some (.ok code) ∧
      s.offer.check req cs av bT "scale" = some (.ok code) ∧
      match code with
      | .rust f => Plan.toRust? req cs av ⟨s.offer.chosen, hf⟩ s.offer.lowering bT "scale" = .ok f
      | .wgsl f => Plan.toWgsl? req cs av ⟨s.offer.chosen, hf⟩ s.offer.lowering bT "scale" = .ok f :=
  Offer.selectFeasible_code h

theorem P20a_further {req : Request} {cs : List Assurance.Claim} {av : List Site}
    {p : Assurance.Profile} {q : Quality.Requirement} {f : Further}
    (hf : f ∈ req.further) (hn : ¬ f.requirement.Satisfied cs)
    (s : Offer.Selected Examples.scale needTrial wordConvention) :
    Offer.selectFeasible req bT cs av "scale" p q L1 ≠ .ok s :=
  Offer.selectFeasible_further hf hn s

theorem P20a_of_chosen {req : Request} {cs : List Assurance.Claim} {av : List Site}
    {p : Assurance.Profile} {q : Quality.Requirement} {n : String} {d : Option Metric}
    (hd : (selectWith p q (Offer.feasibleCandidates req bT cs av "scale" L1)).decision =
      .chosen n d) :
    ∃ s, Offer.selectFeasible req bT cs av "scale" p q L1 = .ok s ∧
      s.offer.chosen.name = n ∧ s.tieRule = none :=
  Offer.selectFeasible_of_chosen hd

theorem P20a_of_tieBroken {req : Request} {cs : List Assurance.Claim} {av : List Site}
    {p : Assurance.Profile} {q : Quality.Requirement} {n : String} {names : List String}
    (hd : (selectWith p q (Offer.feasibleCandidates req bT cs av "scale" L1)).decision =
      .tieBroken n names) :
    ∃ s, Offer.selectFeasible req bT cs av "scale" p q L1 = .ok s ∧
      s.offer.chosen.name = n ∧ s.tieRule = some .leastName :=
  Offer.selectFeasible_of_tieBroken hd

/-! ## P22: named cases, with full expected values -/

def tieStr : Option TieRule → String
  | some .leastName => "leastName"
  | some .refuse => "refuse"
  | none => "none"

/-- The feasible use, written as oracle A's decision and names (and subjects), the offer
returned, the result of its check, and the tie rule. -/
def feasibleSummary {α : Type} {m : α → Nat} {need : Need Site α}
    {conv : Convention need.interface}
    (r : Except Decision (Offer.Selected m need conv × Option (Except (List Refusal) Code))) :
    String × List String × String × List String × String :=
  match r with
  | .ok (s, res) =>
    (decisionName s.record.decision, decisionNames s.record.decision, s.offer.chosen.name,
      (res.map checkStrs).getD ["no plan"], tieStr s.tieRule)
  | .error d => (decisionName d, decisionNames d ++ decisionSubjects d, "", [], "")

def both : List Site := [.rust, .wgsl]

/-- The feasible use on `needTrial` under `p0`. -/
def fu (req : Request) (cs : List Assurance.Claim) (av : List Site) (q : Quality.Requirement)
    (offers : List TrialOffer) :=
  feasibleSummary (feasibleUse req bT cs av q offers)

/-- The record of `selectWith` on the feasible candidates, under `p0`. -/
def feasibleRecord (req : Request) (cs : List Assurance.Claim) (av : List Site)
    (q : Quality.Requirement) (offers : List TrialOffer) : Record :=
  selectWith p0 q (Offer.feasibleCandidates req bT cs av "scale" offers)

-- guard P22.normal.QA
#guard fu R0 K123 both QA L1 == ("chosen", ["direct"], "direct", ["passes:TD"], "none")
-- twin: "direct", ["passes:TD"] ==> "split", ["passes:TS"]
-- guard P22.normal.QC2
#guard fu R0 K123 both QC2 L1 == ("chosen", ["fixed"], "fixed", ["passes:TF"], "none")
-- twin: ["passes:TF"] ==> ["passes:TD"]
-- guard P22.normal.QC0
#guard fu R0 K123 both QC0 L1 == ("chosen", ["direct"], "direct", ["passes:TD"], "none")
-- twin: "direct", ["passes:TD"] ==> "fixed", ["passes:TF"]
-- guard P22.gpu
#guard fu R0 K123 [.wgsl] QA L1 == ("chosen", ["fixed"], "fixed", ["passes:TF"], "none")
-- twin: "fixed", ["passes:TF"] ==> "direct", ["passes:TD"]
-- guard P22.tie.L1
#guard fu R0 K123 both QT L1 == ("tie", ["direct", "split"], "", [], "")
-- twin: ("tie", ==> ("tieBroken",
-- guard P22.tie.L2
#guard fu R0 K123 both QT L2 == ("tie", ["direct", "split"], "", [], "")
-- twin: ("tie", ==> ("tieBroken",
-- guard P22.least.L1
#guard fu R0 K123 both QL L1 == ("tieBroken", ["direct", "split"], "direct", ["passes:TD"], "leastName")
-- twin: "leastName") ==> "none")
-- guard P22.least.L2
#guard fu R0 K123 both QL L2 == ("tieBroken", ["direct", "split"], "direct", ["passes:TD"], "leastName")
-- twin: "direct", ["passes:TD"] ==> "split", ["passes:TS"]
-- guard P22.least.noK1
#guard fu R0 [K2, K3] both QL L1 == ("chosen", ["split"], "split", ["passes:TS"], "none")
-- twin: "none") ==> "leastName")
-- guard P22.least.L3
#guard fu R0 [K2, K5] both QL L3 == ("tieBroken", ["impostor", "split"], "impostor", ["passes:TD"], "leastName")
-- twin: "impostor", ["passes:TD"] ==> "split", ["passes:TS"]
-- guard P22.site.rust
#guard fu R0 K123 [.rust] QC2 L1 == ("chosen", ["direct"], "direct", ["passes:TD"], "none")
-- twin: "direct", ["passes:TD"] ==> "fixed", ["passes:TF"]
-- guard P22.site.none
#guard fu R0 K123 [] QC2 L1 == ("refused", [], "", [], "")
-- twin: ("refused", ==> ("tie",
-- guard P22.further.decision
#guard fu R1 K123 both QA L1 == ("refused", [], "", [], "")
-- twin: ("refused", [], "", [], "") ==> ("chosen", ["direct"], "direct", ["passes:TD"], "none")
-- guard P22.further.excluded
#guard (feasibleRecord R1 K123 both QA L1).excluded ==
  [("direct", [.unmetAssurance [reviewedF.requirement]]),
   ("fixed", [.unmetAssurance [reviewedF.requirement]]),
   ("split", [.unmetAssurance [reviewedF.requirement]])]
-- twin: ("fixed", [.unmetAssurance [reviewedF.requirement]]), ==>
-- guard P22.further.K7
#guard fu R1 (K123 ++ [K7]) both QA L1 == ("chosen", ["direct"], "direct", ["passes:TD"], "none")
-- twin: "direct", ["passes:TD"] ==> "split", ["passes:TS"]
-- guard P22.own.decision
#guard fu R0 [K2, K3] both QA L1 == ("chosen", ["split"], "split", ["passes:TS"], "none")
-- twin: "split", ["passes:TS"] ==> "direct", ["passes:TD"]
-- guard P22.own.excluded
#guard (feasibleRecord R0 [K2, K3] both QA L1).excluded ==
  [("direct", [.unmetAssurance [ownReq "scale.direct.realizes" (about "rust" L_direct)]])]
-- twin: L_direct)]])] ==> L_split)]])]
-- guard P22.mixed.decision
#guard fu R0 [K1, K4, K2, K3] both QA L1 == ("chosen", ["split"], "split", ["passes:TS"], "none")
-- twin: "split", ["passes:TS"] ==> "direct", ["passes:TD"]
-- guard P22.mixed.excluded
#guard ((feasibleRecord R0 [K1, K4, K2, K3] both QA L1).excluded.map (·.1)) == ["direct"]
-- twin: ["direct"] ==> []
-- guard P22.mixup.all
#guard (List.range 256).all fun m =>
  fu R0 ((subset m).map (·.2)) both QA L4 == ("duplicateSubjects", ["rust:TD"], "", [], "")
-- twin: ["rust:TD"] ==> ["rust:TS"]
-- guard P22.mixup.raw
#guard (feasibleRecord R0 K123 both QA L4).decision == .duplicateSubjects [about "rust" L_direct]
-- twin: L_direct] ==> L_split]
-- guard P22.repeated
#guard fu R0 K123 [.rust] QA L5 == ("duplicateNames", ["direct"], "", [], "")
-- twin: ["direct"] ==> ["split"]
-- guard P22.unfit.decision
#guard feasibleSummary (feasibleUse R0 bW K123 both QA unfitW) == ("refused", [], "", [], "")
-- twin: ("refused", ==> ("tie",
-- guard P22.unfit.considered
#guard (selectWith p0 QA (Offer.feasibleCandidates R0 bW K123 both "scale" unfitW)).considered == []
-- twin: [] ==> ["direct"]
-- guard P22.empty.decision
#guard fu R0 K123 both QA [] == ("refused", [], "", [], "")
-- twin: ("refused", ==> ("tie",
-- guard P22.empty.considered
#guard (feasibleRecord R0 K123 both QA []).considered == []
-- twin: [] ==> ["direct"]

end OfferTrial
