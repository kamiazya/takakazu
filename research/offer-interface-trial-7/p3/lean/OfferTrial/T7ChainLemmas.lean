import OfferTrial.T7ChainDefs

/-!
# Trial 7 at F (`49b2f42`): the lemmas of the copied chain

Re-proved lemmas of the copies of `T7ChainDefs.lean` (their proofs follow F's). No outcome row.
The negations `Neg/O6_SF`, `Neg/O8_SF`, `Neg/O7_GOS` and `T7ChainF` import it; `Out/` does not.

Nothing in this file had been elaborated when it was written (P3 elaborates nothing).
-/

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

namespace Evidentc.Realization.Trial7

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (TieRule)
open Evidentc.Realization.Examples Evidentc.Realization.RangeExamples
  Evidentc.Realization.OfferExamples Evidentc.Realization.GenerateExamples

section
variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-! ## Lemmas of the chain (re-proved; their proofs follow F's) -/

/-- Follows `Offer.feasible?_ok` (Feasible.lean:344-366). -/
theorem feasibleVia_ok {fp : ProfileFn m need conv} {input : GenerationInput m need conv}
    {o : Offer m need conv} {f : FeasibleOffer m need conv}
    (h : feasibleVia fp input o = .ok f) : f.offer = o ∧ ValidVia fp input f := by
  unfold feasibleVia at h
  split at h
  · cases h
  · split at h
    · next hav =>
      split at h
      · cases h
      · next e he =>
        split at h
        · cases h
        · next pf hp =>
          split at h
          · cases h
          · next code hcode =>
            split at h
            · next hmet =>
              cases h
              exact ⟨rfl, List.contains_iff_mem.1 hav, he, hp, hcode, hmet⟩
            · cases h
      · cases h
    · cases h

/-- Follows the first direction of `Offer.mem_feasibleOffers` (Feasible.lean:395-409). -/
theorem feasibleVia_of_mem {fp : ProfileFn m need conv} {input : GenerationInput m need conv}
    {f : FeasibleOffer m need conv} (h : f ∈ feasibleOffersVia fp input) :
    feasibleVia fp input f.offer = .ok f := by
  simp only [feasibleOffersVia, List.mem_filterMap] at h
  obtain ⟨o, -, hf⟩ := h
  cases hr : feasibleVia fp input o with
  | error r => rw [hr] at hf; cases hf
  | ok f' =>
    rw [hr] at hf
    cases hf
    obtain ⟨rfl, -⟩ := feasibleVia_ok hr
    exact hr

/-- Follows `Offer.findFeasible_some` (Feasible.lean:587-592). -/
theorem findFeasibleVia_some {fp : ProfileFn m need conv} {input : GenerationInput m need conv}
    {k : CandidateId} {f : FeasibleOffer m need conv} (h : findFeasibleVia fp input k = some f) :
    f ∈ feasibleOffersVia fp input := by
  unfold findFeasibleVia at h
  exact List.mem_of_find?_eq_some h

/-- The offer that `selectAmongVia` returns is feasible (the first conjunct of F's private
`selectAmong_ok`, Feasible.lean:651-690). -/
theorem selectAmongVia_mem {fp : ProfileFn m need conv} {input : GenerationInput m need conv}
    {s : Offer.Selected m need conv} (h : selectAmongVia fp input = .ok s) :
    s.chosen ∈ feasibleOffersVia fp input := by
  unfold selectAmongVia at h
  simp only at h
  split at h
  · split at h
    · next f hf => cases h; exact findFeasibleVia_some hf
    · cases h
  · split at h
    · next f hf => cases h; exact findFeasibleVia_some hf
    · cases h
  · cases h

/-- Follows F's private `selectChecked_ok` (Feasible.lean:966-973). -/
theorem selectFeasibleVia_mem {fp : ProfileFn m need conv} {input : GenerationInput m need conv}
    {c : Collected input.offers} {s : Offer.Selected m need conv}
    (h : selectFeasibleVia fp input c = .ok s) :
    s.chosen ∈ feasibleOffersVia fp (input.withOffers c.offers) := by
  unfold selectFeasibleVia selectCheckedVia at h
  cases hp : (input.withOffers c.offers).profile <;>
    cases hr : Offer.reservedClaims (input.withOffers c.offers) <;>
    cases hm : missingObjectiveVia fp (input.withOffers c.offers) <;> simp only [hp, hr, hm] at h <;>
    first | cases h | exact selectAmongVia_mem h

/-- One offer, feasible: the feasible offers are it alone. -/
theorem feasibleOffersVia_single {fp : ProfileFn m need conv}
    {input : GenerationInput m need conv} {o : Offer m need conv} {f : FeasibleOffer m need conv}
    (ho : input.offers = [o]) (hf : feasibleVia fp input o = .ok f) :
    feasibleOffersVia fp input = [f] := by
  unfold feasibleOffersVia
  rw [ho]
  simp [hf, Except.toOption]

/-- **One feasible offer is selected**, by `selectWith_chosen_of_only` (no evaluation of the
sorting of the keys). Follows F's private `selectChecked_eq` and `selectAmong_of_chosen`
(Feasible.lean:899-911, 975-978). -/
theorem selectFeasibleVia_single {fp : ProfileFn m need conv}
    {input : GenerationInput m need conv} (c : Collected input.offers)
    {f : FeasibleOffer m need conv} (hp : input.profile = [])
    (hr : Offer.reservedClaims input = [])
    (hfo : feasibleOffersVia fp (input.withOffers c.offers) = [f])
    (hm : missingObjectiveVia fp (input.withOffers c.offers) = none)
    (he : exclusions input.quality ((f.candidate input.claims).facts []) = []) :
    selectFeasibleVia fp input c = .ok ⟨f, feasibleRecordVia fp (input.withOffers c.offers),
      droppedVia fp (input.withOffers c.offers), none⟩ := by
  have hrec : feasibleRecordVia fp (input.withOffers c.offers) =
      selectWith CandidateId.order [] input.quality [f.candidate input.claims] := by
    unfold feasibleRecordVia feasibleCandidatesVia
    rw [show (input.withOffers c.offers).profile = [] from hp, hfo]
    all_goals rfl
  have hdec : (feasibleRecordVia fp (input.withOffers c.offers)).decision =
      .chosen (f.candidate input.claims).key none := by
    rw [hrec]
    exact selectWith_chosen_of_only (List.nodup_singleton _) (List.nodup_singleton _)
      (List.mem_singleton_self _) he fun c' hc' hne => absurd (List.mem_singleton.1 hc') hne
  have hfind : findFeasibleVia fp (input.withOffers c.offers) (f.candidate input.claims).key =
      some f := by
    unfold findFeasibleVia
    rw [hfo]
    simp [FeasibleOffer.candidate]
  unfold selectFeasibleVia selectCheckedVia
  rw [show (input.withOffers c.offers).profile = [] from hp,
    show Offer.reservedClaims (input.withOffers c.offers) = [] from hr, hm]
  unfold selectAmongVia
  simp only
  rw [hdec]
  simp only [hfind]

/-- `CheckOf fp` from the check of a valid offer. -/
theorem check_of_selectedVia {fp : ProfileFn m need conv}
    (hv : ∀ {i : GenerationInput m need conv} {f : FeasibleOffer m need conv}, ValidVia fp i f →
      Plan.check i.request i.claims i.available f.plan f.offer.lowering i.range.bounds i.name =
        .ok f.code) :
    CheckOf fp := by
  intro input c s hs
  exact hv (feasibleVia_ok (feasibleVia_of_mem (selectFeasibleVia_mem hs))).2

/-- For F's profile: from `FeasibleOffer.check_of_valid` (`ValidVia Offer.feasibleProfile` is
`FeasibleOffer.Valid` by definition). -/
theorem check_of_selectedF : CheckOf (@Offer.feasibleProfile α m need conv) :=
  check_of_selectedVia fun {i f} h => (FeasibleOffer.check_of_valid (show f.Valid i from h)).1

/-- Follows `Offer.generate_of_profile_nil` (Generate.lean:492-497). -/
theorem generateVia_of_profile_nil {fp : ProfileFn m need conv} {hchk : CheckOf fp}
    {input : GenerationInput m need conv} (hp : input.profile = []) :
    generateVia fp hchk input = generateFromVia fp hchk input hp := by
  unfold generateVia
  split
  · rfl
  · next h => rw [hp] at h; cases h

/-- Follows `Offer.generate_eq_ok` (Generate.lean:1030-1045). -/
theorem generateVia_eq_ok {fp : ProfileFn m need conv} {hchk : CheckOf fp}
    {input : GenerationInput m need conv} {os : Collected input.offers}
    {s : Offer.Selected m need conv}
    (hp : input.profile = []) (hos : Collected.of input.offers = .ok os)
    (hs : selectFeasibleVia fp input os = .ok s) :
    generateVia fp hchk input =
      .ok ⟨s.chosen, s.chosen.code, recordOfVia fp input s s.chosen.code⟩ := by
  rw [generateVia_of_profile_nil hp]
  unfold generateFromVia
  rw [hos]
  simp only
  split
  · next r hr => rw [hs] at hr; cases hr
  · next s' hs' =>
    rw [hs] at hs'
    cases hs'
    rw [Offer.checkedCode_eq]

end

end Evidentc.Realization.Trial7
