import OfferTrial.T7Stmt
import OfferTrial.T7ChainLemmas
import OfferTrial.Wrappers.O7

/-!
# Trial 7 at F (`49b2f42`): the negation `N_O7_GOS`

PREREGISTRATION.md, section 5.1, rows O6 to O8′, and section 5.4 (a B-own row). One negation
per module. It imports the statements, the copied chain
and its lemmas (`T7ChainDefs.lean`, `T7ChainLemmas.lean`; no outcome row) and its own row's
wrapper (`Wrappers/O7.lean`) only.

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

/-! ## O7's `CheckOf` (moved from the chain: it reads O7's wrapper) -/

section
variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-- For O7's profile: follows the first conjunct of `FeasibleOffer.check_of_valid`
(Feasible.lean:422-434), with the positions of O7's order (the further requirements, then the
asks). -/
theorem check_of_validO7 {input : GenerationInput m need conv} {f : FeasibleOffer m need conv}
    (h : ValidVia feasibleProfileO7 input f) :
    Plan.check input.request input.claims input.available f.plan f.offer.lowering
      input.range.bounds input.name = .ok f.code := by
  obtain ⟨hav, -, -, hcode, hmet⟩ := h
  have hall := Assurance.check_met_iff.1 hmet
  refine Plan.check_ok_iff.2 ⟨hcode, hav, Assurance.check_met_iff.2 fun r hr => hall r ?_⟩
  simp only [Plan.requirements, List.mem_cons] at hr
  rcases hr with rfl | hr
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact List.mem_append_left _ hr

theorem check_of_selectedO7 : CheckOf (@feasibleProfileO7 α m need conv) :=
  check_of_selectedVia check_of_validO7

end

/-- O7, `generate_own_support`: with one satisfied further requirement, the generation succeeds
and its support begins with the further requirement, not with the code link. -/
theorem N_O7_GOS : ¬ StmtGOS (generateVia feasibleProfileO7 check_of_selectedO7) := fun h => by
  have hf : feasibleVia feasibleProfileO7 (inputO7.withOffers collectedDirect.offers)
      (directAt .rust) = .ok ⟨directAt .rust, rustFitting, direct.realizes, directCode⟩ := rfl
  have hfo := feasibleOffersVia_single rfl hf
  have hs := selectFeasibleVia_single collectedDirect (input := inputO7) rfl (by decide) hfo
    (by unfold missingObjectiveVia; rw [hfo]; rfl) rfl
  have hg := generateVia_eq_ok (hchk := check_of_selectedO7) rfl (Collected.of_ok collectDirect) hs
  obtain ⟨rest, hsup, -, -⟩ := h hg
  -- The head of the right side is the code link whatever `rest` is (`rfl`), so the equation
  -- below has no free variable and `decide` evaluates its negation.
  have hh := (congrArg
    (fun l : List (Assurance.Requirement × List Assurance.Claim) => l.head?.map (·.1.claim))
    hsup).trans (rfl : _ = some codeLinkClaim)
  exact absurd hh (by decide)

end Evidentc.Realization.Trial7
