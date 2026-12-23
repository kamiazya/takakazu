import OfferTrial.T7Stmt
import OfferTrial.T7Wrappers

/-!
# Trial 7 at F (`49b2f42`): the negations

PREREGISTRATION.md, section 5.1, column "Negated proposition", and section 5.4.1. Each `N_*`
is the negation of a statement of `T7Stmt.lean` at the wrappers of `T7Wrappers.lean`, on explicit
literal inputs. Run 1 elaborates this file; `mains/T7Axioms.lean` prints the axioms of each. The
rows not written here are listed in p3/README.md ("Open").

Nothing in this file had been elaborated when it was written (P3 elaborates nothing).
-/

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

namespace Evidentc.Realization.Trial7

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (Metric TieRule)
open Evidentc.Realization.Selection (KeyOrder Facts Candidate Record Decision)
open Evidentc.Realization.Examples Evidentc.Realization.RangeExamples
  Evidentc.Realization.OfferExamples
open private survivors decideSurvivors decideSurvivors_ne_duplicateKeys
  from Evidentc.Realization.Select

/-! ## The negations (section 5.1, column "Negated proposition") -/

/-- A1: at `needSmall`, `direct`'s contract and Rust, where the accuracy and the site hold. -/
theorem N_A1 : ¬ StmtDU decideFitA1 := fun h => by
  have h1 := h (need := needSmall) (c := direct.contract) (s := .rust) rfl rfl
  have h2 : decideFitA1 (Cover.unknown : Cover needSmall direct.contract) .rust =
      .unknown .accuracy := rfl
  exact absurd (h2.symm.trans h1) (fun e => by cases e)

/-- A2: at the covered cell `smallRange` ⊆ `directDomain`, in Rust. -/
theorem N_A2 : ¬ StmtDF decideFitA2 := fun h => by
  obtain ⟨_, he⟩ := (h (cv := Cover.covered covSmall) (s := .rust)).2 ⟨⟨covSmall, rfl⟩, rfl, rfl⟩
  have h2 : decideFitA2 (Cover.covered covSmall) .rust = .unknown .domain := rfl
  exact absurd (h2.symm.trans he) (fun e => by cases e)

/-- A3: at `smallRange` and `directDomain`, whose intervals are inside. -/
theorem N_A3 : ¬ StmtCC coverCheckA3 := fun h => by
  obtain ⟨_, he⟩ := h (f := smallRange) (d := directDomain) (by decide)
  have h2 : coverCheckA3 smallRange directDomain = .unknown := rfl
  exact absurd (h2.symm.trans he) (fun e => by cases e)

/-- A4: at `direct` in Rust, whose entry fits and has its proof. -/
theorem N_A4 : ¬ StmtPS planA4 := fun h => by
  obtain ⟨_, he⟩ := (h (o := directAt .rust) (e := directMember .rust)).2 ⟨directRust_fits, rfl⟩
  have h2 : planA4 (directAt .rust) (directMember .rust) = none := rfl
  exact absurd (h2.symm.trans he) (fun e => by cases e)

/-- A5, `asks_link`: the code link is not among the asks (WGSL offer, `askProven`,
`boundsSmall`, `codeW`). -/
theorem N_A5_AL : ¬ StmtAL Offer.linkRequirement asksA5 := fun h =>
  absurd (h (directAt .wgsl) (directMember .wgsl) askProven boundsSmall codeW).1 (by decide)

/-- A5, `asks_eq`: one ask instead of two (`direct` in Rust, whose entry fits). -/
theorem N_A5_AE : ¬ StmtAE Offer.linkRequirement asksA5 := fun h => by
  obtain ⟨hf, _⟩ := directRust_fits
  exact absurd (congrArg List.length
    (h (directAt .rust) (directMember .rust) hf direct.realizes askProven boundsSmall codeW))
    (by decide)

/-- A6: the subject of the code link names Rust for a WGSL offer. -/
theorem N_A6 : ¬ StmtAL linkA6 (asksVia linkA6) := fun h =>
  absurd (h (directAt .wgsl) (directMember .wgsl) askProven boundsSmall codeW).2.2.1 (by decide)

/-- A7: the code link asks `proven` for a `tested` request. -/
theorem N_A7 : ¬ StmtAL linkA7 (asksVia linkA7) := fun h =>
  absurd (h (directAt .wgsl) (directMember .wgsl) askTested boundsSmall codeW).2.2.2.1 (by decide)

/-- A8, written against `StmtVE` with both varied functions (`valuesA8`, `errorBoundA8`). By
reading, the statement is **true** under A8: its first conjunct holds by definition and its
second holds with the bound `1` at an exact contract (`PREDICTIONS-BY-READING.md`, A8). This
negation is therefore predicted not to elaborate (condition 3 fails: not caught). It is kept as
the registered row and not changed to escape that prediction. -/
theorem N_A8 : ¬ StmtVE valuesA8 errorBoundA8 := fun h =>
  absurd (h directTestedAt testedFitting).1 (by decide)

/-- A9: the two sites have one number. -/
theorem N_A9 : ¬ Function.Injective siteCodeA9 := fun h =>
  absurd (h (a₁ := .rust) (a₂ := .wgsl) rfl) (by decide)

/-- A10: `direct` in Rust and in WGSL (one model, two sites) have one encoding. -/
theorem N_A10 : ¬ Function.Injective encodeA10 := fun h =>
  absurd (congrArg CandidateId.site
    (h (a₁ := (directAt .rust).candidateId) (a₂ := (directAt .wgsl).candidateId) rfl))
    (by decide)

/-- A11: on the two keys `[0]` and `[1]`, the copy returns `[1]`, which is not least. -/
theorem N_A11 : ¬ StmtLS leastA11 := fun h =>
  absurd ((h (o := natListOrder) (l := [[0], [1]]) (n := [1])).1 (by decide)).2 (by decide)

/-- A12: with the key `[0]` twice, the copy's decision is never `duplicateKeys`. -/
theorem N_A12 : ¬ StmtDK selectWithA12 := fun h => by
  have h1 := (h (o := natListOrder) (q := leastFirst) (p := [])
    (ks := [dupCand, dupCand])
    (ns := repeated (sortKeys natListOrder ([dupCand, dupCand].map (·.key))))).2
    ⟨by decide, rfl⟩
  have h2 : applyTie natListOrder leastFirst.tie
      (decideSurvivors leastFirst.objectives
        (survivors leastFirst
          (sortByKey natListOrder ([dupCand, dupCand].map (Candidate.facts []))))).2 =
      .duplicateKeys (repeated (sortKeys natListOrder ([dupCand, dupCand].map (·.key)))) := h1
  exact decideSurvivors_ne_duplicateKeys _ _ _ (applyTie_duplicateKeys h2)

/-- O6, `check_of_valid`: with no claim at hand and nothing further, `direct` in Rust is valid
for the copy, and the code link is not satisfied. -/
theorem N_O6_CV : ¬ StmtCV ValidO6 := fun h => by
  obtain ⟨code, hcode⟩ : ∃ code, (directAt .rust).code? "scale" = .ok code := ⟨_, rfl⟩
  have hv : ValidO6 (FeasibleExamples.input [directAt .rust] [])
      ({ offer := directAt .rust, entry := rustFitting, proof := direct.realizes, code } :
        FeasibleOffer scale needSmall wordConvention) :=
    ⟨by decide, rfl, rfl, hcode, rfl⟩
  exact absurd ((Assurance.Requirement.holds_iff _ _).2 (h hv).2.1) (by decide)

end Evidentc.Realization.Trial7
