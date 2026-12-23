import OfferTrial.T7SpecDef

/-!
# Trial 7 at F (`49b2f42`): `Spec-T`, selectivity and the `StmtEq` negations (outcome rows)

The theorems over the definitions of `T7SpecDef.lean`: the soundness rows `Spec-T` (B5, checked
by SC, `mains/T7Meta.lean spec`), the selectivity theorems and their "value differs" proofs
(section 6.1, condition 5), and the negative control of selectivity (section 6.4). These are
outcome rows, elaborated in run 1 only (section 7.2).

Nothing in this file had been elaborated when it was written (P3 elaborates nothing).
-/

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

namespace Evidentc.Realization.Trial7

open Evidentc Evident.Computation Evident.Verification
open Evidentc.Realization.Examples Evidentc.Realization.RangeExamples
  Evidentc.Realization.OfferExamples

/-! ## Soundness rows `Spec-T` (B5) -/

theorem Spec_DU : StmtDU decideFitSpec := by
  intro α m need c s ha hs
  try dsimp only
  unfold decideFitSpec
  rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hs)]

theorem Spec_DF : StmtDF decideFitSpec := by
  intro α m need c cv s
  try dsimp only
  unfold decideFitSpec
  split
  · next ha =>
    split
    · next hs =>
      cases cv with
      | covered h =>
        exact ⟨fun _ => ⟨⟨h, rfl⟩, ha, hs⟩, fun _ => ⟨⟨h, ha, hs⟩, rfl⟩⟩
      | notCovered h =>
        refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨⟨_, he⟩, _⟩ => ?_⟩ <;> cases he
      | unknown =>
        refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨⟨_, he⟩, _⟩ => ?_⟩ <;> cases he
    · next hs =>
      refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨_, _, h⟩ => absurd h hs⟩
      cases he
  · next ha =>
    refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨_, h, _⟩ => absurd h ha⟩
    cases he

theorem Spec_CC : StmtCC coverCheckSpec := by
  intro α m need conv c f d h
  try dsimp only
  refine ⟨f.covers d h, ?_⟩
  unfold coverCheckSpec
  split
  · rfl
  · next h' => rw [h] at h'; cases h'

theorem Spec_PS : StmtPS planSpec := by
  intro α m need conv o e
  try dsimp only
  constructor
  · rintro ⟨p, hq⟩
    unfold planSpec at hq
    rcases hf : e.1.fit with h | ⟨why, h⟩ | why <;> rcases hpr : e.1.proof with _ | ⟨pf⟩ <;>
      simp only [hf, hpr] at hq <;> first | exact ⟨⟨h, rfl⟩, rfl⟩ | cases hq
  · rintro ⟨⟨h, hf⟩, hs⟩
    obtain ⟨⟨pf⟩, hpr⟩ := Option.isSome_iff_exists.1 hs
    refine ⟨o.planOf e h pf, ?_⟩
    unfold planSpec
    rw [hf, hpr]

/-- For every code link `L` (B28 leaves its content open). -/
theorem Spec_AE
    (L : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
      Offer m need conv → Request → Bounds need conv → Code → Assurance.Requirement) :
    StmtAE L (asksSpec L) := by
  intro α m need conv o e h pf req b code
  try dsimp only
  unfold asksSpec
  rw [dif_pos (And.intro h pf)]

/-! ## Selectivity theorems (condition 5): the property holds for a definition whose value
differs from the `specDef` -/

theorem Sel_DU : StmtDU decideFitSel := by
  intro α m need c s ha hs
  try dsimp only
  unfold decideFitSel
  rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hs)]

theorem Sel_DF : StmtDF decideFitSel := by
  intro α m need c cv s
  try dsimp only
  unfold decideFitSel
  split
  · next ha =>
    split
    · next hs =>
      cases cv with
      | covered h =>
        exact ⟨fun _ => ⟨⟨h, rfl⟩, ha, hs⟩, fun _ => ⟨⟨h, ha, hs⟩, rfl⟩⟩
      | notCovered h =>
        refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨⟨_, he⟩, _⟩ => ?_⟩ <;> cases he
      | unknown =>
        refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨⟨_, he⟩, _⟩ => ?_⟩ <;> cases he
    · next hs =>
      refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨_, _, h⟩ => absurd h hs⟩
      cases he
  · next ha =>
    refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨_, h, _⟩ => absurd h ha⟩
    cases he

theorem Sel_CC : StmtCC coverCheckSel := by
  intro α m need conv c f d h
  try dsimp only
  refine ⟨f.covers d h, ?_⟩
  unfold coverCheckSel
  rw [dif_pos h]

theorem Sel_PS : StmtPS planSel := by
  intro α m need conv o e
  try dsimp only
  constructor
  · rintro ⟨p, hq⟩
    unfold planSel at hq
    rcases hf : e.1.fit with h | ⟨why, h⟩ | why <;> rcases hpr : e.1.proof with _ | ⟨pf⟩ <;>
      simp only [hf, hpr] at hq <;> first | exact ⟨⟨h, rfl⟩, rfl⟩ | cases hq
  · rintro ⟨⟨h, hf⟩, hs⟩
    obtain ⟨⟨pf⟩, hpr⟩ := Option.isSome_iff_exists.1 hs
    refine ⟨{ o.planOf e h pf with claim := "sel" }, ?_⟩
    unfold planSel
    rw [hf, hpr]

theorem Sel_AE
    (L : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
      Offer m need conv → Request → Bounds need conv → Code → Assurance.Requirement) :
    StmtAE L (asksSel L) := by
  intro α m need conv o e h pf req b code
  try dsimp only
  unfold asksSel
  rw [dif_pos (And.intro h pf)]

/-! ## The "value differs" theorems, on literal inputs -/

theorem Sel_DF_differs : decideFitSel cvRefuted .rust ≠ decideFitSpec cvRefuted .rust :=
  fun e => by
    have h1 : decideFitSel cvRefuted .rust = .unknown .domain := rfl
    obtain ⟨_, h2⟩ : ∃ h, decideFitSpec cvRefuted .rust = .unfit .domain h := ⟨_, rfl⟩
    exact absurd (h1.symm.trans (e.trans h2)) (fun e' => by cases e')

theorem Sel_CC_differs : coverCheckSel smallRange narrowDomain ≠ coverCheckSpec smallRange narrowDomain :=
  fun e => by
    have hn : ¬ intervalsSub smallRange.intervals narrowDomain.intervals = true := by decide
    have hc : ∀ a, needSmall.space a → split.contract.domain a :=
      fun a (h : a < 65536) => show a < 2 ^ 32 by omega
    have h1 : coverCheckSel smallRange narrowDomain = .covered hc := by
      unfold coverCheckSel
      rw [dif_neg hn, dif_pos hc]
    have h2 : coverCheckSpec smallRange narrowDomain = .unknown := rfl
    exact absurd (h1.symm.trans (e.trans h2)) (fun e' => by cases e')

theorem Sel_PS_differs : planSel (directAt .rust) (directMember .rust) ≠
    planSpec (directAt .rust) (directMember .rust) := fun e =>
  absurd (congrArg (Option.map Plan.claim) e) (by decide)

theorem Sel_AE_differs :
    asksSel Offer.linkRequirement (directAt .wgsl) (directMember .wgsl) askProven boundsSmall
        codeW ≠
      asksSpec Offer.linkRequirement (directAt .wgsl) (directMember .wgsl) askProven boundsSmall
        codeW := by
  have hn : ¬ (Fit needSmall (directMember .wgsl).1.contract (directAt .wgsl).site ∧
      (directMember .wgsl).1.contract.Holds (directAt .wgsl).impl.impl) :=
    fun hp => absurd hp.1.site (by decide)
  unfold asksSel asksSpec
  simp only [dif_neg hn]
  intro e
  exact absurd (congrArg List.length e) (by decide)

theorem NStmtEq_Fit : ¬ StmtEqFit decideFitSel := fun h => Sel_DF_differs (h cvRefuted .rust)

theorem NStmtEq_Cover : ¬ StmtEqCover coverCheckSel := fun h =>
  Sel_CC_differs (h smallRange narrowDomain)

theorem NStmtEq_Plan : ¬ StmtEqPlan planSel := fun h =>
  Sel_PS_differs (h (directAt .rust) (directMember .rust))

theorem NStmtEq_Asks : ¬ StmtEqAsks Offer.linkRequirement (asksSel Offer.linkRequirement) :=
  fun h => Sel_AE_differs (h (directAt .wgsl) (directMember .wgsl) askProven boundsSmall codeW)

end Evidentc.Realization.Trial7
