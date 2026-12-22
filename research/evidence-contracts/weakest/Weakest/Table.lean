import Weakest.Fixtures

/-!
# Every cell, every class row, every mutant kill and the strictness of the chain

Pre-registration: `PREREG-WEAKEST.md` §5–§6, as amended by `PREREG-WEAKEST-AMEND.md` §2, §3 and §5.
A cell `cell_<ctl>_<rule>` states the rule's outcome on the control: the rule itself for an
admission, its negation for a refusal. For KSR-w the cell is at the witness `ksrE` (the rule's
body at that record). A refusal is proved once, for the most admissive rule that refuses, and
carried down the chain W0 ⇒ W5 ⇒ W1 ⇒ W2o ⇒ W2; an admission is proved once, for the least
admissive rule that admits, and carried up.
-/

namespace EvidenceContracts.Weakest

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open Evidentc.Realization.Examples

/-! ## KREF, KREF2, N-LBL, N-REFENV: a refutation of an implied contract (class L) -/

theorem cell_KREF_W2 : ¬ W2 krefL krefReq .tested :=
  not_W2_of_refuted (d := krefR.toD) (by simp [krefL, toDs]) rfl
    ⟨.inr rfl, .inr rfl, by decide +kernel⟩
theorem cell_KREF_W2o : ¬ W2o krefL krefReq .tested := fun h => cell_KREF_W2 (chain_W2o_W2 h)
theorem cell_KREF_W1 : ¬ W1 krefL krefReq .tested := fun h => cell_KREF_W2o (chain_W1_W2o h)
theorem cell_KREF_W5 : ¬ W5 krefL krefReq .tested := fun h => cell_KREF_W1 (chain_W5_W1 h)
theorem cell_KREF_W0 : ¬ W0 krefL krefReq .tested := fun h => cell_KREF_W5 (chain_W0_W5 h)

theorem cell_KREF2_W2 : ¬ W2 kref2L kref2Req .tested :=
  not_W2_of_refuted (d := krefR.toD) (by simp [kref2L, toDs]) rfl
    ⟨.inr rfl, .inr rfl, by decide +kernel⟩
theorem cell_KREF2_W2o : ¬ W2o kref2L kref2Req .tested :=
  fun h => cell_KREF2_W2 (chain_W2o_W2 h)
theorem cell_KREF2_W1 : ¬ W1 kref2L kref2Req .tested := fun h => cell_KREF2_W2o (chain_W1_W2o h)
theorem cell_KREF2_W5 : ¬ W5 kref2L kref2Req .tested := fun h => cell_KREF2_W1 (chain_W5_W1 h)
theorem cell_KREF2_W0 : ¬ W0 kref2L kref2Req .tested := fun h => cell_KREF2_W5 (chain_W0_W5 h)

theorem cell_NLBL_W2 : ¬ W2 nlblL krefReq .tested :=
  not_W2_of_refuted (d := nlblR.toD) (by simp [nlblL, toDs]) rfl
    ⟨.inr rfl, .inr rfl, by decide +kernel⟩
theorem cell_NLBL_W2o : ¬ W2o nlblL krefReq .tested := fun h => cell_NLBL_W2 (chain_W2o_W2 h)
theorem cell_NLBL_W1 : ¬ W1 nlblL krefReq .tested := fun h => cell_NLBL_W2o (chain_W1_W2o h)
theorem cell_NLBL_W5 : ¬ W5 nlblL krefReq .tested := fun h => cell_NLBL_W1 (chain_W5_W1 h)
theorem cell_NLBL_W0 : ¬ W0 nlblL krefReq .tested := fun h => cell_NLBL_W5 (chain_W0_W5 h)

theorem cell_NREFENV_W2 : ¬ W2 nrefenvL nrefenvReq .tested :=
  not_W2_of_refuted (d := nrefenvR.toD) (by simp [nrefenvL, toDs]) rfl
    ⟨.inr rfl, .inr rfl, by decide +kernel⟩
theorem cell_NREFENV_W2o : ¬ W2o nrefenvL nrefenvReq .tested :=
  fun h => cell_NREFENV_W2 (chain_W2o_W2 h)
theorem cell_NREFENV_W1 : ¬ W1 nrefenvL nrefenvReq .tested :=
  fun h => cell_NREFENV_W2o (chain_W1_W2o h)
theorem cell_NREFENV_W5 : ¬ W5 nrefenvL nrefenvReq .tested :=
  fun h => cell_NREFENV_W1 (chain_W5_W1 h)
theorem cell_NREFENV_W0 : ¬ W0 nrefenvL nrefenvReq .tested :=
  fun h => cell_NREFENV_W5 (chain_W0_W5 h)

/-! ## KREF3 and KCONV: a refutation of an unimplied contract (class L′) -/

theorem cell_KREF3_W2o : W2o kref3L kref3Req .tested :=
  ⟨kref3E.toD, wit_of (by simp [kref3L, toDs]) rfl rfl (by decide +kernel),
    refO_of_each (by
      intro d hd
      simp only [kref3L] at hd
      split_mem hd
      · exact .inl (by decide +kernel)
      · exact .inr (.inl (by decide +kernel))),
    wr_iff.2 (by decide +kernel)⟩
theorem cell_KREF3_W2 : W2 kref3L kref3Req .tested := chain_W2o_W2 cell_KREF3_W2o
theorem cell_KREF3_W1 : ¬ W1 kref3L kref3Req .tested :=
  not_W1_of_each (by
    intro e he
    simp only [kref3L] at he
    split_mem he <;> exact .inl (by decide +kernel))
theorem cell_KREF3_W5 : ¬ W5 kref3L kref3Req .tested := fun h => cell_KREF3_W1 (chain_W5_W1 h)
theorem cell_KREF3_W0 : ¬ W0 kref3L kref3Req .tested := fun h => cell_KREF3_W5 (chain_W0_W5 h)

theorem cell_KCONV_W2o : W2o kconvL kconvReq .tested :=
  ⟨kconvE.toD, wit_of (by simp [kconvL, toDs]) rfl rfl (by decide +kernel),
    refO_of_each (by
      intro d hd
      simp only [kconvL] at hd
      split_mem hd
      · exact .inl (by decide +kernel)
      · exact .inr (.inr (.inr flip_ne_word))),
    wr_iff.2 (by decide +kernel)⟩
theorem cell_KCONV_W2 : W2 kconvL kconvReq .tested := chain_W2o_W2 cell_KCONV_W2o
theorem cell_KCONV_W1 : ¬ W1 kconvL kconvReq .tested :=
  not_W1_of_each (by
    intro e he
    simp only [kconvL] at he
    split_mem he
    · exact .inl (by decide +kernel)
    · exact .inr (.inr flip_ne_word))
theorem cell_KCONV_W5 : ¬ W5 kconvL kconvReq .tested := fun h => cell_KCONV_W1 (chain_W5_W1 h)
theorem cell_KCONV_W0 : ¬ W0 kconvL kconvReq .tested := fun h => cell_KCONV_W5 (chain_W0_W5 h)

/-! ## N-REFO (class L″) and N-REFN -/

theorem cell_NREFO_W2 : W2 nrefoL nrefReq .tested :=
  ⟨nrefnW.toD, wit_of (by simp [nrefoL, toDs]) rfl rfl (by decide +kernel),
    refI_of_each (by
      intro d hd
      simp only [nrefoL] at hd
      split_mem hd
      · exact .inl (by decide +kernel)
      · exact .inr (.inl (by decide +kernel))),
    wr_iff.2 (by decide +kernel)⟩
theorem cell_NREFO_W2o : ¬ W2o nrefoL nrefReq .tested :=
  not_W2o_of_refuted (d := nrefoR.toD) (by simp [nrefoL, toDs]) rfl
    ⟨rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
theorem cell_NREFO_W1 : ¬ W1 nrefoL nrefReq .tested := fun h => cell_NREFO_W2o (chain_W1_W2o h)
theorem cell_NREFO_W5 : ¬ W5 nrefoL nrefReq .tested := fun h => cell_NREFO_W1 (chain_W5_W1 h)
theorem cell_NREFO_W0 : ¬ W0 nrefoL nrefReq .tested := fun h => cell_NREFO_W5 (chain_W0_W5 h)

theorem cell_NREFN_W0 : W0 nrefnL nrefReq .tested :=
  admit_of (e := nrefnW.toD.toEvid) (by simp [nrefnL, toDs]) rfl rfl (by decide +kernel)
theorem cell_NREFN_W5 : W5 nrefnL nrefReq .tested := chain_W0_W5 cell_NREFN_W0
theorem cell_NREFN_W1 : W1 nrefnL nrefReq .tested := chain_W5_W1 cell_NREFN_W5
theorem cell_NREFN_W2o : W2o nrefnL nrefReq .tested := chain_W1_W2o cell_NREFN_W1
theorem cell_NREFN_W2 : W2 nrefnL nrefReq .tested := chain_W2o_W2 cell_NREFN_W2o

/-! ## E6, E7, Q7D: a valid record added (class U) -/

theorem cell_E6_W1 : W1 e6L e6Req .tested :=
  ⟨r2E.toD, wit_of (by simp [e6L, toDs]) rfl rfl (by decide +kernel),
    ref0_iff.2 (by decide +kernel), wr_iff.2 (by decide +kernel)⟩
theorem cell_E6_W2o : W2o e6L e6Req .tested := chain_W1_W2o cell_E6_W1
theorem cell_E6_W2 : W2 e6L e6Req .tested := chain_W2o_W2 cell_E6_W2o
theorem cell_E6_W5 : ¬ W5 e6L e6Req .tested :=
  not_W5_of_each (by
    intro e he
    simp only [e6L] at he
    split_mem he <;> exact .inl (by decide +kernel))
theorem cell_E6_W0 : ¬ W0 e6L e6Req .tested := fun h => cell_E6_W5 (chain_W0_W5 h)

theorem cell_E7_W5 : W5 e7L e7Req .tested :=
  ⟨e7a.toD, wit_of (by simp [e7L, toDs]) rfl rfl (by decide +kernel),
    def5_iff.2 (by decide +kernel), ref0_iff.2 (by decide +kernel), wr_iff.2 (by decide +kernel)⟩
theorem cell_E7_W1 : W1 e7L e7Req .tested := chain_W5_W1 cell_E7_W5
theorem cell_E7_W2o : W2o e7L e7Req .tested := chain_W1_W2o cell_E7_W1
theorem cell_E7_W2 : W2 e7L e7Req .tested := chain_W2o_W2 cell_E7_W2o
theorem cell_E7_W0 : ¬ W0 e7L e7Req .tested := not_admit_of (by decide +kernel)

theorem cell_Q7D_W5 : W5 q7L q7Req .tested :=
  ⟨q7Run.toD, wit_of (by simp [q7L, toDs]) rfl rfl (by decide +kernel),
    def5_iff.2 (by decide +kernel), ref0_iff.2 (by decide +kernel), wr_iff.2 (by decide +kernel)⟩
theorem cell_Q7D_W1 : W1 q7L q7Req .tested := chain_W5_W1 cell_Q7D_W5
theorem cell_Q7D_W2o : W2o q7L q7Req .tested := chain_W1_W2o cell_Q7D_W1
theorem cell_Q7D_W2 : W2 q7L q7Req .tested := chain_W2o_W2 cell_Q7D_W2o
theorem cell_Q7D_W0 : ¬ W0 q7L q7Req .tested := not_admit_of (by decide +kernel)

/-! ## KF1, KFUN (class U) -/

theorem cell_KF1_W5 : W5 kf1L r1Req .proven :=
  ⟨kf1E.toD, wit_of (by simp [kf1L, toDs]) rfl rfl (by decide +kernel),
    def5_iff.2 (by decide +kernel), ref0_iff.2 (by decide +kernel), wr_iff.2 (by decide +kernel)⟩
theorem cell_KF1_W1 : W1 kf1L r1Req .proven := chain_W5_W1 cell_KF1_W5
theorem cell_KF1_W2o : W2o kf1L r1Req .proven := chain_W1_W2o cell_KF1_W1
theorem cell_KF1_W2 : W2 kf1L r1Req .proven := chain_W2o_W2 cell_KF1_W2o
theorem cell_KF1_W0 : ¬ W0 kf1L r1Req .proven := KF1_D

theorem cell_KFUN_W1 : W1 kfunL kconvReq .proven :=
  ⟨kfunE.toD, wit_of (by simp [kfunL, toDs]) rfl rfl (by decide +kernel),
    ref0_iff.2 (by decide +kernel), wr_iff.2 (by decide +kernel)⟩
theorem cell_KFUN_W2o : W2o kfunL kconvReq .proven := chain_W1_W2o cell_KFUN_W1
theorem cell_KFUN_W2 : W2 kfunL kconvReq .proven := chain_W2o_W2 cell_KFUN_W2o
theorem cell_KFUN_W5 : ¬ W5 kfunL kconvReq .proven :=
  not_W5_of_each (by
    intro e he
    simp only [kfunL] at he
    split_mem he
    · exact .inl (by decide +kernel)
    · exact .inr (.inl mixed_ne_fixed))
theorem cell_KFUN_W0 : ¬ W0 kfunL kconvReq .proven := fun h => cell_KFUN_W5 (chain_W0_W5 h)

/-! ## KSR: admission (KSRa) and the witness `ksrE` (KSRw) -/

theorem cell_KSRa_W0 : W0 ksrL ksrReq .proven :=
  admit_of (e := ksrF.toD.toEvid) (by simp [ksrL, toDs]) rfl rfl (by decide +kernel)
theorem cell_KSRa_W5 : W5 ksrL ksrReq .proven := chain_W0_W5 cell_KSRa_W0
theorem cell_KSRa_W1 : W1 ksrL ksrReq .proven := chain_W5_W1 cell_KSRa_W5
theorem cell_KSRa_W2o : W2o ksrL ksrReq .proven := chain_W1_W2o cell_KSRa_W1
theorem cell_KSRa_W2 : W2 ksrL ksrReq .proven := chain_W2o_W2 cell_KSRa_W2o

theorem cell_KSRw_W1 : W1b ksrL ksrReq .proven ksrE.toD :=
  ⟨wit_of (by simp [ksrL, toDs]) rfl rfl (by decide +kernel), ref0_iff.2 (by decide +kernel),
    wr_iff.2 (by decide +kernel)⟩
theorem cell_KSRw_W2o : W2ob ksrL ksrReq .proven ksrE.toD := W1b_W2ob cell_KSRw_W1
theorem cell_KSRw_W2 : W2b ksrL ksrReq .proven ksrE.toD := W2ob_W2b cell_KSRw_W2o
theorem cell_KSRw_W5 : ¬ W5b ksrL ksrReq .proven ksrE.toD := fun ⟨_, hdef, _, _⟩ =>
  absurd (hdef ksrD.toD (by simp [ksrL, toDs])
    ((Assurance.Requirement.reads_iff _ _).1 (by decide +kernel)) (by decide +kernel))
    (by decide +kernel)
theorem cell_KSRw_W0 : ¬ W0b ksrL ksrReq .proven ksrE.toD := fun h => cell_KSRw_W5 (W0b_W5b h)

/-! ## N-NAR -/

theorem cell_NNAR1_W0 : W0 nnar1L narReq .proven :=
  admit_of (e := narP.toD.toEvid) (by simp [nnar1L, toDs]) rfl rfl (by decide +kernel)
theorem cell_NNAR1_W5 : W5 nnar1L narReq .proven := chain_W0_W5 cell_NNAR1_W0
theorem cell_NNAR1_W1 : W1 nnar1L narReq .proven := chain_W5_W1 cell_NNAR1_W5
theorem cell_NNAR1_W2o : W2o nnar1L narReq .proven := chain_W1_W2o cell_NNAR1_W1
theorem cell_NNAR1_W2 : W2 nnar1L narReq .proven := chain_W2o_W2 cell_NNAR1_W2o

theorem cell_NNAR2_W1 : W1 nnar2L narReq .proven :=
  ⟨narP2.toD, wit_of (by simp [nnar2L, toDs]) rfl rfl (by decide +kernel),
    ref0_iff.2 (by decide +kernel), wr_iff.2 (by decide +kernel)⟩
theorem cell_NNAR2_W2o : W2o nnar2L narReq .proven := chain_W1_W2o cell_NNAR2_W1
theorem cell_NNAR2_W2 : W2 nnar2L narReq .proven := chain_W2o_W2 cell_NNAR2_W2o
theorem cell_NNAR2_W5 : ¬ W5 nnar2L narReq .proven :=
  not_W5_of_each (by
    intro e he
    simp only [nnar2L] at he
    split_mem he <;> exact .inl (by decide +kernel))
theorem cell_NNAR2_W0 : ¬ W0 nnar2L narReq .proven := fun h => cell_NNAR2_W5 (chain_W0_W5 h)

/-! ## N-ENV, N-ILL: no admissible witness -/

theorem cell_NENV_W2 : ¬ W2 nenvL nenvReq .tested :=
  not_W2_of_each (by
    intro e he
    simp only [nenvL] at he
    split_mem he
    exact .inl (by decide +kernel))
theorem cell_NENV_W2o : ¬ W2o nenvL nenvReq .tested := fun h => cell_NENV_W2 (chain_W2o_W2 h)
theorem cell_NENV_W1 : ¬ W1 nenvL nenvReq .tested := fun h => cell_NENV_W2o (chain_W1_W2o h)
theorem cell_NENV_W5 : ¬ W5 nenvL nenvReq .tested := fun h => cell_NENV_W1 (chain_W5_W1 h)
theorem cell_NENV_W0 : ¬ W0 nenvL nenvReq .tested := fun h => cell_NENV_W5 (chain_W0_W5 h)

theorem cell_NILL_W2 : ¬ W2 nillL kconvReq .tested :=
  not_W2_of_each (by
    intro e he
    simp only [nillL] at he
    split_mem he <;> exact .inl (by decide +kernel))
theorem cell_NILL_W2o : ¬ W2o nillL kconvReq .tested := fun h => cell_NILL_W2 (chain_W2o_W2 h)
theorem cell_NILL_W1 : ¬ W1 nillL kconvReq .tested := fun h => cell_NILL_W2o (chain_W1_W2o h)
theorem cell_NILL_W5 : ¬ W5 nillL kconvReq .tested := fun h => cell_NILL_W1 (chain_W5_W1 h)
theorem cell_NILL_W0 : ¬ W0 nillL kconvReq .tested := fun h => cell_NILL_W5 (chain_W0_W5 h)

/-! ## N-MAX -/

theorem cell_NMAX_W0 : W0 nmaxL kconvReq .tested :=
  admit_of (e := kconvE.toD.toEvid) (by simp [nmaxL, toDs]) rfl rfl (by decide +kernel)
theorem cell_NMAX_W5 : W5 nmaxL kconvReq .tested := chain_W0_W5 cell_NMAX_W0
theorem cell_NMAX_W1 : W1 nmaxL kconvReq .tested := chain_W5_W1 cell_NMAX_W5
theorem cell_NMAX_W2o : W2o nmaxL kconvReq .tested := chain_W1_W2o cell_NMAX_W1
theorem cell_NMAX_W2 : W2 nmaxL kconvReq .tested := chain_W2o_W2 cell_NMAX_W2o
/-- W3r refuses N-MAX: the only serving record is not maximal among the records over its range. -/
theorem cell_NMAX_W3r : ¬ W3r nmaxL kconvReq .tested := by
  rintro ⟨e, hw, hmax, -, -⟩
  have he := hw.1
  simp only [nmaxL] at he
  split_mem he
  · exact hmax ⟨nmaxP.toD, by simp [nmaxL, toDs],
      (Assurance.Requirement.reads_iff _ _).1 (by decide +kernel), by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · exact mixed_ne_fixed hw.2.1.handle

/-! ## The class of each added record (amendment §3): W0 admits the base, W0 refuses the base
plus the record, and the record's class -/

theorem class_E6 : W0 e6Base e6Req .tested ∧ ¬ W0 e6L e6Req .tested ∧ ClassU e6Est.toD :=
  ⟨admit_of (e := r2E.toD.toEvid) (by simp [e6Base, toDs]) rfl rfl (by decide +kernel),
    cell_E6_W0, by unfold ClassU; decide +kernel⟩
theorem class_E7 : W0 e7Base e7Req .tested ∧ ¬ W0 e7L e7Req .tested ∧ ClassU e7b.toD :=
  ⟨admit_of (e := e7a.toD.toEvid) (by simp [e7Base, toDs]) rfl rfl (by decide +kernel),
    cell_E7_W0, by unfold ClassU; decide +kernel⟩
theorem class_Q7D : W0 q7Base q7Req .tested ∧ ¬ W0 q7L q7Req .tested ∧ ClassU q7Smp.toD :=
  ⟨admit_of (e := q7Run.toD.toEvid) (by simp [q7Base, toDs]) rfl rfl (by decide +kernel),
    cell_Q7D_W0, by unfold ClassU; decide +kernel⟩
theorem class_KF1 : W0 (toDs [kf1E]) r1Req .proven ∧ ¬ W0 kf1L r1Req .proven ∧ ClassU kf1D.toD :=
  ⟨R1_D, cell_KF1_W0, by unfold ClassU; decide +kernel⟩
theorem class_KFUN :
    W0 (toDs [kfunE]) kconvReq .proven ∧ ¬ W0 kfunL kconvReq .proven ∧ ClassU kfunM.toD :=
  ⟨admit_of (e := kfunE.toD.toEvid) (by simp [toDs]) rfl rfl (by decide +kernel),
    cell_KFUN_W0, by unfold ClassU; decide +kernel⟩
/-- KSR-w: the base and the record refused together, and the witness `ksrE` refused in KSR's
list, where admission still holds through `ksrF` (`cell_KSRa_W0`). -/
theorem class_KSRw : W0 (toDs [ksrE]) ksrReq .proven ∧ ¬ W0 (toDs [ksrE, ksrD]) ksrReq .proven ∧
    ¬ W0b ksrL ksrReq .proven ksrE.toD ∧ ClassU ksrD.toD :=
  ⟨admit_of (e := ksrE.toD.toEvid) (by simp [toDs]) rfl rfl (by decide +kernel),
    not_admit_of (by decide +kernel), cell_KSRw_W0, by unfold ClassU; decide +kernel⟩
theorem class_NNAR2 :
    W0 (toDs [narP2]) narReq .proven ∧ ¬ W0 nnar2L narReq .proven ∧ ClassU narT.toD :=
  ⟨admit_of (e := narP2.toD.toEvid) (by simp [toDs]) rfl rfl (by decide +kernel),
    cell_NNAR2_W0, by unfold ClassU; decide +kernel⟩
theorem class_KREF :
    W0 (toDs [krefE]) krefReq .tested ∧ ¬ W0 krefL krefReq .tested ∧ ClassL krefReq krefR.toD :=
  ⟨admit_of (e := krefE.toD.toEvid) (by simp [toDs]) rfl rfl (by decide +kernel),
    cell_KREF_W0, rfl, ⟨.inr rfl, .inr rfl, by decide +kernel⟩⟩
theorem class_KREF2 : W0 (toDs [kref2E]) kref2Req .tested ∧ ¬ W0 kref2L kref2Req .tested ∧
    ClassL kref2Req krefR.toD :=
  ⟨admit_of (e := kref2E.toD.toEvid) (by simp [toDs]) rfl rfl (by decide +kernel),
    cell_KREF2_W0, rfl, ⟨.inr rfl, .inr rfl, by decide +kernel⟩⟩
theorem class_NLBL :
    W0 (toDs [krefE]) krefReq .tested ∧ ¬ W0 nlblL krefReq .tested ∧ ClassL krefReq nlblR.toD :=
  ⟨admit_of (e := krefE.toD.toEvid) (by simp [toDs]) rfl rfl (by decide +kernel),
    cell_NLBL_W0, rfl, ⟨.inr rfl, .inr rfl, by decide +kernel⟩⟩
theorem class_NREFENV : W0 nrefenvBase nrefenvReq .tested ∧ ¬ W0 nrefenvL nrefenvReq .tested ∧
    ClassL nrefenvReq nrefenvR.toD :=
  ⟨admit_of (e := krefE.toD.toEvid) (by simp [nrefenvBase, toDs]) rfl rfl (by decide +kernel),
    cell_NREFENV_W0, rfl, ⟨.inr rfl, .inr rfl, by decide +kernel⟩⟩
theorem class_NREFO : W0 nrefBase nrefReq .tested ∧ ¬ W0 nrefoL nrefReq .tested ∧
    ClassL2 nrefReq nrefoR.toD :=
  ⟨admit_of (e := nrefnW.toD.toEvid) (by simp [nrefBase, toDs]) rfl rfl (by decide +kernel),
    cell_NREFO_W0, rfl, ⟨rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩,
    fun h => absurd h.key (by decide +kernel)⟩
theorem class_KREF3 : W0 (toDs [kref3E]) kref3Req .tested ∧ ¬ W0 kref3L kref3Req .tested ∧
    ClassL1 kref3Req krefR.toD :=
  ⟨admit_of (e := kref3E.toD.toEvid) (by simp [toDs]) rfl rfl (by decide +kernel),
    cell_KREF3_W0, rfl, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    fun h => absurd h.accuracy (by decide +kernel)⟩
theorem class_KCONV : W0 (toDs [kconvE]) kconvReq .tested ∧ ¬ W0 kconvL kconvReq .tested ∧
    ClassL1 kconvReq kconvR.toD :=
  ⟨admit_of (e := kconvE.toD.toEvid) (by simp [toDs]) rfl rfl (by decide +kernel),
    cell_KCONV_W0, rfl, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    fun h => flip_ne_word h.conv⟩

/-! ## The strictness of each link of the chain -/

theorem strict_W0_W5 : W5 kf1L r1Req .proven ∧ ¬ W0 kf1L r1Req .proven :=
  ⟨cell_KF1_W5, cell_KF1_W0⟩
theorem strict_W5_W1 : W1 e6L e6Req .tested ∧ ¬ W5 e6L e6Req .tested := ⟨cell_E6_W1, cell_E6_W5⟩
theorem strict_W1_W2o : W2o kref3L kref3Req .tested ∧ ¬ W1 kref3L kref3Req .tested :=
  ⟨cell_KREF3_W2o, cell_KREF3_W1⟩
theorem strict_W2o_W2 : W2 nrefoL nrefReq .tested ∧ ¬ W2o nrefoL nrefReq .tested :=
  ⟨cell_NREFO_W2, cell_NREFO_W2o⟩

/-! ## Mutant kills (amendment §5): each mutant against its killing control -/

/-- M-C1: `[krefE]` admitted at `proven`, while `krefReq` is false (C1 fails). -/
theorem kill_MC1 : MC1 (toDs [krefE]) krefReq .proven ∧ ¬ krefReq.Holds :=
  ⟨⟨krefE.toD, ⟨by simp [toDs], ⟨rfl, rfl, by decide +kernel⟩,
      (Assurance.Requirement.supports_iff _ _).1 (by decide +kernel), by decide +kernel⟩,
    ref0_iff.2 (by decide +kernel), wr_iff.2 (by decide +kernel)⟩, required_false.2.1⟩

/-- M-C2/C4: K1 and KSUP admitted. -/
theorem kill_MC2 : MC2 (toDs [k1e]) k1r .tested ∧ MC2 (toDs [ksupE, ksupF]) ksupReq .proven :=
  ⟨⟨k1e.toD, ⟨by simp [toDs], trivial,
      (Assurance.Requirement.supports_iff _ _).1 (by decide +kernel), by decide +kernel⟩,
    ref0_iff.2 (by decide +kernel), wr_iff.2 (by decide +kernel)⟩,
   ⟨ksupF.toD, ⟨by simp [toDs], trivial,
      (Assurance.Requirement.supports_iff _ _).1 (by decide +kernel), by decide +kernel⟩,
    ref0_iff.2 (by decide +kernel), wr_iff.2 (by decide +kernel)⟩⟩

/-- M-C3: N-ILL admitted, while W1 refuses it. -/
theorem kill_MC3 : MC3 nillL kconvReq .tested ∧ ¬ W1 nillL kconvReq .tested :=
  ⟨⟨kconvE.toD, wit_of (by simp [nillL, toDs]) rfl rfl (by decide +kernel),
    ref0_iff.2 (by decide +kernel)⟩, cell_NILL_W1⟩

/-- M-env: N-ENV admitted, while W0 refuses it. -/
theorem kill_Menv : Menv nenvL nenvReq .tested ∧ ¬ W0 nenvL nenvReq .tested :=
  ⟨⟨nenvE.toD, ⟨by simp [nenvL, toDs], ⟨.inr rfl, .inr rfl, by decide +kernel⟩,
      (Assurance.Requirement.supports_iff _ _).1 (by decide +kernel), by decide +kernel⟩,
    ref0_iff.2 (by decide +kernel), wr_iff.2 (by decide +kernel)⟩, cell_NENV_W0⟩

/-- M-B1: KREF admitted. -/
theorem kill_MB1 : MB1 krefL krefReq .tested ∧ ¬ W1 krefL krefReq .tested :=
  ⟨⟨krefE.toD, wit_of (by simp [krefL, toDs]) rfl rfl (by decide +kernel),
    wr_iff.2 (by decide +kernel)⟩, cell_KREF_W1⟩

/-- M-B2: KREF admitted (the refutation's range is narrower than the ask's). -/
theorem kill_MB2 : MB2 krefL krefReq .tested ∧ ¬ W2 krefL krefReq .tested :=
  ⟨⟨krefE.toD, wit_of (by simp [krefL, toDs]) rfl rfl (by decide +kernel),
    by
      intro d hd hst h
      simp only [krefL] at hd
      split_mem hd
      · exact absurd hst (by decide +kernel)
      · exact absurd h.2 (by decide +kernel),
    wr_iff.2 (by decide +kernel)⟩, cell_KREF_W2⟩

/-- W2k: N-LBL admitted (the label differs, the convention function does not). -/
theorem kill_W2k : W2k nlblL krefReq .tested ∧ ¬ W2o nlblL krefReq .tested :=
  ⟨⟨krefE.toD, wit_of (by simp [nlblL, toDs]) rfl rfl (by decide +kernel),
    by
      intro d hd hst h
      simp only [nlblL] at hd
      split_mem hd
      · exact absurd hst (by decide +kernel)
      · exact absurd h.convName (by decide +kernel),
    wr_iff.2 (by decide +kernel)⟩, cell_NLBL_W2o⟩

/-- M-B+: W2o with range inclusion is W2; N-REFO admitted (`strict_W2o_W2` restated). -/
theorem kill_MBplus : W2 nrefoL nrefReq .tested ∧ ¬ W2o nrefoL nrefReq .tested :=
  strict_W2o_W2

/-- M-overlap: N-REFN refused, while W2o admits it. -/
theorem kill_Moverlap : ¬ Moverlap nrefnL nrefReq .tested ∧ W2o nrefnL nrefReq .tested :=
  ⟨fun ⟨_, _, hR, _⟩ => hR krefR.toD (by simp [nrefnL, toDs]) rfl
    ⟨rfl, rfl, rfl, rfl, by decide +kernel⟩, cell_NREFN_W2o⟩

/-- M-envrow: N-REFENV admitted (the refutation's environment is not allowed). -/
theorem kill_Menvrow : Menvrow nrefenvL nrefenvReq .tested ∧ ¬ W2 nrefenvL nrefenvReq .tested :=
  ⟨⟨krefE.toD, wit_of (by simp [nrefenvL, toDs]) rfl rfl (by decide +kernel),
    by
      intro d hd hst h
      simp only [nrefenvL] at hd
      split_mem hd
      · exact absurd hst (by decide +kernel)
      · exact absurd h.key (by decide +kernel),
    wr_iff.2 (by decide +kernel)⟩, cell_NREFENV_W2⟩

/-- M-A1: E6 refused, while W1 admits it (`W1_restored_eq_W0`). -/
theorem kill_MA1 : ¬ MA1 e6L e6Req .tested ∧ W1 e6L e6Req .tested :=
  ⟨fun h => cell_E6_W0 ((W1_restored_eq_W0 _ _ _).1 h), cell_E6_W1⟩

/-- M-A2: E6 refused, while W2 admits it. -/
theorem kill_MA2 : ¬ MA2 e6L e6Req .tested ∧ W2 e6L e6Req .tested :=
  ⟨fun ⟨e, hw, hd, _, hwr⟩ => not_def0_of_each (by
      intro e he
      simp only [e6L] at he
      split_mem he <;> exact .inl (by decide +kernel)) ⟨e, hw, hd, hwr⟩, cell_E6_W2⟩

/-- M-A3: E6 refused, while W2o admits it. -/
theorem kill_MA3 : ¬ MA3 e6L e6Req .tested ∧ W2o e6L e6Req .tested :=
  ⟨fun ⟨e, hw, hd, _, hwr⟩ => not_def0_of_each (by
      intro e he
      simp only [e6L] at he
      split_mem he <;> exact .inl (by decide +kernel)) ⟨e, hw, hd, hwr⟩, cell_E6_W2o⟩

/-- M-D: N-NAR(i) refused, while W0 admits it. -/
theorem kill_MD : ¬ MD nnar1L narReq .proven ∧ W0 nnar1L narReq .proven := by
  refine ⟨?_, cell_NNAR1_W0⟩
  rintro ⟨e, hw, hrange, -, -⟩
  have he := hw.1
  simp only [nnar1L] at he
  split_mem he
  · exact absurd hrange (by decide +kernel)
  · exact absurd hw.2.2.2 (by decide +kernel)

end EvidenceContracts.Weakest
