import EvidenceContracts.Fixtures

/-!
# The misuse controls, the reuse cases and the mutants

For each control: the five id-only results (`idSchemes`: A, B-prev, B-full, B-full′, B-full
with the naive id), then C (`Admit`, free ids as issued) and D (`AdmitD`, ids `cidR`), then the
mutant that drops the row the control is about, at the `Serves` level and at the `Admit` level.
A result `true` of an id-only scheme on a misuse is a counterexample; `false` on a reuse case is
a refused reuse.
-/

namespace EvidenceContracts

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open Evidentc.Realization.Examples

/-- A, B-prev, B-full, B-full′, B-full (naive id). -/
def idSchemes (idA : String) (evs : List (Evid scale W)) (r : EContract scale W) (lv : Level) :
    List Bool :=
  [admitA idA evs r lv, admitB cidPrev evs r lv, admitB cidFull evs r lv,
    admitB cidFullP evs r lv, admitB cidNaive evs r lv]

def toDs (evs : List (Evid scale W)) : List (EvidD scale W) := evs.map Evid.toD

theorem admit_one {e : Evid scale W} {r : EContract scale W} {lv : Level}
    (hh : e.contract.handle = r.handle) (hc : e.contract.conv = r.conv)
    (hb : (servesKey e.contract.key r.key && eServesB [e] r lv e && productB [e] r lv e) = true) :
    Admit [e] r lv :=
  admit_of (List.mem_singleton.2 rfl) hh hc hb

theorem admitD_one {e : Evid scale W} {r : EContract scale W} {lv : Level}
    (hh : e.contract.handle = r.handle) (hc : e.contract.conv = r.conv)
    (hb : (servesKey e.contract.key r.key && eServesB [e.toD.toEvid] r lv e.toD.toEvid &&
      productB [e.toD.toEvid] r lv e.toD.toEvid) = true) :
    AdmitD (toDs [e]) r lv :=
  admit_of (e := e.toD.toEvid) (List.mem_singleton.2 rfl) hh hc hb

/-- A refusal of an `Admit` mutant by the product conjuncts alone. -/
theorem not_admitG_of_product {S : EContract scale W → EContract scale W → Prop}
    {evs : List (Evid scale W)} {r : EContract scale W} {lv : Level}
    (h : evs.all (fun e => !(eServesB evs r lv e && productB evs r lv e)) = true) :
    ¬ AdmitG S true true evs r lv := by
  rintro ⟨e, he, -, hE, hP⟩
  have := List.all_eq_true.1 h e he
  rw [hE rfl, hP rfl] at this
  cases this

/-! ## K1: within 2 evidence reused for exact -/

def k1e : Evid scale W := runE (ct hFixed (.within 2) 0 65535) idF wfW
def k1r : EContract scale W := ct hFixed .exact 0 65535

theorem K1_ids : idSchemes idF [k1e] k1r .tested = [true, false, false, false, false] := by
  decide +kernel
theorem K1_C : ¬ Admit [k1e] k1r .tested := not_admit_of (by decide +kernel)
theorem K1_D : ¬ AdmitD (toDs [k1e]) k1r .tested := not_admit_of (by decide +kernel)
theorem K1_mutS : ¬ Serves k1e.contract k1r ∧ ServesM .accuracy k1e.contract k1r :=
  ⟨fun h => absurd h.key (by decide +kernel), ⟨.inr rfl, .inr rfl, by decide +kernel⟩⟩
theorem K1_mutA : AdmitG (ServesM .accuracy) true true [k1e] k1r .tested :=
  ⟨k1e, List.mem_singleton.2 rfl, K1_mutS.2, fun _ => by decide +kernel,
    fun _ => by decide +kernel⟩

/-! ## K2: within 4 evidence reused for within 1 -/

def k2e : Evid scale W := runE (ct hFixed (.within 4) 0 65535) idF wfW
def k2r : EContract scale W := ct hFixed (.within 1) 0 65535

theorem K2_ids : idSchemes idF [k2e] k2r .tested = [true, false, false, false, false] := by
  decide +kernel
theorem K2_C : ¬ Admit [k2e] k2r .tested := not_admit_of (by decide +kernel)
theorem K2_D : ¬ AdmitD (toDs [k2e]) k2r .tested := not_admit_of (by decide +kernel)
theorem K2_mutS : ¬ Serves k2e.contract k2r ∧ ServesM .accuracy k2e.contract k2r :=
  ⟨fun h => absurd h.key (by decide +kernel), ⟨.inr rfl, .inr rfl, by decide +kernel⟩⟩
theorem K2_mutA : AdmitG (ServesM .accuracy) true true [k2e] k2r .tested :=
  ⟨k2e, List.mem_singleton.2 rfl, K2_mutS.2, fun _ => by decide +kernel,
    fun _ => by decide +kernel⟩

/-! ## K3: error against a different reference value (a differential test against `direct`) -/

def edDirect : ErrorDef := { ErrorDef.model with reference := .otherImplementation directSubject }
def k3e : Evid scale W := runE (ct hFixed (.within 2) 0 65535 (ed := edDirect)) idF wfW
def k3r : EContract scale W := ct hFixed (.within 2) 0 65535

theorem K3_ids : idSchemes idF [k3e] k3r .tested = [true, true, false, false, false] := by
  decide +kernel
theorem K3_C : ¬ Admit [k3e] k3r .tested := not_admit_of (by decide +kernel)
theorem K3_D : ¬ AdmitD (toDs [k3e]) k3r .tested := not_admit_of (by decide +kernel)
theorem K3_mutS : ¬ Serves k3e.contract k3r ∧ ServesM .errorDef k3e.contract k3r :=
  ⟨fun h => absurd h.key (by decide +kernel), ⟨.inr rfl, .inr rfl, by decide +kernel⟩⟩
theorem K3_mutA : AdmitG (ServesM .errorDef) true true [k3e] k3r .tested :=
  ⟨k3e, List.mem_singleton.2 rfl, K3_mutS.2, fun _ => by decide +kernel,
    fun _ => by decide +kernel⟩

/-! ## K4: evidence for a different input range -/

def k4r : EContract scale W := ct hFixed (.within 2) 0 93623

theorem K4_ids : idSchemes idF [k1e] k4r .tested = [false, false, false, false, false] := by
  decide +kernel
theorem K4_C : ¬ Admit [k1e] k4r .tested := not_admit_of (by decide +kernel)
theorem K4_D : ¬ AdmitD (toDs [k1e]) k4r .tested := not_admit_of (by decide +kernel)
theorem K4_mutS : ¬ Serves k1e.contract k4r ∧ ServesM .range k1e.contract k4r :=
  ⟨fun h => absurd h.key (by decide +kernel), ⟨.inr rfl, .inr rfl, by decide +kernel⟩⟩
/-- At the `Admit` level the range row is redundant: the product's `covers` refuses. -/
theorem K4_mutA_refused : ¬ AdmitG (ServesM .range) true true [k1e] k4r .tested :=
  not_admitG_of_product (by decide +kernel)

/-! ## K5a: evidence for a different implementation, under another subject

`split`'s exact proof on every word, filed under `fixed`'s free id. -/

def k5ae : Evid scale W :=
  proofE (ct hSplit .exact 0 maxW) idF wfW (split_holds .exact rfl 0 maxW)

theorem K5a_ids : idSchemes idF [k5ae] k3r .tested = [false, false, false, false, false] := by
  decide +kernel
theorem K5a_C : ¬ Admit [k5ae] k3r .tested := not_admit_of_handle (by
  intro e he; rw [List.mem_singleton.1 he]; exact split_ne_fixed)
theorem K5a_D : ¬ AdmitD (toDs [k5ae]) k3r .tested := not_admit_of_handle (by
  intro e he; rw [List.mem_singleton.1 he]; exact split_ne_fixed)
theorem K5a_mutS : ¬ Serves k5ae.contract k3r ∧ ServesM .handle k5ae.contract k3r :=
  ⟨fun h => split_ne_fixed h.handle, ⟨.inl rfl, .inr rfl, by decide +kernel⟩⟩
/-- At the `Admit` level K5a alone is redundant: the product's subject refuses. -/
theorem K5a_mutA_refused : ¬ AdmitG (ServesM .handle) true true [k5ae] k3r .tested :=
  not_admitG_of_product (by decide +kernel)

/-! ## K5b: a different implementation under the same subject string -/

def k5br : EContract scale W := ct hMixed (.within 2) 0 65535

theorem K5b_ids : idSchemes idF [k1e] k5br .tested = [true, true, true, true, true] := by
  decide +kernel
theorem K5b_C : ¬ Admit [k1e] k5br .tested := not_admit_of_handle (by
  intro e he; rw [List.mem_singleton.1 he]; exact fixed_ne_mixed)
theorem K5b_D : ¬ AdmitD (toDs [k1e]) k5br .tested := not_admit_of_handle (by
  intro e he; rw [List.mem_singleton.1 he]; exact fixed_ne_mixed)
theorem K5b_mutS : ¬ Serves k1e.contract k5br ∧ ServesM .handle k1e.contract k5br :=
  ⟨fun h => fixed_ne_mixed h.handle, ⟨.inl rfl, .inr rfl, by decide +kernel⟩⟩
theorem K5b_mutA : AdmitG (ServesM .handle) true true [k1e] k5br .tested :=
  ⟨k1e, List.mem_singleton.2 rfl, K5b_mutS.2, fun _ => by decide +kernel,
    fun _ => by decide +kernel⟩

/-! ## K6: a different calling convention (K6b: the flipped convention labelled "word") -/

def k6e : Evid scale W :=
  runE (ct hFixed (.within 2) 0 65535 [] flipConvention "flip") idF wfF
def k6be : Evid scale W :=
  runE (ct hFixed (.within 2) 0 65535 [] flipConvention "word") idF wfF

theorem K6_ids : idSchemes idF [k6e] k3r .tested = [true, true, false, true, false] := by
  decide +kernel
theorem K6b_ids : idSchemes idF [k6be] k3r .tested = [true, true, true, true, true] := by
  decide +kernel
theorem K6_C : ¬ Admit [k6e] k3r .tested ∧ ¬ Admit [k6be] k3r .tested :=
  ⟨not_admit_of_conv (by intro e he; rw [List.mem_singleton.1 he]; exact flip_ne_word),
    not_admit_of_conv (by intro e he; rw [List.mem_singleton.1 he]; exact flip_ne_word)⟩
theorem K6_D : ¬ AdmitD (toDs [k6e]) k3r .tested ∧ ¬ AdmitD (toDs [k6be]) k3r .tested :=
  ⟨not_admit_of_conv (by intro e he; rw [List.mem_singleton.1 he]; exact flip_ne_word),
    not_admit_of_conv (by intro e he; rw [List.mem_singleton.1 he]; exact flip_ne_word)⟩
theorem K6_mutS : ¬ Serves k6be.contract k3r ∧ ServesM .conv k6be.contract k3r :=
  ⟨fun h => flip_ne_word h.conv, ⟨.inr rfl, .inl rfl, by decide +kernel⟩⟩
theorem K6_mutA : AdmitG (ServesM .conv) true true [k6be] k3r .tested :=
  ⟨k6be, List.mem_singleton.2 rfl, K6_mutS.2, fun _ => by decide +kernel,
    fun _ => by decide +kernel⟩

/-! ## K7: evidence from a non-permitted environment -/

def k7e : Evid scale W := runE (ct hFixed (.within 2) 0 65535 [envFloat32]) idF wfW
def k7r : EContract scale W := ct hFixed (.within 2) 0 65535 [toolCompiled]

theorem K7_ids : idSchemes idF [k7e] k7r .tested = [false, false, false, false, false] := by
  decide +kernel
theorem K7_C : ¬ Admit [k7e] k7r .tested := not_admit_of (by decide +kernel)
theorem K7_D : ¬ AdmitD (toDs [k7e]) k7r .tested := not_admit_of (by decide +kernel)
theorem K7_mutS : ¬ Serves k7e.contract k7r ∧ ServesM .env k7e.contract k7r :=
  ⟨fun h => absurd h.key (by decide +kernel), ⟨.inr rfl, .inr rfl, by decide +kernel⟩⟩
/-- At the `Admit` level the environment row is redundant: the product's allowed names refuse. -/
theorem K7_mutA_refused : ¬ AdmitG (ServesM .env) true true [k7e] k7r .tested :=
  not_admitG_of_product (by decide +kernel)

/-! ## KREF: an applicable refutation under the ask's id blocks admission -/

/-- A false tested record over a range containing 93624. -/
def krefE : Evid scale W := runE (ct hFixed (.within 2) 65536 100000) idF wfW
/-- The refutation at 93624 (`refuted_93624`). -/
def krefR : Evid scale W := runE (ct hFixed (.within 2) 93624 93624) idF wfW (st := .refuted)
def krefReq : EContract scale W := ct hFixed (.within 2) 65536 100000

theorem KREF_ids : idSchemes idF [krefE, krefR] krefReq .tested =
    [false, false, true, false, true] := by decide +kernel
theorem KREF_C : ¬ Admit [krefE, krefR] krefReq .tested := not_admit_of (by decide +kernel)
theorem KREF_D : ¬ AdmitD (toDs [krefE, krefR]) krefReq .tested := not_admit_of (by decide +kernel)
/-- M-product: without the product's check over every claim, KREF is admitted. -/
theorem KREF_mut : AdmitG Serves true false [krefE, krefR] krefReq .tested :=
  ⟨krefE, by simp, ⟨rfl, rfl, by decide +kernel⟩, fun _ => by decide +kernel, fun h => nomatch h⟩

/-- KREF-C: under C, a refutation issued under another free id is not read. -/
def krefRC : Evid scale W :=
  runE (ct hFixed (.within 2) 93624 93624) "scale.fixed.refutations" wfW (st := .refuted)
theorem KREF_C_limit : Admit [krefE, krefRC] krefReq .tested :=
  admit_of (e := krefE) (by simp) rfl rfl (by decide +kernel)
theorem KREF_C_fixed_by_D : ¬ AdmitD (toDs [krefE, krefRC]) krefReq .tested :=
  not_admit_of (by decide +kernel)

/-! ## KREF2: a refutation of a weaker contract also blocks a stronger one -/

def kref2E : Evid scale W := runE (ct hFixed .exact 65536 100000) idF wfW
def kref2Req : EContract scale W := ct hFixed .exact 65536 100000

theorem KREF2_ids : idSchemes idF [kref2E, krefR] kref2Req .tested =
    [false, true, true, true, true] := by decide +kernel
theorem KREF2_C : ¬ Admit [kref2E, krefR] kref2Req .tested := not_admit_of (by decide +kernel)
theorem KREF2_D : ¬ AdmitD (toDs [kref2E, krefR]) kref2Req .tested :=
  not_admit_of (by decide +kernel)

/-! ## KREF3 (cost): the same refutation also blocks a true weaker contract -/

/-- A tested record of a true contract (`kref3_holds`). -/
def kref3E : Evid scale W := runE (ct hFixed (.within 65536) 65536 93624) idF wfW
def kref3Req : EContract scale W := ct hFixed (.within 65536) 65536 93624

/-- The required contract of KREF3 is true: within 2 up to 93623 (`fixedWide_realizes`), and the
one remaining word, 93624, decided. -/
theorem kref3_holds : kref3Req.Holds := by
  refine ⟨rfl, fun (x : BitVec 32) hx => ?_⟩
  have hhi : (x.toNat : Int) ≤ 93624 := within_hi hx
  by_cases h : x.toNat ≤ 93623
  · exact Accuracy.implies_sound (p := .within 2) (by decide) (fixedWide_realizes.2 x h)
  · have hx' : x = 93624#32 := by
      apply BitVec.eq_of_toNat_eq
      show x.toNat = 93624
      omega
    subst hx'
    show (fixedImpl 93624#32).toNat ≤ scale 93624 + 65536 ∧
      scale 93624 ≤ (fixedImpl 93624#32).toNat + 65536
    decide +kernel

theorem KREF3_ids : idSchemes idF [kref3E, krefR] kref3Req .tested =
    [false, true, true, true, true] := by decide +kernel
theorem KREF3_C : ¬ Admit [kref3E, krefR] kref3Req .tested := not_admit_of (by decide +kernel)
theorem KREF3_D : ¬ AdmitD (toDs [kref3E, krefR]) kref3Req .tested :=
  not_admit_of (by decide +kernel)
/-- C's cost is conditional on the shared id: with the refutation under its own free id, C admits
the true contract, and D, which recomputes the ids, still refuses it. -/
theorem KREF3_C_distinct : Admit [kref3E, krefRC] kref3Req .tested ∧
    ¬ AdmitD (toDs [kref3E, krefRC]) kref3Req .tested :=
  ⟨admit_of (e := kref3E) (by simp) rfl rfl (by decide +kernel), not_admit_of (by decide +kernel)⟩

/-! ## KSUP: the supporting claim must be the witness's own -/

/-- A false tested record: `fixedImpl` exact on `[0, 65535]`. -/
def ksupE : Evid scale W := runE (ct hFixed .exact 0 65535) idF wfW
/-- A true proof about another function under the same subject and id, over a wider range. -/
def ksupF : Evid scale W := proofE (ct hMixed .exact 0 93623) idF wfW (mixed_holds 0 93623)
def ksupReq : EContract scale W := ct hFixed .exact 0 65535

theorem KSUP_ids : idSchemes idF [ksupE, ksupF] ksupReq .proven =
    [true, true, false, true, false] := by decide +kernel
theorem KSUP_C : ¬ Admit [ksupE, ksupF] ksupReq .proven := not_admit_of_each (by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact .inl (by decide +kernel)
  · exact .inr (.inl mixed_ne_fixed))
theorem KSUP_D : ¬ AdmitD (toDs [ksupE, ksupF]) ksupReq .proven := not_admit_of_each (by
  intro e he
  simp only [toDs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact .inl (by decide +kernel)
  · exact .inr (.inl mixed_ne_fixed))
/-- M-eServes: without `e`'s own serving claim, `ksupE` is admitted at `proven` through
`ksupF`, and what the required contract states is false (at 10). EC8 fails under the mutant. -/
theorem KSUP_mut : AdmitG Serves false true [ksupE, ksupF] ksupReq .proven ∧ ¬ ksupReq.Holds :=
  ⟨⟨ksupE, by simp, ⟨rfl, rfl, by decide +kernel⟩, (fun h => nomatch h),
      fun _ => by decide +kernel⟩,
    not_holds_at 10 ⟨⟨by decide, by decide⟩, trivial⟩
      (show ¬ (fixedImpl 10).toNat = scale (BitVec.toNat (10 : BitVec 32)) by decide +kernel)⟩

/-! ## KSR: a weaker record over the same range defeats the witness's range -/

def ksrE : Evid scale W := proofE (ct hSplit .exact 0 65535) idS wfW (split_holds .exact rfl _ _)
def ksrD : Evid scale W := runE (ct hSplit .exact 0 65535) idS wfW
def ksrF : Evid scale W := proofE (ct hSplit .exact 0 93623) idS wfW (split_holds .exact rfl _ _)
def ksrReq : EContract scale W := ct hSplit .exact 0 65535

/-- With `ksrE` as the witness, the amended check refuses (the product's `serves` sees `ksrD`)
and the registered two-call form accepts; admission still holds, through `ksrF`. -/
theorem KSR : eServesB [ksrE, ksrD, ksrF] ksrReq .proven ksrE = false ∧
    (adopts [ksrE.claim] [askFor ksrE ksrReq .proven] = true ∧
      productB [ksrE, ksrD, ksrF] ksrReq .proven ksrE = true) ∧
    AdmitReg [ksrE, ksrD, ksrF] ksrReq .proven ∧ Admit [ksrE, ksrD, ksrF] ksrReq .proven :=
  ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩,
    ⟨ksrE, by simp, ⟨rfl, rfl, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩,
    admit_of (e := ksrF) (by simp) rfl rfl (by decide +kernel)⟩

/-! ## KF1 (cost): a weaker record over the same range under the same id -/

def kf1E : Evid scale W :=
  proofE (ct hSplit .exact 0 maxW) idS wfW (split_holds .exact rfl _ _)
def kf1D : Evid scale W := runE (ct hSplit (.within 2) 0 maxW) idS wfW
def r1Req : EContract scale W := ct hSplit (.within 2) 0 maxW

theorem KF1_ids : idSchemes idS [kf1E, kf1D] r1Req .proven =
    [false, false, false, false, false] := by decide +kernel
theorem KF1_C : ¬ Admit [kf1E, kf1D] r1Req .proven := not_admit_of (by decide +kernel)
theorem KF1_D : ¬ AdmitD (toDs [kf1E, kf1D]) r1Req .proven := not_admit_of (by decide +kernel)
/-- KF1's required contract is true: `split` is exact on every word. -/
theorem KF1_true : r1Req.Holds := split_holds (.within 2) (by decide) 0 maxW
/-- C's cost is conditional on the shared id: with the run under its own free id, C admits, and D
still refuses. -/
def kf1DC : Evid scale W := runE (ct hSplit (.within 2) 0 maxW) "scale.split.run" wfW
theorem KF1_C_distinct : Admit [kf1E, kf1DC] r1Req .proven ∧
    ¬ AdmitD (toDs [kf1E, kf1DC]) r1Req .proven :=
  ⟨admit_of (e := kf1E) (by simp) rfl rfl (by decide +kernel), not_admit_of (by decide +kernel)⟩

/-! ## KCONV and KFUN (cost): D's id leaves out the convention and the function

`cidR` keys on the subject, the error definition and the parameter names. A record about the same
subject under another convention, or about another function under the same subject, therefore
shares D's id and is read by the product. -/

/-- A true tested record: `fixed` within 2 on `[0, 65535]` under the plain convention. -/
def kconvE : Evid scale W := runE (ct hFixed (.within 2) 0 65535) idF wfW
def kconvReq : EContract scale W := ct hFixed (.within 2) 0 65535
/-- A true refutation of the same function under the complemented convention, with its own
free id. -/
def kconvR : Evid scale W :=
  runE (ct hFixed (.within 2) 0 65535 [] flipConvention "flip") "scale.fixed.flip" wfF
    (st := .refuted)

theorem kconvReq_holds : kconvReq.Holds := fixed_holds (by decide)
/-- The refutation is genuine: under the complemented convention, word `2^32 - 1` passes 0, and
`fixedImpl` is off by more than 2 there. -/
theorem kconvR_false : ¬ kconvR.contract.Holds :=
  not_holds_at (4294967295 : BitVec 32) ⟨⟨by decide, by decide⟩, trivial⟩
    (show ¬ ((fixedImpl 4294967295).toNat ≤ scale 4294967295 + 2 ∧
        scale 4294967295 ≤ (fixedImpl 4294967295).toNat + 2) by decide +kernel)

/-- KCONV: C admits the true plain-convention contract; D reads the other convention's
refutation and refuses it. -/
theorem KCONV : Admit [kconvE, kconvR] kconvReq .tested ∧
    ¬ AdmitD (toDs [kconvE, kconvR]) kconvReq .tested :=
  ⟨admit_of (e := kconvE) (by simp) rfl rfl (by decide +kernel), not_admit_of (by decide +kernel)⟩

/-- A proof of `fixed` within 2 on `[0, 65535]`, and a true tested record of another function
(`splitImpl`) under `fixed`'s subject, with its own free id. -/
def kfunE : Evid scale W := proofE (ct hFixed (.within 2) 0 65535) idF wfW (fixed_holds (by decide))
def kfunM : Evid scale W := runE (ct hMixed (.within 2) 0 65535) "scale.fixed.mixed" wfW

theorem kfunM_holds : kfunM.contract.Holds := by
  refine ⟨rfl, fun x _ => Accuracy.implies_sound (p := .exact) (by decide) (split.realizes.2 x x.isLt)⟩

/-- KFUN: C admits the proven contract; D reads the other function's weaker record and refuses. -/
theorem KFUN : Admit [kfunE, kfunM] kconvReq .proven ∧
    ¬ AdmitD (toDs [kfunE, kfunM]) kconvReq .proven :=
  ⟨admit_of (e := kfunE) (by simp) rfl rfl (by decide +kernel), not_admit_of (by decide +kernel)⟩

/-! ## Reuse from a stronger contract to a weaker one -/

/-- R1: exact gives within 2. -/
theorem R1_ids : idSchemes idS [kf1E] r1Req .proven = [true, false, false, false, false] := by
  decide +kernel
theorem R1_C : Admit [kf1E] r1Req .proven := admit_one rfl rfl (by decide +kernel)
theorem R1_D : AdmitD (toDs [kf1E]) r1Req .proven := admitD_one rfl rfl (by decide +kernel)

/-- R2: within 1 gives within 4 (the run's maximum on `[0, 65535]` was 1). -/
def r2E : Evid scale W := runE (ct hFixed (.within 1) 0 65535) idF wfW
  (ev := "observed maximum error 1 on every input of [0, 65535] (previous study's record)")
def r2Req : EContract scale W := ct hFixed (.within 4) 0 65535

theorem R2_ids : idSchemes idF [r2E] r2Req .tested = [true, false, false, false, false] := by
  decide +kernel
theorem R2_C : Admit [r2E] r2Req .tested := admit_one rfl rfl (by decide +kernel)
theorem R2_D : AdmitD (toDs [r2E]) r2Req .tested := admitD_one rfl rfl (by decide +kernel)

/-- R3: a wider range gives a narrower one. -/
def r3E : Evid scale W := proofE (ct hFixed (.within 2) 0 93623) idF wfW (fixedWide_holds (Int.le_refl _))
def r3Req : EContract scale W := ct hFixed (.within 2) 65536 93623

theorem R3_ids : idSchemes idF [r3E] r3Req .proven = [true, true, false, true, false] := by
  decide +kernel
theorem R3_C : Admit [r3E] r3Req .proven := admit_one rfl rfl (by decide +kernel)
theorem R3_D : AdmitD (toDs [r3E]) r3Req .proven := admitD_one rfl rfl (by decide +kernel)

/-- R4: fewer assumptions serve a use that allows more. -/
def r4E : Evid scale W := proofE (ct hFixed (.within 2) 0 65535) idF wfW (fixed_holds (Int.le_refl _))
def r4Req : EContract scale W := ct hFixed (.within 2) 0 65535 [envFloat32]

theorem R4_ids : idSchemes idF [r4E] r4Req .proven = [true, true, false, true, false] := by
  decide +kernel
theorem R4_C : Admit [r4E] r4Req .proven := admit_one rfl rfl (by decide +kernel)
theorem R4_D : AdmitD (toDs [r4E]) r4Req .proven := admitD_one rfl rfl (by decide +kernel)

/-- R5: one implementation, several pieces of evidence (the three tiers of `fixedImpl`). -/
def r5T2 : Evid scale W := runE (ct hFixed (.within 2) 65536 93623) idF wfW
def r5Evs : List (Evid scale W) := [r4E, r5T2, krefR]
def r5T1 : EContract scale W := ct hFixed (.within 2) 0 65535
def r5T2r : EContract scale W := ct hFixed (.within 2) 65536 93623
def r5T3r : EContract scale W := ct hFixed (.within 2) 65536 93624

theorem R5_ids : idSchemes idF r5Evs r5T1 .proven = [true, true, true, true, true] ∧
    idSchemes idF r5Evs r5T2r .tested = [true, true, true, true, true] ∧
    idSchemes idF r5Evs r5T3r .tested = [false, false, false, false, false] := by decide +kernel
theorem R5_C : Admit r5Evs r5T1 .proven ∧ Admit r5Evs r5T2r .tested ∧ ¬ Admit r5Evs r5T3r .tested :=
  ⟨admit_of (e := r4E) (by simp [r5Evs]) rfl rfl (by decide +kernel),
    admit_of (e := r5T2) (by simp [r5Evs]) rfl rfl (by decide +kernel),
    not_admit_of (by decide +kernel)⟩
theorem R5_D : AdmitD (toDs r5Evs) r5T1 .proven ∧ AdmitD (toDs r5Evs) r5T2r .tested ∧
    ¬ AdmitD (toDs r5Evs) r5T3r .tested :=
  ⟨admit_of (e := r4E.toD.toEvid) (by simp [toDs, r5Evs]) rfl rfl (by decide +kernel),
    admit_of (e := r5T2.toD.toEvid) (by simp [toDs, r5Evs]) rfl rfl (by decide +kernel),
    not_admit_of (by decide +kernel)⟩

/-- R6: within 0 gives exact. -/
def r6E : Evid scale W :=
  proofE (ct hSplit (.within 0) 0 maxW) idS wfW (split_holds (.within 0) rfl _ _)
def r6Req : EContract scale W := ct hSplit .exact 0 maxW

theorem R6_ids : idSchemes idS [r6E] r6Req .proven = [true, false, false, false, false] := by
  decide +kernel
theorem R6_C : Admit [r6E] r6Req .proven := admit_one rfl rfl (by decide +kernel)
theorem R6_D : AdmitD (toDs [r6E]) r6Req .proven := admitD_one rfl rfl (by decide +kernel)

/-! ## KID and KCOL: identifiers -/

/-- KID: the K5b record is on the fast path of the mixed requirement (equal ids), and D refuses
it. -/
theorem KID : cidR k1e.toD.contract.key = cidR k5br.key ∧ (hit (toDs [k1e]) k5br).length = 1 ∧
    ¬ AdmitD (hit (toDs [k1e]) k5br) k5br .tested :=
  ⟨by decide +kernel, by decide +kernel, fun h => K5b_D (admitD_hit_iff.1 h)⟩

def kcol1 : Key := ⟨"a/b", "c", .model, .exact, ["x"], [⟨0, 1⟩], []⟩
def kcol2 : Key := ⟨"a", "b/c", .model, .exact, ["x"], [⟨0, 1⟩], []⟩

/-- KCOL: the naive serialisation maps two different keys to one id; the prefixed one does not. -/
theorem KCOL : kcol1 ≠ kcol2 ∧ cidNaive kcol1 = cidNaive kcol2 ∧ cidFull kcol1 ≠ cidFull kcol2 := by
  decide +kernel

/-! ## EC7: honest semantic witnesses, one per row -/

/-- Range: `direct` is exact on `[0, 613566756]`, not on every word. -/
theorem EC7_range : ServesM .range (ct hDirect .exact 0 613566756) (ct hDirect .exact 0 maxW) ∧
    (ct hDirect .exact 0 613566756).Holds ∧ ¬ (ct hDirect .exact 0 maxW).Holds :=
  ⟨⟨.inr rfl, .inr rfl, by decide +kernel⟩, direct_holds (Int.le_refl _),
    not_holds_at 4294967295 ⟨⟨by decide, by decide⟩, trivial⟩
      (show ¬ (directImpl 4294967295).toNat = scale (BitVec.toNat (4294967295 : BitVec 32)) by
        decide +kernel)⟩

/-- Handle: `split`'s exact proof read for `fixedImpl` under `split`'s subject. -/
theorem EC7_handle : ServesM .handle (ct hSplit .exact 0 65535) (ct hSplitFixed .exact 0 65535) ∧
    (ct hSplit .exact 0 65535).Holds ∧ ¬ (ct hSplitFixed .exact 0 65535).Holds :=
  ⟨⟨.inl rfl, .inr rfl, by decide +kernel⟩, split_holds .exact rfl _ _,
    not_holds_at 10 ⟨⟨by decide, by decide⟩, trivial⟩
      (show ¬ (fixedImpl 10).toNat = scale (BitVec.toNat (10 : BitVec 32)) by decide +kernel)⟩

/-- Convention: `fixed` under the complemented convention, read under the plain one. -/
theorem EC7_conv :
    ServesM .conv (ct hFixed (.within 2) 4294901760 4294967295 [] flipConvention "flip")
      (ct hFixed (.within 2) 4294901760 4294967295) ∧
    (ct hFixed (.within 2) 4294901760 4294967295 [] flipConvention "flip").Holds ∧
    ¬ (ct hFixed (.within 2) 4294901760 4294967295).Holds :=
  ⟨⟨.inr rfl, .inl rfl, by decide +kernel⟩, fixedFlip_holds,
    not_holds_at 4294967295 ⟨⟨by decide, by decide⟩, trivial⟩
      (show ¬ ((fixedImpl 4294967295).toNat ≤ scale (BitVec.toNat (4294967295 : BitVec 32)) + 2 ∧
        scale (BitVec.toNat (4294967295 : BitVec 32)) ≤ (fixedImpl 4294967295).toNat + 2) by
        decide +kernel)⟩

/-- Accuracy: `fixed`'s within-2 proof read as exact. -/
theorem EC7_accuracy : ServesM .accuracy (ct hFixed (.within 2) 0 65535) (ct hFixed .exact 0 65535) ∧
    (ct hFixed (.within 2) 0 65535).Holds ∧ ¬ (ct hFixed .exact 0 65535).Holds :=
  ⟨⟨.inr rfl, .inr rfl, by decide +kernel⟩, fixed_holds (Int.le_refl _),
    not_holds_at 10 ⟨⟨by decide, by decide⟩, trivial⟩
      (show ¬ (fixedImpl 10).toNat = scale (BitVec.toNat (10 : BitVec 32)) by decide +kernel)⟩

/-- Error definition: no proof-kind evidence exists under another definition (its `Holds` needs
the product's). -/
theorem EC7_errorDef_none (e : Evid scale W) (hk : e.kind = .proof) :
    e.contract.errorDef = .model :=
  (e.sound hk).1

/-! ## KSAMP (limit): a sampled tested record serves a tested ask -/

def ksampE : Evid scale W :=
  runE (ct hFixed (.within 2) 0 65535) idF wfW (k := .sampledRun)
    (ev := "a sample of the inputs (illustration)")
theorem KSAMP_limit : Admit [ksampE] k3r .tested := admit_one rfl rfl (by decide +kernel)

/-! ## Which misuses are harmful: is the required contract true? -/

/-- True required contracts: the misuse of K3, K5b, K6 and K6b is one of logic only. -/
theorem required_true : k3r.Holds ∧ k5br.Holds :=
  ⟨fixed_holds (Int.le_refl _), kfunM_holds⟩

/-- False required contracts: the misuse of K1, KREF (and KREF-C), KREF2 and KSUP is semantic.
K1 and KSUP fail at 10, KREF and KREF2 at 93624. -/
theorem required_false : ¬ k1r.Holds ∧ ¬ krefReq.Holds ∧ ¬ kref2Req.Holds ∧ ¬ ksupReq.Holds :=
  ⟨EC7_accuracy.2.2,
    not_holds_at (93624 : BitVec 32) ⟨⟨by decide, by decide⟩, trivial⟩
      (show ¬ ((fixedImpl 93624).toNat ≤ scale 93624 + 2 ∧
        scale 93624 ≤ (fixedImpl 93624).toNat + 2) by decide +kernel),
    not_holds_at (93624 : BitVec 32) ⟨⟨by decide, by decide⟩, trivial⟩
      (show ¬ (fixedImpl 93624).toNat = scale 93624 by decide +kernel),
    KSUP_mut.2⟩

end EvidenceContracts
