import Weakest.Table

/-!
# The properties, per rule, and the structural theorems

Pre-registration: `PREREG-WEAKEST.md` §3, as amended by `PREREG-WEAKEST-AMEND.md` §2 and §4 and its
re-review response. Each property is a predicate over a generic rule, stated over all inputs, so
that one theorem covers each (rule, property) pair and `strongA_incompatible_Bplus` is one theorem.
A predicted failure is a theorem `<P>_<rule>_fails`, the negation of the property, proved by a
control.
-/

namespace EvidenceContracts.Weakest

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open Evidentc.Realization.Examples

variable {α : Type} {m : α → Nat} {I : Interface α}

/-! ## The properties -/

/-- **A**, monotonicity under valid evidence, with the added record anywhere in the list. -/
def PA (R : Rule m I) : Prop :=
  ∀ (evs evs' : List (EvidD m I)) (r : EContract m I) (lv : Level) (d : EvidD m I),
    evs'.Perm (d :: evs) → d.claim.status ≠ .refuted →
    Assurance.Domain.wellFormedOpt d.claim.domain = true → R evs r lv → R evs' r lv

/-- **sA**, the stronger A, rule-free: the added record is not refuted or is the refutation of a
contract `r` does not imply. -/
def PsA (R : Rule m I) : Prop :=
  ∀ (evs evs' : List (EvidD m I)) (r : EContract m I) (lv : Level) (d : EvidD m I),
    evs'.Perm (d :: evs) → (d.claim.status ≠ .refuted ∨ ¬ ServesM .env r d.contract) →
    Assurance.Domain.wellFormedOpt d.claim.domain = true → R evs r lv → R evs' r lv

/-- **B**, refutation soundness. -/
def PB (R : Rule m I) : Prop :=
  ∀ (evs evs' : List (EvidD m I)) (r : EContract m I) (lv : Level) (d : EvidD m I),
    evs'.Perm (d :: evs) → d.claim.status = .refuted → ServesM .env r d.contract → ¬ R evs' r lv

/-- **B+**, overlap caution. -/
def PBplus (R : Rule m I) : Prop :=
  ∀ (evs evs' : List (EvidD m I)) (r : EContract m I) (lv : Level) (d : EvidD m I),
    evs'.Perm (d :: evs) → d.claim.status = .refuted → ImplO r d → ¬ R evs' r lv

/-- **C1**: admission at `proven` gives what the required contract states. -/
def PC1 (R : Rule m I) : Prop := ∀ evs r, R evs r .proven → r.Holds

/-- **C2**: no admission without a witness that serves, reaches the level and carries only
allowed names. -/
def PC2 (R : Rule m I) : Prop :=
  ∀ evs r lv, R evs r lv → ∃ e ∈ evs, Serves e.contract r ∧ lv.toStatus ≤ e.claim.status ∧
    ∀ a ∈ e.claim.carried, a ∈ r.env

/-- **C3**: an ill-formed asked range, or a record read under D's id over an ill-formed range,
refuses. -/
def PC3 (R : Rule m I) : Prop :=
  (∀ evs r lv, Assurance.Domain.wellFormedOpt (some (rangeOf r.params r.range)) = false →
    ¬ R evs r lv) ∧
  (∀ evs r lv (d : EvidD m I), d ∈ evs → d.claim.id = cidR r.key →
    d.claim.subject = some r.handle.subject →
    Assurance.Domain.wellFormedOpt d.claim.domain = false → ¬ R evs r lv)

/-- **D**, conservativity. -/
def PD (R : Rule m I) : Prop := ∀ evs r lv, W0 evs r lv → R evs r lv

/-- **E**, single-record agreement. -/
def PE (R : Rule m I) : Prop := ∀ (d : EvidD m I) r lv, R [d] r lv ↔ W0 [d] r lv

/-- **C4**: every P0 misuse control refused under D stays refused. -/
def C4 (R : Rule scale W) : Prop :=
  ¬ R (toDs [k1e]) k1r .tested ∧ ¬ R (toDs [k2e]) k2r .tested ∧ ¬ R (toDs [k3e]) k3r .tested ∧
  ¬ R (toDs [k1e]) k4r .tested ∧ ¬ R (toDs [k5ae]) k3r .tested ∧
  ¬ R (toDs [k1e]) k5br .tested ∧ ¬ R (toDs [k6e]) k3r .tested ∧
  ¬ R (toDs [k6be]) k3r .tested ∧ ¬ R (toDs [k7e]) k7r .tested ∧
  ¬ R (toDs [ksupE, ksupF]) ksupReq .proven ∧ ¬ R (hit (toDs [k1e]) k5br) k5br .tested

/-! ## Helpers: what each rule gives -/

theorem W0_W2 {evs : List (EvidD m I)} {r : EContract m I} {lv : Level} (h : W0 evs r lv) :
    W2 evs r lv :=
  chain_W2o_W2 (chain_W1_W2o (chain_W5_W1 (chain_W0_W5 h)))

theorem witWR_of_W2 {evs : List (EvidD m I)} {r : EContract m I} {lv : Level}
    (h : W2 evs r lv) : ∃ e, Wit evs r lv e ∧ WR evs r lv e :=
  let ⟨e, hw, _, hwr⟩ := h; ⟨e, hw, hwr⟩

theorem C1_of {R : Rule m I}
    (h : ∀ evs r lv, R evs r lv → ∃ e, Wit evs r lv e ∧ WR evs r lv e) : PC1 R := by
  intro evs r hR
  obtain ⟨e, ⟨-, hs, -, hg⟩, -⟩ := h evs r .proven hR
  have hst : e.claim.status = .proven := proven_le ((goodFor_iff _ _ _).1 hg).1
  exact serves_sound hs (e.sound (e.proven_kind hst))

theorem C2_of {R : Rule m I}
    (h : ∀ evs r lv, R evs r lv → ∃ e, Wit evs r lv e ∧ WR evs r lv e) : PC2 R := by
  intro evs r lv hR
  obtain ⟨e, ⟨he, hs, -, hg⟩, -⟩ := h evs r lv hR
  obtain ⟨h1, h2⟩ := (goodFor_iff _ _ _).1 hg
  exact ⟨e, he, hs, h1, h2⟩

theorem C3_of {R : Rule m I}
    (h : ∀ evs r lv, R evs r lv → ∃ e, Wit evs r lv e ∧ WR evs r lv e) : PC3 R := by
  refine ⟨fun evs r lv hill hR => ?_, fun evs r lv d hd hid hsub hill hR => ?_⟩
  · obtain ⟨e, -, hwr⟩ := h evs r lv hR
    exact Bool.false_ne_true (hill.symm.trans hwr.1)
  · obtain ⟨e, hw, hwr⟩ := h evs r lv hR
    have hrd : (qD e r lv).Reads d.claim := by
      rw [qD_eq hw.2.1]
      exact ⟨hid, hsub⟩
    exact Bool.false_ne_true (hill.symm.trans (hwr.2 d.claim (claim_mem_csD hd) hrd))

theorem B_of_ref0 {R : Rule m I}
    (h : ∀ evs r lv, R evs r lv → ∃ e, Wit evs r lv e ∧ Ref0 evs r lv e ∧ WR evs r lv e) :
    PB R := by
  intro evs evs' r lv d hp hst hs hR
  obtain ⟨e, hw, href, hwr⟩ := h evs' r lv hR
  have hd : d ∈ evs' := hp.mem_iff.2 List.mem_cons_self
  obtain ⟨hed, -, hpar, -⟩ := servesKeyM_env hs.key
  have hrd : (qD e r lv).Reads d.claim := by
    rw [qD_eq hw.2.1]
    exact reads_of_rows (hs.handle.resolve_left (by decide)).symm hed.symm hpar.symm
  have hi := implO_of_servesM hs (hwr.2 d.claim (claim_mem_csD hd) hrd)
  apply href d.claim (claim_mem_csD hd)
  rw [qD_eq hw.2.1]
  exact refutes_of_implO hst hi

theorem Bplus_of_ref0 {R : Rule m I}
    (h : ∀ evs r lv, R evs r lv → ∃ e, Wit evs r lv e ∧ Ref0 evs r lv e ∧ WR evs r lv e) :
    PBplus R := by
  intro evs evs' r lv d hp hst hi hR
  obtain ⟨e, hw, href, -⟩ := h evs' r lv hR
  have hd : d ∈ evs' := hp.mem_iff.2 List.mem_cons_self
  apply href d.claim (claim_mem_csD hd)
  rw [qD_eq hw.2.1]
  exact refutes_of_implO hst hi

theorem ref0_of_W0 {evs : List (EvidD m I)} {r : EContract m I} {lv : Level} (h : W0 evs r lv) :
    ∃ e, Wit evs r lv e ∧ Ref0 evs r lv e ∧ WR evs r lv e :=
  chain_W5_W1 (chain_W0_W5 h)

theorem C4_of {R R' : Rule scale W} (h : ∀ evs r lv, R evs r lv → R' evs r lv) (h4 : C4 R') :
    C4 R := by
  obtain ⟨h1, h2, h3, h4', h5, h6, h7, h8, h9, h10, h11⟩ := h4
  exact ⟨fun x => h1 (h _ _ _ x), fun x => h2 (h _ _ _ x), fun x => h3 (h _ _ _ x),
    fun x => h4' (h _ _ _ x), fun x => h5 (h _ _ _ x), fun x => h6 (h _ _ _ x),
    fun x => h7 (h _ _ _ x), fun x => h8 (h _ _ _ x), fun x => h9 (h _ _ _ x),
    fun x => h10 (h _ _ _ x), fun x => h11 (h _ _ _ x)⟩

/-! ## C1, C2, C3 -/

theorem C1_W0 : PC1 (W0 : Rule m I) := C1_of fun _ _ _ h => witWR_of_W2 (W0_W2 h)
theorem C1_W5 : PC1 (W5 : Rule m I) :=
  C1_of fun _ _ _ h => witWR_of_W2 (chain_W2o_W2 (chain_W1_W2o (chain_W5_W1 h)))
theorem C1_W1 : PC1 (W1 : Rule m I) :=
  C1_of fun _ _ _ h => witWR_of_W2 (chain_W2o_W2 (chain_W1_W2o h))
theorem C1_W2o : PC1 (W2o : Rule m I) := C1_of fun _ _ _ h => witWR_of_W2 (chain_W2o_W2 h)
theorem C1_W2 : PC1 (W2 : Rule m I) := C1_of fun _ _ _ h => witWR_of_W2 h

theorem C2_W0 : PC2 (W0 : Rule m I) := C2_of fun _ _ _ h => witWR_of_W2 (W0_W2 h)
theorem C2_W5 : PC2 (W5 : Rule m I) :=
  C2_of fun _ _ _ h => witWR_of_W2 (chain_W2o_W2 (chain_W1_W2o (chain_W5_W1 h)))
theorem C2_W1 : PC2 (W1 : Rule m I) :=
  C2_of fun _ _ _ h => witWR_of_W2 (chain_W2o_W2 (chain_W1_W2o h))
theorem C2_W2o : PC2 (W2o : Rule m I) := C2_of fun _ _ _ h => witWR_of_W2 (chain_W2o_W2 h)
theorem C2_W2 : PC2 (W2 : Rule m I) := C2_of fun _ _ _ h => witWR_of_W2 h

theorem C3_W0 : PC3 (W0 : Rule m I) := C3_of fun _ _ _ h => witWR_of_W2 (W0_W2 h)
theorem C3_W5 : PC3 (W5 : Rule m I) :=
  C3_of fun _ _ _ h => witWR_of_W2 (chain_W2o_W2 (chain_W1_W2o (chain_W5_W1 h)))
theorem C3_W1 : PC3 (W1 : Rule m I) :=
  C3_of fun _ _ _ h => witWR_of_W2 (chain_W2o_W2 (chain_W1_W2o h))
theorem C3_W2o : PC3 (W2o : Rule m I) := C3_of fun _ _ _ h => witWR_of_W2 (chain_W2o_W2 h)
theorem C3_W2 : PC3 (W2 : Rule m I) := C3_of fun _ _ _ h => witWR_of_W2 h

/-! ## C4 -/

theorem C4_W2 : C4 W2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine not_W2_of_each ?_ <;> intro e he
  · split_mem he; exact .inl (by decide +kernel)
  · split_mem he; exact .inl (by decide +kernel)
  · split_mem he; exact .inl (by decide +kernel)
  · split_mem he; exact .inl (by decide +kernel)
  · split_mem he; exact .inr (.inl split_ne_fixed)
  · split_mem he; exact .inr (.inl fixed_ne_mixed)
  · split_mem he; exact .inr (.inr flip_ne_word)
  · split_mem he; exact .inr (.inr flip_ne_word)
  · split_mem he; exact .inl (by decide +kernel)
  · split_mem he
    · exact .inl (by decide +kernel)
    · exact .inr (.inl mixed_ne_fixed)
  · have he' := hit_sub _ _ e he
    split_mem he'
    exact .inr (.inl fixed_ne_mixed)
theorem C4_W2o : C4 W2o := C4_of (fun _ _ _ h => chain_W2o_W2 h) C4_W2
theorem C4_W1 : C4 W1 := C4_of (fun _ _ _ h => chain_W1_W2o h) C4_W2o
theorem C4_W5 : C4 W5 := C4_of (fun _ _ _ h => chain_W5_W1 h) C4_W1
theorem C4_W0 : C4 W0 := C4_of (fun _ _ _ h => chain_W0_W5 h) C4_W5

/-! ## B and B+ -/

theorem B_W0 : PB (W0 : Rule m I) := B_of_ref0 fun _ _ _ h => ref0_of_W0 h
theorem B_W5 : PB (W5 : Rule m I) := B_of_ref0 fun _ _ _ h => chain_W5_W1 h
theorem B_W1 : PB (W1 : Rule m I) := B_of_ref0 fun _ _ _ h => h
theorem B_W2o : PB (W2o : Rule m I) := by
  intro evs evs' r lv d hp hst hs hR
  obtain ⟨e, hw, hR', hwr⟩ := hR
  have hd : d ∈ evs' := hp.mem_iff.2 List.mem_cons_self
  obtain ⟨hed, -, hpar, -⟩ := servesKeyM_env hs.key
  have hrd : (qD e r lv).Reads d.claim := by
    rw [qD_eq hw.2.1]
    exact reads_of_rows (hs.handle.resolve_left (by decide)).symm hed.symm hpar.symm
  exact hR' d hd hst (implO_of_servesM hs (hwr.2 d.claim (claim_mem_csD hd) hrd))
theorem B_W2 : PB (W2 : Rule m I) := fun _ _ _ _ _ hp hst hs ⟨_, _, hR, _⟩ =>
  hR _ (hp.mem_iff.2 List.mem_cons_self) hst hs

theorem Bplus_W0 : PBplus (W0 : Rule m I) := Bplus_of_ref0 fun _ _ _ h => ref0_of_W0 h
theorem Bplus_W5 : PBplus (W5 : Rule m I) := Bplus_of_ref0 fun _ _ _ h => chain_W5_W1 h
theorem Bplus_W1 : PBplus (W1 : Rule m I) := Bplus_of_ref0 fun _ _ _ h => h
theorem Bplus_W2o : PBplus (W2o : Rule m I) := fun _ _ _ _ _ hp hst hi ⟨_, _, hR, _⟩ =>
  hR _ (hp.mem_iff.2 List.mem_cons_self) hst hi
/-- B+ fails for W2, on N-REFO: the refutation's range only overlaps the ask's. -/
theorem Bplus_W2_fails : ¬ PBplus (W2 : Rule scale W) := fun h =>
  h nrefBase nrefoL nrefReq .tested nrefoR.toD (List.perm_append_singleton nrefoR.toD nrefBase) rfl
    class_NREFO.2.2.2.1 cell_NREFO_W2

/-! ## A and sA -/

theorem A_W1 : PA (W1 : Rule m I) := by
  rintro evs evs' r lv d hp hst hwf ⟨e, hw, href, hwr⟩
  refine ⟨e, ⟨hp.mem_iff.2 (List.mem_cons_of_mem _ hw.1), hw.2⟩, fun c hc hrf => ?_,
    ⟨hwr.1, fun c hc hrc => ?_⟩⟩
  · rcases csD_perm_cons hp hc with rfl | hc
    · exact hst hrf.2.1
    · exact href c hc hrf
  · rcases csD_perm_cons hp hc with rfl | hc
    · exact hwf
    · exact hwr.2 c hc hrc

theorem A_W2o : PA (W2o : Rule m I) := by
  rintro evs evs' r lv d hp hst hwf ⟨e, hw, hR, hwr⟩
  refine ⟨e, ⟨hp.mem_iff.2 (List.mem_cons_of_mem _ hw.1), hw.2⟩, fun x hx hx' hi => ?_,
    ⟨hwr.1, fun c hc hrc => ?_⟩⟩
  · rcases mem_perm_cons hp hx with rfl | hx
    · exact hst hx'
    · exact hR x hx hx' hi
  · rcases csD_perm_cons hp hc with rfl | hc
    · exact hwf
    · exact hwr.2 c hc hrc

theorem A_W2 : PA (W2 : Rule m I) := by
  rintro evs evs' r lv d hp hst hwf ⟨e, hw, hR, hwr⟩
  refine ⟨e, ⟨hp.mem_iff.2 (List.mem_cons_of_mem _ hw.1), hw.2⟩, fun x hx hx' hs => ?_,
    ⟨hwr.1, fun c hc hrc => ?_⟩⟩
  · rcases mem_perm_cons hp hx with rfl | hx
    · exact hst hx'
    · exact hR x hx hx' hs
  · rcases csD_perm_cons hp hc with rfl | hc
    · exact hwf
    · exact hwr.2 c hc hrc

/-- A fails for W0, on E6: the estimate defeats the run over the same range. -/
theorem A_W0_fails : ¬ PA (W0 : Rule scale W) := fun h =>
  cell_E6_W0 (h e6Base e6L e6Req .tested e6Est.toD (List.perm_append_singleton e6Est.toD e6Base)
    (by decide +kernel) (by decide +kernel) class_E6.1)

/-- A fails for W5, on E6: the estimate has the run's `Key`. -/
theorem A_W5_fails : ¬ PA (W5 : Rule scale W) := fun h =>
  cell_E6_W5 (h e6Base e6L e6Req .tested e6Est.toD (List.perm_append_singleton e6Est.toD e6Base)
    (by decide +kernel) (by decide +kernel) (chain_W0_W5 class_E6.1))

theorem sA_W2 : PsA (W2 : Rule m I) := by
  rintro evs evs' r lv d hp hd hwf ⟨e, hw, hR, hwr⟩
  refine ⟨e, ⟨hp.mem_iff.2 (List.mem_cons_of_mem _ hw.1), hw.2⟩, fun x hx hx' hs => ?_,
    ⟨hwr.1, fun c hc hrc => ?_⟩⟩
  · rcases mem_perm_cons hp hx with rfl | hx
    · exact hd.elim (fun h => h hx') (fun h => h hs)
    · exact hR x hx hx' hs
  · rcases csD_perm_cons hp hc with rfl | hc
    · exact hwf
    · exact hwr.2 c hc hrc

theorem sA_W0_fails : ¬ PsA (W0 : Rule scale W) := fun h =>
  cell_E6_W0 (h e6Base e6L e6Req .tested e6Est.toD (List.perm_append_singleton e6Est.toD e6Base)
    (.inl (by decide +kernel)) (by decide +kernel) class_E6.1)

theorem sA_W5_fails : ¬ PsA (W5 : Rule scale W) := fun h =>
  cell_E6_W5 (h e6Base e6L e6Req .tested e6Est.toD (List.perm_append_singleton e6Est.toD e6Base)
    (.inl (by decide +kernel)) (by decide +kernel) (chain_W0_W5 class_E6.1))

/-- sA fails for W1, on KREF3: the refutation of `within 2` blocks the true `within 65536`. -/
theorem sA_W1_fails : ¬ PsA (W1 : Rule scale W) := fun h =>
  cell_KREF3_W1 (h (toDs [kref3E]) kref3L kref3Req .tested krefR.toD
    (List.perm_append_singleton krefR.toD (toDs [kref3E]))
    (.inr fun h => absurd h.key (by decide +kernel)) (by decide +kernel)
    (chain_W5_W1 (chain_W0_W5 class_KREF3.1)))

/-- sA fails for W2o, on N-REFO; forced by B+ (`strongA_incompatible_Bplus`). -/
theorem sA_W2o_fails : ¬ PsA (W2o : Rule scale W) := fun h =>
  cell_NREFO_W2o (h nrefBase nrefoL nrefReq .tested nrefoR.toD
    (List.perm_append_singleton nrefoR.toD nrefBase) (.inr class_NREFO.2.2.2.2) (by decide +kernel)
    (chain_W1_W2o (chain_W5_W1 (chain_W0_W5 class_NREFO.1))))

/-! ## D and E -/

theorem D_W5 : PD (W5 : Rule m I) := fun _ _ _ h => chain_W0_W5 h
theorem D_W1 : PD (W1 : Rule m I) := fun _ _ _ h => chain_W5_W1 (chain_W0_W5 h)
theorem D_W2o : PD (W2o : Rule m I) := fun _ _ _ h => chain_W1_W2o (chain_W5_W1 (chain_W0_W5 h))
theorem D_W2 : PD (W2 : Rule m I) := fun _ _ _ h => W0_W2 h

theorem E_W1 : PE (W1 : Rule m I) := by
  intro d r lv
  constructor
  · rintro ⟨e, hw, href, hwr⟩
    have he : e = d := List.mem_singleton.1 hw.1
    subst he
    refine W0_normal.2 ⟨e, hw, fun c hc _ _ => ?_, href, hwr⟩
    obtain ⟨x, hx, rfl⟩ := mem_csD.1 hc
    rw [List.mem_singleton.1 hx]
    exact hw.2.2.2
  · intro h
    obtain ⟨e, hw, -, href, hwr⟩ := W0_normal.1 h
    exact ⟨e, hw, href, hwr⟩

theorem E_W5 : PE (W5 : Rule m I) := fun d r lv =>
  ⟨fun h => (E_W1 d r lv).1 (chain_W5_W1 h), fun h => chain_W0_W5 h⟩

/-- On one record, the witness reaches a level, so it is not refuted (`level_ne_refuted`). -/
theorem ref0_single {d e : EvidD m I} {r : EContract m I} {lv : Level}
    (hw : Wit [d] r lv e) : Ref0 [d] r lv e := by
  intro c hc hrf
  obtain ⟨x, hx, rfl⟩ := mem_csD.1 hc
  have hxe : x = e := (List.mem_singleton.1 hx).trans (List.mem_singleton.1 hw.1).symm
  subst hxe
  exact not_refuted_of_G hw.2.2.2 hrf.2.1

theorem E_W2o : PE (W2o : Rule m I) := fun d r lv =>
  ⟨fun ⟨e, hw, _, hwr⟩ => (E_W1 d r lv).1 ⟨e, hw, ref0_single hw, hwr⟩,
    fun h => chain_W1_W2o ((E_W1 d r lv).2 h)⟩

theorem E_W2 : PE (W2 : Rule m I) := fun d r lv =>
  ⟨fun ⟨e, hw, _, hwr⟩ => (E_W1 d r lv).1 ⟨e, hw, ref0_single hw, hwr⟩,
    fun h => W0_W2 h⟩

/-! ## W3 -/

/-- A rank on `Status` that strict precedence increases. -/
def rank : Assurance.Status → Nat
  | .proven => 3
  | .tested => 2
  | .assumed => 2
  | .unknown => 1
  | .refuted => 0

theorem rank_lt {a b : Assurance.Status} (h : a ≤ b) (hne : a ≠ b) : rank a < rank b := by
  cases a <;> cases b <;> first | exact absurd rfl hne | exact absurd h (by decide) | decide

theorem rank_le (a : Assurance.Status) : rank a ≤ 3 := by cases a <;> decide

/-- Every element of a finite-height preorder image has a maximal element above it. -/
theorem exists_max {β : Type} (P : β → Prop) (f : β → Assurance.Status) :
    ∀ n x, 3 - rank (f x) ≤ n → P x →
      ∃ y, P y ∧ f x ≤ f y ∧ ¬ ∃ z, P z ∧ f y ≤ f z ∧ f y ≠ f z := by
  intro n
  induction n with
  | zero =>
    intro x hn hx
    refine ⟨x, hx, Assurance.Status.le_refl _, ?_⟩
    rintro ⟨z, -, hle, hne⟩
    have h1 := rank_lt hle hne
    have h2 := rank_le (f z)
    omega
  | succ n ih =>
    intro x hn hx
    by_cases hm : ∃ z, P z ∧ f x ≤ f z ∧ f x ≠ f z
    · obtain ⟨z, hz, hle, hne⟩ := hm
      have hlt := rank_lt hle hne
      obtain ⟨y, hy, hzy, hmax⟩ := ih z (by omega) hz
      exact ⟨y, hy, Assurance.Status.le_trans hle hzy, hmax⟩
    · exact ⟨x, hx, Assurance.Status.le_refl _, hm⟩

/-- **W3_iff_W1.** Not definitional: a maximal serving record above the W1 witness reaches the
level by upward closure, and carries only allowed names by `wit_names_of_serves`. -/
theorem W3_iff_W1 (evs : List (EvidD m I)) (r : EContract m I) (lv : Level) :
    W3 evs r lv ↔ W1 evs r lv := by
  constructor
  · rintro ⟨e, ⟨he, hs, hsup⟩, -, hg, href, hwr⟩
    exact ⟨e, ⟨he, hs, hsup, hg⟩, href, hwr⟩
  · rintro ⟨e, ⟨he, hs, hsup, hg⟩, href, hwr⟩
    obtain ⟨y, ⟨hy, hys, hysup⟩, hle, hmax⟩ :=
      exists_max (Srv evs r lv) (fun d => d.claim.status) _ e (Nat.le_refl _) ⟨he, hs, hsup⟩
    have hq : qD y r lv = qD e r lv := (qD_eq hys).trans (qD_eq hs).symm
    have h1 : lv.toStatus ≤ e.claim.status := ((goodFor_iff _ _ _).1 hg).1
    have hlv : lv.toStatus ≤ y.claim.status := Assurance.Status.le_trans h1 hle
    refine ⟨y, ⟨hy, hys, hysup⟩, hmax, ?_, ?_, ?_⟩
    · exact (goodFor_iff _ _ _).2 ⟨hlv, wit_names_of_serves y.toEvid r lv hys hlv⟩
    · unfold Ref0; rw [hq]; exact href
    · unfold WR; rw [hq]; exact hwr

/-- **W3r_imp_W1**, with N-MAX as the strictness witness. -/
theorem W3r_imp_W1 :
    (∀ {β : Type} {m' : β → Nat} {I' : Interface β} (evs : List (EvidD m' I'))
      (r : EContract m' I') (lv : Level), W3r evs r lv → W1 evs r lv) ∧
    W1 nmaxL kconvReq .tested ∧ ¬ W3r nmaxL kconvReq .tested :=
  ⟨fun _ _ _ ⟨e, hw, _, href, hwr⟩ => ⟨e, hw, href, hwr⟩, cell_NMAX_W1, cell_NMAX_W3r⟩

/-- Post hoc: the rule sets aside no refutation the current rule reads. A record of the list that
the product's query for the ask (`qR`, which is W0's query for any serving record, `qD_eq`)
`Refutes` blocks admission. The first line of the sensitivity table rests on it. -/
def PRef (R : Rule m I) : Prop :=
  ∀ (evs evs' : List (EvidD m I)) (r : EContract m I) (lv : Level) (d : EvidD m I),
    evs'.Perm (d :: evs) → (qR r lv).Refutes d.claim → ¬ R evs' r lv

/-- Post hoc: W1 meets `PRef`, by `Ref0` and `qD_eq`; so does W0, through the chain. -/
theorem post_Ref_W1 : PRef (W1 : Rule m I) ∧ PRef (W0 : Rule m I) := by
  have h1 : PRef (W1 : Rule m I) := by
    intro evs evs' r lv d hp href hR
    obtain ⟨e, hw, href0, -⟩ := hR
    have hd : d ∈ evs' := hp.mem_iff.2 List.mem_cons_self
    apply href0 d.claim (claim_mem_csD hd)
    rw [qD_eq hw.2.1]
    exact href
  exact ⟨h1, fun evs evs' r lv d hp href hR =>
    h1 evs evs' r lv d hp href (chain_W5_W1 (chain_W0_W5 hR))⟩

/-- Post hoc: W2o and W2 fail `PRef`, on KREF3: the product refutes `krefR` for `kref3Req`, and
both admit. -/
theorem post_Ref_W2o_fails : ¬ PRef (W2o : Rule scale W) ∧ ¬ PRef (W2 : Rule scale W) := by
  obtain ⟨-, -, hst, ⟨hid, hsub, hfar⟩, -⟩ := class_KREF3
  have hr : (qR kref3Req .tested).Refutes krefR.toD.claim :=
    ⟨⟨hid, hsub⟩, hst, (qR_elsewhere _ _ _).trans hfar⟩
  have hp := List.perm_append_singleton krefR.toD (toDs [kref3E])
  exact ⟨fun h => h _ kref3L kref3Req .tested krefR.toD hp hr cell_KREF3_W2o,
    fun h => h _ kref3L kref3Req .tested krefR.toD hp hr cell_KREF3_W2⟩

/-- Post hoc (the registered prediction "W3r fails A on N-MAX", which has no registered name):
W3r admits N-MAX's base and refuses it with the proof of another function added. -/
theorem post_W3r_A_fails : ¬ PA (W3r : Rule scale W) := fun h =>
  cell_NMAX_W3r (h nmaxBase nmaxL kconvReq .tested nmaxP.toD
    (List.perm_append_singleton nmaxP.toD nmaxBase) (by decide +kernel) (by decide +kernel)
    ⟨kconvE.toD, wit_of (by simp [nmaxBase, toDs]) rfl rfl (by decide +kernel),
      fun ⟨d, hd, _, _, _, hne⟩ => by
        simp only [nmaxBase] at hd
        split_mem hd
        exact hne rfl,
      ref0_iff.2 (by decide +kernel), wr_iff.2 (by decide +kernel)⟩)

/-! ## The restored mutants and the incompatibility -/

/-- **W2_restored_ne_W0**, on KREF3: W2 with `Def0` restored admits what W0 refuses. -/
theorem W2_restored_ne_W0 : MA2 kref3L kref3Req .tested ∧ ¬ W0 kref3L kref3Req .tested :=
  ⟨⟨kref3E.toD, wit_of (by simp [kref3L, toDs]) rfl rfl (by decide +kernel),
    def0_iff.2 (by decide +kernel),
    refI_of_each (by
      intro d hd
      simp only [kref3L] at hd
      split_mem hd
      · exact .inl (by decide +kernel)
      · exact .inr (.inl (by decide +kernel))),
    wr_iff.2 (by decide +kernel)⟩, cell_KREF3_W0⟩

/-- **W2o_restored_ne_W0**, on KREF3. The registration also named KCONV; on KCONV the
restored mutant refuses, as W0 does (`post_W2o_restored_KCONV`): `kconvR` is over the witness's
range, so `Def0` reads it and its status fails the condition. -/
theorem W2o_restored_ne_W0 : MA3 kref3L kref3Req .tested ∧ ¬ W0 kref3L kref3Req .tested :=
  ⟨⟨kref3E.toD, wit_of (by simp [kref3L, toDs]) rfl rfl (by decide +kernel),
    def0_iff.2 (by decide +kernel),
    refO_of_each (by
      intro d hd
      simp only [kref3L] at hd
      split_mem hd
      · exact .inl (by decide +kernel)
      · exact .inr (.inl (by decide +kernel))),
    wr_iff.2 (by decide +kernel)⟩, cell_KREF3_W0⟩

/-- Post hoc (refutes the KCONV half of the registered `W2o_restored_ne_W0`, and of the same
reading for `W2_restored_ne_W0`): on KCONV the restored mutants agree with W0. -/
theorem post_W2o_restored_KCONV :
    ¬ MA3 kconvL kconvReq .tested ∧ ¬ MA2 kconvL kconvReq .tested ∧ ¬ W0 kconvL kconvReq .tested :=
  have h : ¬ ∃ e, Wit kconvL kconvReq .tested e ∧ Def0 kconvL kconvReq .tested e ∧
      WR kconvL kconvReq .tested e :=
    not_def0_of_each (by
      intro e he
      simp only [kconvL] at he
      split_mem he
      · exact .inl (by decide +kernel)
      · exact .inr (.inr flip_ne_word))
  ⟨fun ⟨e, hw, hd, _, hwr⟩ => h ⟨e, hw, hd, hwr⟩, fun ⟨e, hw, hd, _, hwr⟩ => h ⟨e, hw, hd, hwr⟩,
    cell_KCONV_W0⟩

/-- **strongA_incompatible_Bplus.** No rule satisfies D, sA and B+ together: W0 admits N-REFO's
base, so D admits it, sA then admits the base plus the overlapping refutation, and B+ refuses
that list. -/
theorem strongA_incompatible_Bplus : ¬ ∃ R : Rule scale W, PD R ∧ PsA R ∧ PBplus R := by
  rintro ⟨R, hD, hsA, hB⟩
  have h0 : R nrefBase nrefReq .tested := hD _ _ _ class_NREFO.1
  have h1 : R nrefoL nrefReq .tested :=
    hsA nrefBase nrefoL nrefReq .tested nrefoR.toD (List.perm_append_singleton nrefoR.toD nrefBase)
      (.inr class_NREFO.2.2.2.2) (by decide +kernel) h0
  exact hB nrefBase nrefoL nrefReq .tested nrefoR.toD
    (List.perm_append_singleton nrefoR.toD nrefBase) rfl
    class_NREFO.2.2.2.1 h1

/-! ## Vacuity: every hypothesis instantiated by a fixture -/

/-- A's hypotheses on E6 under W1, with its conclusion. -/
theorem inst_A : e6Est.toD.claim.status ≠ .refuted ∧
    Assurance.Domain.wellFormedOpt e6Est.toD.claim.domain = true ∧
    W1 e6Base e6Req .tested ∧ W1 e6L e6Req .tested :=
  ⟨by decide +kernel, by decide +kernel, chain_W5_W1 (chain_W0_W5 class_E6.1), cell_E6_W1⟩

/-- B's hypotheses on KREF, from an admitted base. -/
theorem inst_B : ClassL krefReq krefR.toD ∧ W0 (toDs [krefE]) krefReq .tested ∧
    ¬ W0 krefL krefReq .tested :=
  ⟨class_KREF.2.2, class_KREF.1, class_KREF.2.1⟩

/-- B+'s hypotheses on N-REFO, from an admitted base. -/
theorem inst_Bplus : ClassL2 nrefReq nrefoR.toD ∧ W0 nrefBase nrefReq .tested ∧
    ¬ W0 nrefoL nrefReq .tested :=
  ⟨class_NREFO.2.2, class_NREFO.1, class_NREFO.2.1⟩

/-- D's hypothesis (W0 admits) on N-NAR(i) and P0's reuse cases R1–R6. -/
theorem inst_D : W0 nnar1L narReq .proven ∧ W0 (toDs [kf1E]) r1Req .proven ∧
    W0 (toDs [r2E]) r2Req .tested ∧ W0 (toDs [r3E]) r3Req .proven ∧
    W0 (toDs [r4E]) r4Req .proven ∧ W0 (toDs r5Evs) r5T1 .proven ∧
    W0 (toDs [r6E]) r6Req .proven :=
  ⟨cell_NNAR1_W0, R1_D, R2_D, R3_D, R4_D, R5_D.1, R6_D⟩

/-- E on singletons: refused (N-ENV, K1) and admitted (R4). -/
theorem inst_E : ¬ W0 nenvL nenvReq .tested ∧ ¬ W0 (toDs [k1e]) k1r .tested ∧
    W0 (toDs [r4E]) r4Req .proven :=
  ⟨cell_NENV_W0, C4_W0.1, R4_D⟩

end EvidenceContracts.Weakest
