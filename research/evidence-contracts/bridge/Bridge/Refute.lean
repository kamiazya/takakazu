import Bridge.Grid

/-!
# Refutations with a location record, and admission with the request's record (§3.5, §3.6, §5.3)

Pre-registration: `PREREG-BRIDGE.md` §3.5, §3.6, §5.3 and §6, with its "Review response" section
(`knownCond_not_monotone`, and the §5.3 table read for the L2 claim). `blocksL` is COMPOSE's
`blocks .transport` (`TBlind`) with one location test more; `admitQB` is COMPOSE2's `issueFor2`
plus the request's assignment in the claim's conditions.
-/

namespace EvidenceContracts.Bridge

open EvidenceContracts EvidenceContracts.Location EvidenceContracts.Compose
  EvidenceContracts.Compose2

/-! ## Refutations, requests, rules (§3.5) -/

structure LRef where
  /-- COMPOSE's: part, point, bound. -/
  ref : PRef
  summary : Loc
  /-- The refutation's own per-stage record; `none` = missing. -/
  stages : Option Assign
  deriving DecidableEq, Repr

structure LReq where
  range : Rng
  bound : Nat
  /-- The run the request is about (truth only). -/
  run : Run
  /-- What the request's side recorded of that run. -/
  stages : Option Assign
  deriving DecidableEq, Repr

inductive LRule where
  | tblind
  | known1
  | known2
  | knownCond
  deriving DecidableEq, Repr

def depOf : PartId → List Stage
  | .f => [.s1]
  | .g => [.s2]

def blocksL (ρ : LRule) (mf : Nat → Nat) (vf vg : Nat) (cd : Cond) (q : LReq) (r : LRef) : Bool :=
  blocks .transport mf vf vg ⟨q.range, q.bound⟩ r.ref &&
    match ρ, r.stages, q.stages with
    | .tblind, _, _ => true
    | _, none, _ => true
    | _, _, none => true
    | .known1, some σr, some σu => σr == σu
    | .known2, some σr, some σu => agree (depOf r.ref.part) σr σu
    | .knownCond, some σr, some _ => cd σr

/-! ## Admission with the request's per-stage record (§3.6) -/

def issueForB (d : DClaim) (q : LReq) : Bool :=
  match q.stages with
  | none => false
  | some σu => d.cond σu && issueFor2 (some d) ⟨q.range, q.bound⟩

def admitQB (ρ : LRule) (mf : Nat → Nat) (vf vg : Nat) (ds : List DClaim) (refs : List LRef)
    (q : LReq) : Bool :=
  ds.any fun d => issueForB d q && refs.all fun r => !blocksL ρ mf vf vg d.cond q r

/-! ## Q3 universals (§6) -/

/-- **refute_elsewhere_uninformative.** Whatever a refutation observed at location `l` shows of a
stage, the composite at an assignment that does not run that stage at `l` reads neither it nor
its absence. -/
theorem refute_elsewhere_uninformative (fI gI : Loc → Nat → Nat) (l : Loc) (h : Nat → Nat)
    (σu : Assign) :
    (σu.s1 ≠ l → comp (fun l' => if l' = l then h else fI l') gI σu = comp fI gI σu) ∧
    (σu.s2 ≠ l → comp fI (fun l' => if l' = l then h else gI l') σu = comp fI gI σu) := by
  refine ⟨fun hne => ?_, fun hne => ?_⟩
  · funext x
    simp [comp, hne]
  · funext x
    simp [comp, hne]

/-- **known2_blocks_agreeing** ([proof], by definition). `Known2` blocks every refutation that
`TBlind` blocks and that has no record, or whose request has no record, or whose record agrees
with the request's on the refuted stage's dependency set. -/
theorem known2_blocks_agreeing {mf : Nat → Nat} {vf vg : Nat} {cd : Cond} {q : LReq} {r : LRef}
    (h : blocksL .tblind mf vf vg cd q r = true)
    (hc : r.stages = none ∨ q.stages = none ∨ ∃ σr σu, r.stages = some σr ∧
      q.stages = some σu ∧ agree (depOf r.ref.part) σr σu = true) :
    blocksL .known2 mf vf vg cd q r = true := by
  unfold blocksL at h ⊢
  simp only [Bool.and_true] at h
  rw [h, Bool.true_and]
  rcases hc with hc | hc | ⟨σr, σu, h1, h2, h3⟩
  · simp [hc]
  · cases r.stages <;> simp [hc]
  · simp [h1, h2, h3]

/-- **known2_skip_disagree.** A refutation that `TBlind` blocks and `Known2` lets through, with
both records present, is of a location of the refuted stage that the request does not run. -/
theorem known2_skip_disagree {mf : Nat → Nat} {vf vg : Nat} {cd : Cond} {q : LReq} {r : LRef}
    {σr σu : Assign} (h : blocksL .tblind mf vf vg cd q r = true) (hr : r.stages = some σr)
    (hq : q.stages = some σu) (hn : blocksL .known2 mf vf vg cd q r = false) :
    ∃ s, depOf r.ref.part = [s] ∧ σr.at s ≠ σu.at s := by
  unfold blocksL at h hn
  simp only [Bool.and_true] at h
  simp only [h, Bool.true_and, hr, hq] at hn
  cases hp : r.ref.part with
  | f =>
    refine ⟨.s1, rfl, fun he => ?_⟩
    rw [hp] at hn
    simp [depOf, agree, he] at hn
  | g =>
    refine ⟨.s2, rfl, fun he => ?_⟩
    rw [hp] at hn
    simp [depOf, agree, he] at hn

/-- **chain_known1_known2** ([proof], by definition). -/
theorem chain_known1_known2 {mf : Nat → Nat} {vf vg : Nat} {cd : Cond} {q : LReq} {r : LRef}
    (h : blocksL .known1 mf vf vg cd q r = true) : blocksL .known2 mf vf vg cd q r = true := by
  unfold blocksL at h ⊢
  cases hr : r.stages with
  | none => simp_all
  | some σr =>
    cases hq : q.stages with
    | none => simp_all
    | some σu =>
      simp only [hr, hq, Bool.and_eq_true, beq_iff_eq] at h ⊢
      obtain ⟨h1, rfl⟩ := h
      exact ⟨h1, agree_refl _ _⟩

/-- **chain_known2_tblind** ([proof], by definition). -/
theorem chain_known2_tblind {mf : Nat → Nat} {vf vg : Nat} {cd : Cond} {q : LReq} {r : LRef}
    (h : blocksL .known2 mf vf vg cd q r = true) : blocksL .tblind mf vf vg cd q r = true := by
  unfold blocksL at h ⊢
  simp only [Bool.and_eq_true] at h
  simp [h.1]

/-- **summaryOnly_twin_ref** ([proof], by definition). Two refutations with equal `ref` and
`summary` and no per-stage record get the same verdict from every rule, for every request and
claim. -/
theorem summaryOnly_twin_ref {r1 r2 : LRef} (hr : r1.ref = r2.ref) (_hs : r1.summary = r2.summary)
    (h1 : r1.stages = none) (h2 : r2.stages = none) (ρ : LRule) (mf : Nat → Nat) (vf vg : Nat)
    (cd : Cond) (q : LReq) : blocksL ρ mf vf vg cd q r1 = blocksL ρ mf vf vg cd q r2 := by
  unfold blocksL
  rw [hr, h1, h2]

/-- **admitQB_needs_req_stages** ([proof], by definition). -/
theorem admitQB_needs_req_stages {ρ : LRule} {mf : Nat → Nat} {vf vg : Nat} {ds : List DClaim}
    {refs : List LRef} {q : LReq} (h : q.stages = none) : admitQB ρ mf vf vg ds refs q = false := by
  unfold admitQB issueForB
  simp [h]

/-- **admitQB_in_cond** ([proof], by definition). An admitted request has a per-stage record
inside some claim's conditions, a claim of a bound reading, range inclusion and the value under
the bound. -/
theorem admitQB_in_cond {ρ : LRule} {mf : Nat → Nat} {vf vg : Nat} {ds : List DClaim}
    {refs : List LRef} {q : LReq} (h : admitQB ρ mf vf vg ds refs q = true) :
    ∃ σu, q.stages = some σu ∧ ∃ d ∈ ds, d.cond σu = true ∧
      (reading2 d = .bound ∨ reading2 d = .boundSep) ∧ (∀ x ∈ q.range, x ∈ d.range) ∧
      d.value ≤ q.bound := by
  unfold admitQB at h
  obtain ⟨d, hd, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hi, -⟩ := h
  unfold issueForB at hi
  cases hs : q.stages with
  | none => rw [hs] at hi; cases hi
  | some σu =>
    rw [hs] at hi
    simp only [issueFor2, issueFor, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      List.all_eq_true, decide_eq_true_eq] at hi
    obtain ⟨hc, hr, hx, hv⟩ := hi
    exact ⟨σu, rfl, d, hd, hc, hr, hx, hv⟩

/-- **admitQB_sound.** Under `bridge_sound`'s premises, with `Separable` for every computed claim
and the request's per-stage record its run's, an admitted request is true. -/
theorem admitQB_sound {execC : Assign → Nat → Nat} {fImpl gImpl : Text → Loc → Nat → Nat}
    {mf mg : Nat → Nat} {Lf Lg : Lvl} {rf rg : RPart} {sn : Sens} {tf tg : Text}
    {sum : Run → Loc} (hrf : RecTrue fImpl mf .s1 tf sum rf) (hrg : RecTrue gImpl mg .s2 tg sum rg)
    (hlf : LvlOK fImpl tf .s1 rf Lf) (hlg : LvlOK gImpl tg .s2 rg Lg) (hs : sn.Valid mg)
    (hsep : ∀ d ∈ issueB mf mg Lf Lg rf rg sn, Separable execC (fImpl tf) (gImpl tg) d)
    {ρ : LRule} {vf vg : Nat} {refs : List LRef} {q : LReq}
    (hq : q.stages = some q.run.actual)
    (ha : admitQB ρ mf vf vg (issueB mf mg Lf Lg rf rg sn) refs q = true) :
    ∀ x ∈ q.range, dist (execC q.run.actual x) (mg (mf x)) ≤ q.bound := by
  obtain ⟨σu, hσ, d, hd, hc, hr, hx, hv⟩ := admitQB_in_cond ha
  rw [hq] at hσ
  cases Option.some.inj hσ
  intro x hxq
  exact Nat.le_trans (bridge_sound hd hrf hrg hlf hlg hs hr (hsep d hd) _ hc x (hx x hxq)) hv

/-! ## The controls of §5.3 -/

/-- The claim of every control: BOTHGPU at L2, one claim, 4 @ GG over `[0, 15]`. -/
def dsQ3 : List DClaim := issueB cmf cmg lf2 lg2 fOr gOr snP

/-- `f` at gpu gives 6 at x = 3. -/
def fBadG (l : Loc) (x : Nat) : Nat := if l = .gpu ∧ x = 3 then 6 else cfI l x
/-- `f` at cpu gives 6 at x = 3. -/
def fBadC (l : Loc) (x : Nat) : Nat := if l = .cpu ∧ x = 3 then 6 else cfI l x
/-- `g` at cpu gives 25 at y = 5. -/
def gBadC (l : Loc) (y : Nat) : Nat := if l = .cpu ∧ y = 5 then 25 else cgI l y

/-- Each refutation's run was requested at gpu; the summary is read by no rule. -/
def rRIN : LRef := ⟨⟨.f, 3, 1⟩, .gpu, some GGG⟩
def rRNONDEP : LRef := ⟨⟨.f, 3, 1⟩, .gpu, some CGG⟩
def rROUT : LRef := ⟨⟨.f, 3, 1⟩, .gpu, some GCG⟩
def rROUTAG : LRef := ⟨⟨.f, 3, 1⟩, .gpu, some GGC⟩
def rGROUT : LRef := ⟨⟨.g, 5, 1⟩, .gpu, some GGC⟩
def rRSUMF : LRef := ⟨⟨.f, 3, 1⟩, .gpu, none⟩
def rRSUMT : LRef := ⟨⟨.f, 3, 1⟩, .gpu, none⟩

def qQ3 : LReq := ⟨R16, 4, ⟨.gpu, GGG⟩, some GGG⟩
def qGROUT : LReq := ⟨List.range' 10 6, 4, ⟨.gpu, GGG⟩, some GGG⟩

/-- The request holds of the executed composite `ex` at its run. -/
def reqTrueB (ex : Assign → Nat → Nat) (q : LReq) : Bool :=
  q.range.all fun x => decide (dist (ex q.run.actual x) (cM x) ≤ q.bound)

/-! ## Truths of the controls -/

/-- **truthR_RIN** [eval]: genuine at GGG (error 5 at x = 3); the request is false (15 at x = 3). -/
theorem truthR_RIN : rRIN.stages = some GGG ∧ dist (fBadG (GGG.at .s1) 3) (cmf 3) = 5 ∧
    reqTrueB (comp fBadG cgI) qQ3 = false ∧ dist (comp fBadG cgI GGG 3) (cM 3) = 15 := by
  decide +kernel
/-- **truthR_RNONDEP** [eval]: observed at CGG, `f` at gpu: genuine; the request is false. -/
theorem truthR_RNONDEP : rRNONDEP.stages = some CGG ∧ dist (fBadG (CGG.at .s1) 3) (cmf 3) = 5 ∧
    reqTrueB (comp fBadG cgI) qQ3 = false := by decide +kernel
/-- **truthR_ROUT** [eval]: observed at GCG, `f` at cpu: genuine; the request is true (max 4). -/
theorem truthR_ROUT : rROUT.stages = some GCG ∧ dist (fBadC (GCG.at .s1) 3) (cmf 3) = 5 ∧
    reqTrueB (comp fBadC cgI) qQ3 = true ∧ maxAt (comp fBadC cgI) cM R16 GGG = 4 := by
  decide +kernel
/-- **truthR_ROUTAG** [eval]: observed at GGC, `f` at gpu: genuine; the request is false. -/
theorem truthR_ROUTAG : rROUTAG.stages = some GGC ∧ dist (fBadG (GGC.at .s1) 3) (cmf 3) = 5 ∧
    reqTrueB (comp fBadG cgI) qQ3 = false := by decide +kernel
/-- **truthR_GROUT** [eval]: observed at GGC, `g` at cpu: genuine (error 10 at y = 5); the request
on `[10, 15]` is true (max 4); its image `[4, 8]` contains 5. -/
theorem truthR_GROUT : rGROUT.stages = some GGC ∧ dist (gBadC (GGC.at .s2) 5) (cmg 5) = 10 ∧
    reqTrueB (comp cfI gBadC) qGROUT = true ∧ maxAt (comp cfI gBadC) cM qGROUT.range GGG = 4 ∧
    5 ∈ img cmf 1 qGROUT.range := by decide +kernel
/-- **truthR_RSUMF** [eval]: no record; the run was GGG, genuine; the request is false. -/
theorem truthR_RSUMF : rRSUMF.stages = none ∧ dist (fBadG (GGG.at .s1) 3) (cmf 3) = 5 ∧
    reqTrueB (comp fBadG cgI) qQ3 = false := by decide +kernel
/-- **truthR_RSUMT** [eval]: no record; the run was GCG, genuine at cpu; the request is true. -/
theorem truthR_RSUMT : rRSUMT.stages = none ∧ dist (fBadC (GCG.at .s1) 3) (cmf 3) = 5 ∧
    reqTrueB (comp fBadC cgI) qQ3 = true := by decide +kernel

/-- **req_summary_refused** [eval]: RIN's request without a per-stage record, and no refutation,
is refused under all four rules. -/
theorem req_summary_refused : ([LRule.tblind, .known1, .known2, .knownCond].map fun ρ =>
    admitQB ρ cmf 1 1 dsQ3 [] { qQ3 with stages := none }) = [false, false, false, false] := by
  decide +kernel

/-- **knownCond_not_monotone** [eval] (review response B1). On BOTHGPU, RNONDEP's refutation
(f, 3, recorded at CGG) and the request at GGG, bound 4: under the L1 claim ({GGG}) `KnownCond`
admits the request, which is false; under the L2 claim (GG) it refuses it. `Known2` refuses it
under both. -/
theorem knownCond_not_monotone :
    (issueB cmf cmg .L1 .L1 fOr gOr snP).map DClaim.view =
      [⟨mEstimated, 4, R16, [GGG], [toolSep]⟩] ∧
    admitQB .knownCond cmf 1 1 (issueB cmf cmg .L1 .L1 fOr gOr snP) [rRNONDEP] qQ3 = true ∧
    admitQB .knownCond cmf 1 1 dsQ3 [rRNONDEP] qQ3 = false ∧
    admitQB .known2 cmf 1 1 (issueB cmf cmg .L1 .L1 fOr gOr snP) [rRNONDEP] qQ3 = false ∧
    admitQB .known2 cmf 1 1 dsQ3 [rRNONDEP] qQ3 = false ∧
    reqTrueB (comp fBadG cgI) qQ3 = false := by decide +kernel

/-! ## Q3 cells (§5.3, the L2 claim): `admitQB ρ cmf 1 1 dsQ3 [r] q` -/

theorem cellR_RIN_TBlind : admitQB .tblind cmf 1 1 dsQ3 [rRIN] qQ3 = false := by decide +kernel
theorem cellR_RIN_Known1 : admitQB .known1 cmf 1 1 dsQ3 [rRIN] qQ3 = false := by decide +kernel
theorem cellR_RIN_Known2 : admitQB .known2 cmf 1 1 dsQ3 [rRIN] qQ3 = false := by decide +kernel
theorem cellR_RIN_KnownCond : admitQB .knownCond cmf 1 1 dsQ3 [rRIN] qQ3 = false := by
  decide +kernel

theorem cellR_RNONDEP_TBlind : admitQB .tblind cmf 1 1 dsQ3 [rRNONDEP] qQ3 = false := by
  decide +kernel
theorem cellR_RNONDEP_Known1 : admitQB .known1 cmf 1 1 dsQ3 [rRNONDEP] qQ3 = true := by
  decide +kernel
theorem cellR_RNONDEP_Known2 : admitQB .known2 cmf 1 1 dsQ3 [rRNONDEP] qQ3 = false := by
  decide +kernel
theorem cellR_RNONDEP_KnownCond : admitQB .knownCond cmf 1 1 dsQ3 [rRNONDEP] qQ3 = false := by
  decide +kernel

theorem cellR_ROUT_TBlind : admitQB .tblind cmf 1 1 dsQ3 [rROUT] qQ3 = false := by decide +kernel
theorem cellR_ROUT_Known1 : admitQB .known1 cmf 1 1 dsQ3 [rROUT] qQ3 = true := by decide +kernel
theorem cellR_ROUT_Known2 : admitQB .known2 cmf 1 1 dsQ3 [rROUT] qQ3 = true := by decide +kernel
theorem cellR_ROUT_KnownCond : admitQB .knownCond cmf 1 1 dsQ3 [rROUT] qQ3 = true := by
  decide +kernel

theorem cellR_ROUTAG_TBlind : admitQB .tblind cmf 1 1 dsQ3 [rROUTAG] qQ3 = false := by
  decide +kernel
theorem cellR_ROUTAG_Known1 : admitQB .known1 cmf 1 1 dsQ3 [rROUTAG] qQ3 = true := by
  decide +kernel
theorem cellR_ROUTAG_Known2 : admitQB .known2 cmf 1 1 dsQ3 [rROUTAG] qQ3 = false := by
  decide +kernel
theorem cellR_ROUTAG_KnownCond : admitQB .knownCond cmf 1 1 dsQ3 [rROUTAG] qQ3 = true := by
  decide +kernel

theorem cellR_GROUT_TBlind : admitQB .tblind cmf 1 1 dsQ3 [rGROUT] qGROUT = false := by
  decide +kernel
theorem cellR_GROUT_Known1 : admitQB .known1 cmf 1 1 dsQ3 [rGROUT] qGROUT = true := by
  decide +kernel
theorem cellR_GROUT_Known2 : admitQB .known2 cmf 1 1 dsQ3 [rGROUT] qGROUT = true := by
  decide +kernel
theorem cellR_GROUT_KnownCond : admitQB .knownCond cmf 1 1 dsQ3 [rGROUT] qGROUT = true := by
  decide +kernel

theorem cellR_RSUMF_TBlind : admitQB .tblind cmf 1 1 dsQ3 [rRSUMF] qQ3 = false := by
  decide +kernel
theorem cellR_RSUMF_Known1 : admitQB .known1 cmf 1 1 dsQ3 [rRSUMF] qQ3 = false := by
  decide +kernel
theorem cellR_RSUMF_Known2 : admitQB .known2 cmf 1 1 dsQ3 [rRSUMF] qQ3 = false := by
  decide +kernel
theorem cellR_RSUMF_KnownCond : admitQB .knownCond cmf 1 1 dsQ3 [rRSUMF] qQ3 = false := by
  decide +kernel

theorem cellR_RSUMT_TBlind : admitQB .tblind cmf 1 1 dsQ3 [rRSUMT] qQ3 = false := by
  decide +kernel
theorem cellR_RSUMT_Known1 : admitQB .known1 cmf 1 1 dsQ3 [rRSUMT] qQ3 = false := by
  decide +kernel
theorem cellR_RSUMT_Known2 : admitQB .known2 cmf 1 1 dsQ3 [rRSUMT] qQ3 = false := by
  decide +kernel
theorem cellR_RSUMT_KnownCond : admitQB .knownCond cmf 1 1 dsQ3 [rRSUMT] qQ3 = false := by
  decide +kernel

end EvidenceContracts.Bridge
