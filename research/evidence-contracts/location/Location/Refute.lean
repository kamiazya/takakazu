import Location.Apply
import Weakest.Rules

/-!
# Refutations recorded under another location (Q3), and the vacuity checks

Pre-registration: `PREREG-LOCATION.md` §3.4, §4 (H3), §5.3–§5.4, §6, §8, as amended by
`PREREG-LOCATION-AMEND.md` §5, §7, §10 and §13 (N3), and its re-review response (N-c).

**(a) Encoded.** A location record is encoded into contract environment names (`locNames`), and
the rules are WEAKEST's `W0`, `W5`, `W1`, `W2o` and `W2` as built, unchanged, over scheme D's
records. `refuted_env_irrelevant_*` state, for each rule, that replacing a refuted record's
environment names leaves the verdict unchanged.

**(b) Location-aware, in the toy of `Stage`.** A refutation records a run, a point and a bound;
it is genuine when the run's error at the point exceeds the bound. `Blind` blocks on every
refutation of an implied contract; `Known L` also asks the request to have scope `all`, the
refutation to carry no per-stage record, or the two assignments to be related by L1 (equal) or
L2 (agreeing on a dependency set).
-/

namespace EvidenceContracts.Location

open EvidenceContracts EvidenceContracts.Weakest
open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open Evidentc.Realization.Examples

/-! ## (a) Invariance of the rules as built under a change of a refuted record's names -/

section Invariance

variable {α : Type} {m : α → Nat} {I : Interface α}

/-- `d'` is `d` with other environment names: every field the rules read but the contract's
`env` and the claim's `assumptions` is the same. -/
structure EnvVariant (d d' : EvidD m I) : Prop where
  handle : d'.contract.handle = d.contract.handle
  conv : d'.contract.conv = d.contract.conv
  errorDef : d'.contract.errorDef = d.contract.errorDef
  accuracy : d'.contract.accuracy = d.contract.accuracy
  params : d'.contract.params = d.contract.params
  range : d'.contract.range = d.contract.range
  id : d'.claim.id = d.claim.id
  status : d'.claim.status = d.claim.status
  subject : d'.claim.subject = d.claim.subject
  domain : d'.claim.domain = d.claim.domain

theorem EnvVariant.symm {d d' : EvidD m I} (h : EnvVariant d d') : EnvVariant d' d :=
  ⟨h.handle.symm, h.conv.symm, h.errorDef.symm, h.accuracy.symm, h.params.symm, h.range.symm,
    h.id.symm, h.status.symm, h.subject.symm, h.domain.symm⟩

/-- The record `d` with the environment names `env`, in its contract and in its claim. -/
def withEnv (d : EvidD m I) (env : List String) : EvidD m I :=
  ⟨⟨{ d.contract with env }, d.kind, { d.claim with assumptions := env },
    ⟨d.wf.len, d.wf.nodup, d.wf.arity⟩, d.subject_eq, d.domain_eq, rfl, d.proven_kind,
    d.estimate_unknown, d.sound⟩, d.id_eq⟩

theorem envVariant_withEnv (d : EvidD m I) (env : List String) : EnvVariant d (withEnv d env) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem EnvVariant.reads {d d' : EvidD m I} (h : EnvVariant d d') (q : Assurance.Requirement) :
    q.Reads d'.claim ↔ q.Reads d.claim := by
  unfold Assurance.Requirement.Reads; rw [h.id, h.subject]

theorem EnvVariant.refutes {d d' : EvidD m I} (h : EnvVariant d d') (q : Assurance.Requirement) :
    q.Refutes d'.claim ↔ q.Refutes d.claim := by
  unfold Assurance.Requirement.Refutes Assurance.Requirement.elsewhere
  rw [h.reads, h.status, h.domain]

theorem EnvVariant.farFrom {d d' : EvidD m I} (h : EnvVariant d d') (r : EContract m I) :
    farFrom r d'.claim = farFrom r d.claim := by
  unfold Weakest.farFrom; rw [h.domain]

/-! The lists are taken up to permutation, so the refuted record may sit at any position:
`E` is a list with `d` and the others `evs`, and `E'` the same list with `d'` in its place. -/

theorem head_mem_csD {E evs : List (EvidD m I)} {d : EvidD m I} (hp : E.Perm (d :: evs)) :
    d.claim ∈ csD E :=
  claim_mem_csD (hp.mem_iff.2 (List.mem_cons_self ..))

theorem tail_mem {E evs : List (EvidD m I)} {d x : EvidD m I} (hp : E.Perm (d :: evs))
    (hx : x ∈ evs) : x ∈ E :=
  hp.mem_iff.2 (List.mem_cons_of_mem _ hx)

theorem tail_mem_csD {E evs : List (EvidD m I)} {d : EvidD m I} {c : Assurance.Claim}
    (hp : E.Perm (d :: evs)) (hc : c ∈ csD evs) : c ∈ csD E := by
  obtain ⟨x, hx, rfl⟩ := mem_csD.1 hc
  exact claim_mem_csD (tail_mem hp hx)

theorem wit_tail {E evs : List (EvidD m I)} {d : EvidD m I} {r : EContract m I} {lv : Level}
    {e : EvidD m I} (hp : E.Perm (d :: evs)) (hst : d.claim.status = .refuted)
    (hw : Wit E r lv e) : e ∈ evs := by
  rcases mem_perm_cons hp hw.1 with rfl | he
  · exact absurd hst (not_refuted_of_G hw.2.2.2)
  · exact he

theorem wit_move {E E' evs : List (EvidD m I)} {d d' : EvidD m I} {r : EContract m I}
    {lv : Level} {e : EvidD m I} (hp : E.Perm (d :: evs)) (hp' : E'.Perm (d' :: evs))
    (hst : d.claim.status = .refuted) (hw : Wit E r lv e) : Wit E' r lv e :=
  ⟨tail_mem hp' (wit_tail hp hst hw), hw.2⟩

theorem ref0_move {E E' evs : List (EvidD m I)} {d d' : EvidD m I} {r : EContract m I}
    {lv : Level} {e : EvidD m I} (hp : E.Perm (d :: evs)) (hp' : E'.Perm (d' :: evs))
    (h : EnvVariant d d') (href : Ref0 E r lv e) : Ref0 E' r lv e := by
  intro c hc
  rcases csD_perm_cons hp' hc with rfl | hc
  · exact fun hr => href d.claim (head_mem_csD hp) ((h.refutes _).1 hr)
  · exact href c (tail_mem_csD hp hc)

theorem wr_move {E E' evs : List (EvidD m I)} {d d' : EvidD m I} {r : EContract m I}
    {lv : Level} {e : EvidD m I} (hp : E.Perm (d :: evs)) (hp' : E'.Perm (d' :: evs))
    (h : EnvVariant d d') (hwr : WR E r lv e) : WR E' r lv e := by
  refine ⟨hwr.1, fun c hc hr => ?_⟩
  rcases csD_perm_cons hp' hc with rfl | hc
  · rw [h.domain]; exact hwr.2 d.claim (head_mem_csD hp) ((h.reads _).1 hr)
  · exact hwr.2 c (tail_mem_csD hp hc) hr

theorem def0_move {E E' evs : List (EvidD m I)} {d d' : EvidD m I} {r : EContract m I}
    {lv : Level} {e : EvidD m I} (hp : E.Perm (d :: evs)) (hp' : E'.Perm (d' :: evs))
    (hst : d.claim.status = .refuted) (h : EnvVariant d d')
    (hdef : Def0 E r lv e) : Def0 E' r lv e := by
  intro c hc hr hs
  rcases csD_perm_cons hp' hc with rfl | hc
  · have hs' : d.claim.sameRange e.claim = true := by
      unfold Assurance.Claim.sameRange at hs ⊢; rw [← h.domain]; exact hs
    have hg := hdef d.claim (head_mem_csD hp) ((h.reads _).1 hr) hs'
    exact absurd hst (not_refuted_of_G hg)
  · exact hdef c (tail_mem_csD hp hc) hr hs

/-- The ask is not provably elsewhere than a claim over a range that contains the ask's
(re-review N-c: the direction "ask ⊆ d", the reverse of `not_far_of_sub`). -/
theorem far_false_of_sup {r : EContract m I} {c : Assurance.Claim} {a : List Assurance.Interval}
    (hd : c.domain = some (rangeOf r.params a)) (hsub : intervalsSub r.range a = true)
    (hwf : (rangeOf r.params r.range).wellFormed = true) : farFrom r c = false := by
  obtain ⟨x, hx⟩ := Assurance.Domain.exists_holds_of_wellFormed hwf
  simp only [Weakest.farFrom, hd]
  cases hdis : (rangeOf r.params r.range).disjoint (rangeOf r.params a)
  · rfl
  · exact (Assurance.Domain.disjoint_sound hdis
      ⟨x, hx, Assurance.Domain.sub_sound (rangeOf_sub r.params hsub) x hx⟩).elim

theorem def5_move {E E' evs : List (EvidD m I)} {d d' : EvidD m I} {r : EContract m I}
    {lv : Level} {e : EvidD m I} (hp : E.Perm (d :: evs)) (hp' : E'.Perm (d' :: evs))
    (hst : d.claim.status = .refuted) (h : EnvVariant d d')
    (hw : Wit E r lv e) (href : Ref0 E r lv e) (hwr : WR E r lv e)
    (hdef : Def5 E r lv e) : Def5 E' r lv e := by
  intro x hx hr hk
  rcases mem_perm_cons hp' hx with rfl | hx
  · exfalso
    have hs := hw.2.1
    obtain ⟨-, -, hpar, hsub, -⟩ := servesKey_iff.1 hs.key
    have hrange : x.contract.range = e.contract.range := congrArg Key.range hk
    have hparams : x.contract.params = e.contract.params := congrArg Key.params hk
    have hpar' : e.contract.params = r.params := hpar
    have hdom : d.claim.domain = some (rangeOf r.params e.contract.range) := by
      rw [d.domain_eq, ← h.params, ← h.range, hrange, hparams, hpar']
    have hwf : (rangeOf r.params r.range).wellFormed = true := by
      have := hwr.1
      rw [qD_eq hs] at this
      exact this
    have hfar := far_false_of_sup hdom hsub hwf
    have hrd : (qR r lv).Reads d.claim := by
      have := (h.reads (qD e r lv)).1 hr
      rw [qD_eq hs] at this
      exact this
    apply href d.claim (head_mem_csD hp)
    rw [qD_eq hs]
    exact ⟨hrd, hst, (qR_elsewhere r lv _).trans hfar⟩
  · exact hdef x (tail_mem hp hx) hr hk

theorem refO_move {E E' evs : List (EvidD m I)} {d d' : EvidD m I} {r : EContract m I}
    (hp : E.Perm (d :: evs)) (hp' : E'.Perm (d' :: evs))
    (h : EnvVariant d d') (href : RefO E r) : RefO E' r := by
  intro x hx hst hi
  rcases mem_perm_cons hp' hx with rfl | hx
  · refine href d (hp.mem_iff.2 (List.mem_cons_self ..)) (h.status ▸ hst) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact h.handle.symm.trans hi.handle
    · exact h.conv.symm.trans hi.conv
    · exact h.errorDef.symm.trans hi.errorDef
    · exact h.params.symm.trans hi.params
    · rw [← h.accuracy]; exact hi.accuracy
    · rw [← h.farFrom]; exact hi.overlap
  · exact href x (tail_mem hp hx) hst hi

theorem refI_move {E E' evs : List (EvidD m I)} {d d' : EvidD m I} {r : EContract m I}
    (hp : E.Perm (d :: evs)) (hp' : E'.Perm (d' :: evs))
    (h : EnvVariant d d') (href : RefI E r) : RefI E' r := by
  intro x hx hst hs
  rcases mem_perm_cons hp' hx with rfl | hx
  · refine href d (hp.mem_iff.2 (List.mem_cons_self ..)) (h.status ▸ hst) ⟨?_, ?_, ?_⟩
    · rcases hs.handle with h1 | h1
      · exact .inl h1
      · exact .inr (h1.trans h.handle)
    · rcases hs.conv with h1 | h1
      · exact .inl h1
      · exact .inr (h1.trans h.conv)
    · have hk := hs.key
      have : servesKeyM .env r.key x.contract.key = servesKeyM .env r.key d.contract.key := by
        simp [servesKeyM, EContract.key, h.errorDef, h.accuracy, h.params, h.range] <;> rfl
      rw [this] at hk
      exact hk
  · exact href x (tail_mem hp hx) hst hs

section Moves

variable {E E' evs : List (EvidD m I)} {d d' : EvidD m I} {r : EContract m I} {lv : Level}

theorem W0_move (hp : E.Perm (d :: evs)) (hp' : E'.Perm (d' :: evs))
    (hst : d.claim.status = .refuted) (h : EnvVariant d d') : W0 E r lv → W0 E' r lv := fun hw => by
  obtain ⟨e, hwit, hdef, href, hwr⟩ := W0_normal.1 hw
  exact W0_normal.2 ⟨e, wit_move hp hp' hst hwit, def0_move hp hp' hst h hdef,
    ref0_move hp hp' h href, wr_move hp hp' h hwr⟩

theorem W5_move (hp : E.Perm (d :: evs)) (hp' : E'.Perm (d' :: evs))
    (hst : d.claim.status = .refuted) (h : EnvVariant d d') : W5 E r lv → W5 E' r lv :=
  fun ⟨e, hwit, hdef, href, hwr⟩ =>
    ⟨e, wit_move hp hp' hst hwit, def5_move hp hp' hst h hwit href hwr hdef,
      ref0_move hp hp' h href, wr_move hp hp' h hwr⟩

theorem W1_move (hp : E.Perm (d :: evs)) (hp' : E'.Perm (d' :: evs))
    (hst : d.claim.status = .refuted) (h : EnvVariant d d') : W1 E r lv → W1 E' r lv :=
  fun ⟨e, hwit, href, hwr⟩ =>
    ⟨e, wit_move hp hp' hst hwit, ref0_move hp hp' h href, wr_move hp hp' h hwr⟩

theorem W2o_move (hp : E.Perm (d :: evs)) (hp' : E'.Perm (d' :: evs))
    (hst : d.claim.status = .refuted) (h : EnvVariant d d') : W2o E r lv → W2o E' r lv :=
  fun ⟨e, hwit, href, hwr⟩ =>
    ⟨e, wit_move hp hp' hst hwit, refO_move hp hp' h href, wr_move hp hp' h hwr⟩

theorem W2_move (hp : E.Perm (d :: evs)) (hp' : E'.Perm (d' :: evs))
    (hst : d.claim.status = .refuted) (h : EnvVariant d d') : W2 E r lv → W2 E' r lv :=
  fun ⟨e, hwit, href, hwr⟩ =>
    ⟨e, wit_move hp hp' hst hwit, refI_move hp hp' h href, wr_move hp hp' h hwr⟩

end Moves

/-! Each `refuted_env_irrelevant_*` is stated for every list `E` holding the refuted record `d`
(at any position: `E` is a permutation of `d :: evs`), the same list `E'` with `withEnv d env` in
its place, every `env`, contract and level. -/

/-- **refuted_env_irrelevant_W0.** Replacing a refuted record's environment names leaves W0's
verdict unchanged. -/
theorem refuted_env_irrelevant_W0 (E E' evs : List (EvidD m I)) (d : EvidD m I)
    (hst : d.claim.status = .refuted) (env : List String) (hp : E.Perm (d :: evs))
    (hp' : E'.Perm (withEnv d env :: evs)) (r : EContract m I) (lv : Level) :
    W0 E r lv ↔ W0 E' r lv :=
  ⟨W0_move hp hp' hst (envVariant_withEnv d env), W0_move hp' hp hst (envVariant_withEnv d env).symm⟩

/-- **refuted_env_irrelevant_W5.** The same for W5. A changed key can stop `Def5` from reading
the record; `Ref0` then blocks instead, through the ask's well-formed range (re-review N-c). -/
theorem refuted_env_irrelevant_W5 (E E' evs : List (EvidD m I)) (d : EvidD m I)
    (hst : d.claim.status = .refuted) (env : List String) (hp : E.Perm (d :: evs))
    (hp' : E'.Perm (withEnv d env :: evs)) (r : EContract m I) (lv : Level) :
    W5 E r lv ↔ W5 E' r lv :=
  ⟨W5_move hp hp' hst (envVariant_withEnv d env), W5_move hp' hp hst (envVariant_withEnv d env).symm⟩

/-- **refuted_env_irrelevant_W1.** -/
theorem refuted_env_irrelevant_W1 (E E' evs : List (EvidD m I)) (d : EvidD m I)
    (hst : d.claim.status = .refuted) (env : List String) (hp : E.Perm (d :: evs))
    (hp' : E'.Perm (withEnv d env :: evs)) (r : EContract m I) (lv : Level) :
    W1 E r lv ↔ W1 E' r lv :=
  ⟨W1_move hp hp' hst (envVariant_withEnv d env), W1_move hp' hp hst (envVariant_withEnv d env).symm⟩

/-- **refuted_env_irrelevant_W2o.** -/
theorem refuted_env_irrelevant_W2o (E E' evs : List (EvidD m I)) (d : EvidD m I)
    (hst : d.claim.status = .refuted) (env : List String) (hp : E.Perm (d :: evs))
    (hp' : E'.Perm (withEnv d env :: evs)) (r : EContract m I) (lv : Level) :
    W2o E r lv ↔ W2o E' r lv :=
  ⟨W2o_move hp hp' hst (envVariant_withEnv d env),
    W2o_move hp' hp hst (envVariant_withEnv d env).symm⟩

/-- **refuted_env_irrelevant_W2.** -/
theorem refuted_env_irrelevant_W2 (E E' evs : List (EvidD m I)) (d : EvidD m I)
    (hst : d.claim.status = .refuted) (env : List String) (hp : E.Perm (d :: evs))
    (hp' : E'.Perm (withEnv d env :: evs)) (r : EContract m I) (lv : Level) :
    W2 E r lv ↔ W2 E' r lv :=
  ⟨W2_move hp hp' hst (envVariant_withEnv d env), W2_move hp' hp hst (envVariant_withEnv d env).symm⟩

end Invariance

/-! ## (a) The encoded controls (§5.3) -/

/-- RENC: the refutation at 93624 recorded under the location names of `GCG`. -/
def rencR : Evid scale W :=
  runE (ct hFixed (.within 2) 93624 93624 (locNames GCG)) idF wfW (st := .refuted)
def rencL : List (EvidD scale W) := toDs [krefE, rencR]

theorem cell3_RENC_W2 : ¬ W2 rencL krefReq .tested :=
  not_W2_of_refuted (d := rencR.toD) (by simp [rencL, toDs]) rfl
    ⟨.inr rfl, .inr rfl, by decide +kernel⟩
theorem cell3_RENC_W2o : ¬ W2o rencL krefReq .tested := fun h => cell3_RENC_W2 (chain_W2o_W2 h)
theorem cell3_RENC_W1 : ¬ W1 rencL krefReq .tested := fun h => cell3_RENC_W2o (chain_W1_W2o h)
theorem cell3_RENC_W5 : ¬ W5 rencL krefReq .tested := fun h => cell3_RENC_W1 (chain_W5_W1 h)
theorem cell3_RENC_W0 : ¬ W0 rencL krefReq .tested := fun h => cell3_RENC_W5 (chain_W0_W5 h)

/-- WKLOC: a weaker tested record of `fixed` under the location names of `GGG`. -/
def wklocD : Evid scale W := runE (ct hFixed (.within 2) 0 65535 (locNames GGG)) idF wfW
def wklocL : List (EvidD scale W) := toDs [r4E, wklocD]
def wklocReq : EContract scale W := ct hFixed (.within 2) 0 65535

theorem cell3_WKLOCP_W0 : ¬ W0 wklocL wklocReq .proven := not_admit_of (by decide +kernel)
theorem cell3_WKLOCP_W5 : W5 wklocL wklocReq .proven :=
  ⟨r4E.toD, wit_of (by simp [wklocL, toDs]) rfl rfl (by decide +kernel),
    def5_iff.2 (by decide +kernel), ref0_iff.2 (by decide +kernel), wr_iff.2 (by decide +kernel)⟩
theorem cell3_WKLOCP_W1 : W1 wklocL wklocReq .proven := chain_W5_W1 cell3_WKLOCP_W5
theorem cell3_WKLOCP_W2o : W2o wklocL wklocReq .proven := chain_W1_W2o cell3_WKLOCP_W1
theorem cell3_WKLOCP_W2 : W2 wklocL wklocReq .proven := chain_W2o_W2 cell3_WKLOCP_W2o

theorem cell3_WKLOCT_W0 : ¬ W0 wklocL wklocReq .tested := not_admit_of (by decide +kernel)
theorem cell3_WKLOCT_W5 : W5 wklocL wklocReq .tested :=
  ⟨r4E.toD, wit_of (by simp [wklocL, toDs]) rfl rfl (by decide +kernel),
    def5_iff.2 (by decide +kernel), ref0_iff.2 (by decide +kernel), wr_iff.2 (by decide +kernel)⟩
theorem cell3_WKLOCT_W1 : W1 wklocL wklocReq .tested := chain_W5_W1 cell3_WKLOCT_W5
theorem cell3_WKLOCT_W2o : W2o wklocL wklocReq .tested := chain_W1_W2o cell3_WKLOCT_W1
theorem cell3_WKLOCT_W2 : W2 wklocL wklocReq .tested := chain_W2o_W2 cell3_WKLOCT_W2o

/-- RENC's ask is false (`required_false`), and its refutation is genuine. -/
theorem truth3_RENC : ¬ krefReq.Holds ∧ ¬ rencR.contract.Holds :=
  ⟨required_false.2.1,
    not_holds_at (93624 : BitVec 32) ⟨⟨by decide, by decide⟩, trivial⟩
      (show ¬ ((fixedImpl 93624).toNat ≤ scale 93624 + 2 ∧
        scale 93624 ≤ (fixedImpl 93624).toNat + 2) by decide +kernel)⟩

/-- WKLOCP's and WKLOCT's ask is true (`fixed_holds`). -/
theorem truth3_WKLOC : wklocReq.Holds := fixed_holds (by decide)

/-! ## (b) Location-aware refutation rules (§3.4 (b), amendment §7) -/

/-- A refutation: the summary and per-stage record of its run, the run, the point, the bound. -/
structure RRec where
  summary : Loc
  stages : Option Assign
  run : Run
  x : Nat
  b : Nat
  deriving DecidableEq, Repr

/-- The refutation is genuine: the run's error at the point exceeds the bound. -/
abbrev RRec.Genuine (r : RRec) : Prop := r.b < err r.run.actual r.x

/-- A request: its scope, its summary, its bound. -/
structure RReq where
  scope : Scope
  summary : Loc
  bound : Nat
  deriving DecidableEq, Repr

def RReq.True (q : RReq) : Prop := q.scope.Holds q.bound

/-- The refutation is about a contract the request implies. -/
def About (r : RRec) (q : RReq) : Bool := decide (q.bound ≤ r.b) && decide (r.x ∈ R)

/-- `Blind`: location is ignored. -/
def Blind (r : RRec) (q : RReq) : Bool := About r q

/-- `Known` for a relation `rel` between the refutation's assignment and the request's. -/
def KnownBy (rel : Assign → Assign → Bool) (r : RRec) (q : RReq) : Bool :=
  About r q &&
    match q.scope, r.stages with
    | .all, _ => true
    | _, none => true
    | .only σu, some σr => rel σr σu

def KnownL1 (r : RRec) (q : RReq) : Bool := KnownBy (fun a b => decide (a = b)) r q

def KnownL2 (d : Dep) (r : RRec) (q : RReq) : Bool := KnownBy (agree d.D) r q

/-! ### The controls -/

def rSAME : RRec := ⟨.gpu, some GGG, ⟨.gpu, GGG⟩, 1, 0⟩
def qSAME : RReq := ⟨.only GGG, .gpu, 0⟩
def rNONDEP : RRec := ⟨.gpu, some CGG, ⟨.gpu, CGG⟩, 1, 0⟩
def qNONDEP : RReq := ⟨.only GGG, .gpu, 0⟩
def rDEP : RRec := ⟨.gpu, some GGC, ⟨.gpu, GGC⟩, 63, 1⟩
def qDEP : RReq := ⟨.only GGG, .gpu, 1⟩
def rALL : RRec := ⟨.gpu, some GGC, ⟨.gpu, GGC⟩, 63, 1⟩
def qALL : RReq := ⟨.all, .gpu, 1⟩
def rSUMMARY : RRec := ⟨.gpu, none, ⟨.gpu, CCC⟩, 63, 3⟩
def qSUMMARY : RReq := ⟨.only CCC, .cpu, 3⟩

/-! ### Cells (B = `true`, — = `false`) -/

theorem cell3_RSAME_Blind : Blind rSAME qSAME = true := by decide +kernel
theorem cell3_RSAME_KnownL1 : KnownL1 rSAME qSAME = true := by decide +kernel
theorem cell3_RSAME_KnownL2 : KnownL2 dep0 rSAME qSAME = true := by decide +kernel
theorem cell3_RNONDEP_Blind : Blind rNONDEP qNONDEP = true := by decide +kernel
theorem cell3_RNONDEP_KnownL1 : KnownL1 rNONDEP qNONDEP = false := by decide +kernel
theorem cell3_RNONDEP_KnownL2 : KnownL2 dep0 rNONDEP qNONDEP = true := by decide +kernel
theorem cell3_RDEP_Blind : Blind rDEP qDEP = true := by decide +kernel
theorem cell3_RDEP_KnownL1 : KnownL1 rDEP qDEP = false := by decide +kernel
theorem cell3_RDEP_KnownL2 : KnownL2 dep0 rDEP qDEP = false := by decide +kernel
theorem cell3_RALL_Blind : Blind rALL qALL = true := by decide +kernel
theorem cell3_RALL_KnownL1 : KnownL1 rALL qALL = true := by decide +kernel
theorem cell3_RALL_KnownL2 : KnownL2 dep0 rALL qALL = true := by decide +kernel
theorem cell3_RSUMMARY_Blind : Blind rSUMMARY qSUMMARY = true := by decide +kernel
theorem cell3_RSUMMARY_KnownL1 : KnownL1 rSUMMARY qSUMMARY = true := by decide +kernel
theorem cell3_RSUMMARY_KnownL2 : KnownL2 dep0 rSUMMARY qSUMMARY = true := by decide +kernel

/-! ### Truths (from `exec`) -/

theorem truth3_RSAME : rSAME.Genuine ∧ ¬ qSAME.True := by
  refine ⟨by decide +kernel, ?_⟩
  show ¬ maxErr GGG ≤ 0; decide +kernel
theorem truth3_RNONDEP : rNONDEP.Genuine ∧ ¬ qNONDEP.True := by
  refine ⟨by decide +kernel, ?_⟩
  show ¬ maxErr GGG ≤ 0; decide +kernel
theorem truth3_RDEP : rDEP.Genuine ∧ qDEP.True := by
  refine ⟨by decide +kernel, ?_⟩
  show maxErr GGG ≤ 1; decide +kernel
theorem truth3_RALL : rALL.Genuine ∧ ¬ qALL.True := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have : maxErr GGC ≤ 1 := h GGC
  revert this; decide +kernel
theorem truth3_RSUMMARY : rSUMMARY.Genuine ∧ ¬ qSUMMARY.True := by
  refine ⟨by decide +kernel, ?_⟩
  show ¬ maxErr CCC ≤ 3; decide +kernel

/-! ### Properties -/

theorem about_iff {r : RRec} {q : RReq} : About r q = true ↔ q.bound ≤ r.b ∧ r.x ∈ R := by
  simp [About]

/-- **refute_transfer.** A genuine refutation at `σ_r` of an implied contract refutes the request
at every `σ_u` that agrees with `σ_r` on a proved dependency set. -/
theorem refute_transfer {D : List Stage} (hD : DependsOnly D) {σr σu : Assign} {x b bound : Nat}
    (hag : agree D σr σu = true) (hx : x ∈ R) (hg : b < err σr x) (hb : bound ≤ b) :
    ¬ maxErr σu ≤ bound := by
  intro h
  have he : err σu x = err σr x := by unfold err; rw [hD σr σu hag x hx]
  have := err_le_maxErr (σ := σu) hx
  omega

/-- A refutation's per-stage record is that of its run. -/
abbrev RRec.WF (r : RRec) : Prop := r.stages = none ∨ r.stages = some r.run.actual

/-- **Bloc_KnownL2.** For a proved dependency set, `Known L2` blocks every genuine refutation of
an implied contract whose assignment agrees with the request's on it, and every such request is
false. -/
theorem Bloc_KnownL2 (d : Dep) {r : RRec} {q : RReq} (hwf : r.WF) (hg : r.Genuine)
    (hab : About r q = true) {σr σu : Assign} (hr : r.stages = some σr) (hq : q.scope = .only σu)
    (hag : agree d.D σr σu = true) : KnownL2 d r q = true ∧ ¬ q.True := by
  refine ⟨by simp [KnownL2, KnownBy, hab, hr, hq, hag], ?_⟩
  have hσ : σr = r.run.actual := by
    rcases hwf with h | h <;> rw [hr] at h
    · cases h
    · exact Option.some.inj h
  obtain ⟨hb, hx⟩ := about_iff.1 hab
  intro ht
  have ht' : maxErr σu ≤ q.bound := by unfold RReq.True at ht; rw [hq] at ht; exact ht
  subst hσ
  exact refute_transfer d.ok hag hx hg hb ht'

/-- **Bloc_KnownL1_fails.** `Known L1` misses RNONDEP, whose counterexample provably transfers. -/
theorem Bloc_KnownL1_fails : KnownL1 rNONDEP qNONDEP = false ∧ rNONDEP.Genuine ∧
    ¬ qNONDEP.True ∧ agree dep0.D CGG GGG = true :=
  ⟨cell3_RNONDEP_KnownL1, truth3_RNONDEP.1, truth3_RNONDEP.2, by decide +kernel⟩

/-- **Bindep_Known.** A scope-`all` request is blocked by every refutation of an implied contract
under both location-aware rules, whatever the refutation's location; a genuine one makes the
request false. -/
theorem Bindep_Known (d : Dep) {r : RRec} {q : RReq} (hq : q.scope = .all)
    (hab : About r q = true) :
    KnownL1 r q = true ∧ KnownL2 d r q = true ∧ (r.Genuine → ¬ q.True) := by
  refine ⟨by simp [KnownL1, KnownBy, hab, hq], by simp [KnownL2, KnownBy, hab, hq], ?_⟩
  intro hg ht
  have ht' : ∀ σ, maxErr σ ≤ q.bound := by unfold RReq.True at ht; rw [hq] at ht; exact ht
  obtain ⟨hb, hx⟩ := about_iff.1 hab
  have := err_le_maxErr (σ := r.run.actual) hx
  have := ht' r.run.actual
  unfold RRec.Genuine at hg
  omega

theorem knownBy_mono {rel rel' : Assign → Assign → Bool}
    (h : ∀ a b, rel a b = true → rel' a b = true) (r : RRec) (q : RReq) :
    KnownBy rel r q = true → KnownBy rel' r q = true := by
  unfold KnownBy
  simp only [Bool.and_eq_true]
  rintro ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  split at h2 <;> simp_all

/-- **chain_KnownL1_KnownL2.** [proof], by definition. -/
theorem chain_KnownL1_KnownL2 (d : Dep) (r : RRec) (q : RReq) :
    KnownL1 r q = true → KnownL2 d r q = true :=
  knownBy_mono (fun a b h => by rw [of_decide_eq_true h]; exact agree_refl _ _) r q

/-- **chain_KnownL2_Blind.** [proof], by definition. -/
theorem chain_KnownL2_Blind (d : Dep) (r : RRec) (q : RReq) :
    KnownL2 d r q = true → Blind r q = true := by
  unfold KnownL2 KnownBy Blind
  simp only [Bool.and_eq_true]
  exact fun h => h.1

theorem strict_KnownL1_KnownL2 : KnownL2 dep0 rNONDEP qNONDEP = true ∧
    KnownL1 rNONDEP qNONDEP = false := ⟨cell3_RNONDEP_KnownL2, cell3_RNONDEP_KnownL1⟩

theorem strict_KnownL2_Blind : Blind rDEP qDEP = true ∧ KnownL2 dep0 rDEP qDEP = false ∧
    qDEP.True := ⟨cell3_RDEP_Blind, cell3_RDEP_KnownL2, truth3_RDEP.2⟩

/-- **KnownL2_univ_iff_KnownL1.** With every stage depended on, `Known L2` is `Known L1`. -/
theorem KnownL2_univ_iff_KnownL1 (d : Dep) (hd : d.D = allStages) (r : RRec) (q : RReq) :
    KnownL2 d r q = KnownL1 r q := by
  unfold KnownL2 KnownL1
  rw [hd]
  have : agree allStages = fun a b => decide (a = b) := by
    funext a b; exact agree_all a b
  rw [this]

/-! ### Mutants of Q3 (b) -/

/-- `MnoScope`: `Known L2` without the scope-`all` clause, reading a scope-`all` request at the
deployment `σdep`. -/
def MnoScope (D : List Stage) (σdep : Assign) (r : RRec) (q : RReq) : Bool :=
  About r q &&
    match r.stages with
    | none => true
    | some σr =>
      agree D σr (match q.scope with
        | .all => σdep
        | .only σ => σ)

/-- `MsummarySkip`: a summary-only refutation blocks only when its summary is the request's. -/
def MsummarySkip (D : List Stage) (r : RRec) (q : RReq) : Bool :=
  About r q &&
    match q.scope, r.stages with
    | .all, _ => true
    | _, none => decide (r.summary = q.summary)
    | .only σu, some σr => agree D σr σu

/-- **kill_MnoScope.** Over the 8 deployments, the mutant blocks RALL only at GGC and CGC, while
RALL is false; the real `Known L2` blocks it. -/
theorem kill_MnoScope : allAssign.filter (fun σ => MnoScope dep0.D σ rALL qALL) = [GGC, CGC] ∧
    KnownL2 dep0 rALL qALL = true ∧ ¬ qALL.True :=
  ⟨by decide +kernel, cell3_RALL_KnownL2, truth3_RALL.2⟩

/-- **kill_MsummarySkip.** RSUMMARY (summary `gpu`, request `cpu`) is not blocked by the mutant
while false; the real `Known L2` blocks it. -/
theorem kill_MsummarySkip : MsummarySkip dep0.D rSUMMARY qSUMMARY = false ∧
    KnownL2 dep0 rSUMMARY qSUMMARY = true ∧ ¬ qSUMMARY.True :=
  ⟨by decide +kernel, cell3_RSUMMARY_KnownL2, truth3_RSUMMARY.2⟩

/-! ## Vacuity (§8) -/

/-- **inst_L2.** NONDEP is admitted by L2 with a dependency set that is not every stage. -/
theorem inst_L2 : AdmitL L2f nondepRecs nondepReq = true ∧ dep0.D ≠ allStages :=
  ⟨cell1_NONDEP_L2, by decide⟩

/-- **inst_L3.** TRANSFER uses δ = 1 > 0, and L2 alone refuses it. -/
theorem inst_L3 : AdmitL L3f transferRecs transferReq = true ∧
    AdmitL L2f transferRecs transferReq = false ∧ tr0.δ = 1 :=
  ⟨cell1_TRANSFER_L3, cell1_TRANSFER_L2, rfl⟩

/-- **inst_proofAll.** PROOFALL's bound is attained at GGC. -/
theorem inst_proofAll : maxErr GGC = 4 ∧ proofAllP.acc = 4 := ⟨by decide +kernel, rfl⟩

/-- **inst_refute_transfer.** RNONDEP instantiates `refute_transfer` with `σ_r ≠ σ_u`. -/
theorem inst_refute_transfer : CGG ≠ GGG ∧ ¬ maxErr GGG ≤ 0 :=
  ⟨by decide, refute_transfer dep0.ok (σr := CGG) (σu := GGG) (x := 1) (b := 0)
    (by decide +kernel) (by decide) (by decide +kernel) (Nat.le_refl _)⟩

end EvidenceContracts.Location
