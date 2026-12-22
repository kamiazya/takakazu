import EvidenceContracts.Controls

/-!
# Alternatives to the weakest-record rule: the rules, the mutants and the chain

Pre-registration: `PREREG-WEAKEST.md` §2, as amended by `PREREG-WEAKEST-AMEND.md` §1, §2 and §5.
Every rule runs on scheme D's records (`EvidD`, ids `cidR`). For a witness `e`, `qD e r lv` is the
product requirement of the ask for `r` that reads `e`'s claim (`qOf`), and `csD evs` the claims at
hand. A rule is `∃ e, Wit e ∧ … ∧ WR e`; the rules differ only in what a second record can do.

* `W0` is `AdmitD` itself (the product's rule); `W0_normal` is its normal form.
* `W5` keeps the weakest-record test only between records with the witness's `Key`.
* `W1` keeps only the product's refutations.
* `W2o` blocks on a refutation of a contract `r` implies on every row but range and environment,
  whose range overlaps the ask's.
* `W2` blocks on a refutation of a contract `r` implies (`ServesM .env`).
* `W3` and `W3r` are the two readings of "the strongest serving record".

Nothing here changes the product's rule: these are research definitions over its types.
-/

namespace EvidenceContracts.Weakest

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence

variable {α : Type} {m : α → Nat} {I : Interface α}

/-- A rule: admission of a contract at a level from D's records. -/
abbrev Rule (m : α → Nat) (I : Interface α) : Type :=
  List (EvidD m I) → EContract m I → Level → Prop

/-- The product requirement of the ask for `r` that reads `e`'s claim. -/
abbrev qD (e : EvidD m I) (r : EContract m I) (lv : Level) : Assurance.Requirement :=
  qOf e.toEvid r lv

/-- The claims at hand. -/
abbrev csD (evs : List (EvidD m I)) : List Assurance.Claim := claimsOf (evs.map (·.toEvid))

/-- The product's condition of `SatisfiedAllowing` on a claim, for the ask read through `e`. -/
abbrev G (e : EvidD m I) (r : EContract m I) (lv : Level) (c : Assurance.Claim) : Prop :=
  goodFor (qD e r lv) r.env c = true

/-! ## The shared pieces (amendment §1) -/

def Wit (evs : List (EvidD m I)) (r : EContract m I) (lv : Level) (e : EvidD m I) : Prop :=
  e ∈ evs ∧ Serves e.contract r ∧ (qD e r lv).Supports e.claim ∧ G e r lv e.claim

/-- The weakest-record test over the witness's range. -/
def Def0 (evs : List (EvidD m I)) (r : EContract m I) (lv : Level) (e : EvidD m I) : Prop :=
  ∀ d ∈ csD evs, (qD e r lv).Reads d → d.sameRange e.claim = true → G e r lv d

/-- No product refutation applies (`elsewhere` reads the ask's range). -/
def Ref0 (evs : List (EvidD m I)) (r : EContract m I) (lv : Level) (e : EvidD m I) : Prop :=
  ∀ c ∈ csD evs, ¬ (qD e r lv).Refutes c

def WR (evs : List (EvidD m I)) (r : EContract m I) (lv : Level) (e : EvidD m I) : Prop :=
  (qD e r lv).WellRanged (csD evs)

/-- The weakest-record test between records with the witness's `Key` only. -/
def Def5 (evs : List (EvidD m I)) (r : EContract m I) (lv : Level) (e : EvidD m I) : Prop :=
  ∀ d ∈ evs, (qD e r lv).Reads d.claim → d.contract.key = e.contract.key → G e r lv d.claim

/-- The ask's range is provably elsewhere than the claim's: the product's `elsewhere`, on the
ask's range. -/
def farFrom (r : EContract m I) (c : Assurance.Claim) : Bool :=
  match c.domain with
  | some E => (rangeOf r.params r.range).disjoint E
  | none => false

/-- `r` implies `d`'s contract on every row but range and environment, and the ranges overlap. -/
structure ImplO (r : EContract m I) (d : EvidD m I) : Prop where
  handle : d.contract.handle = r.handle
  conv : d.contract.conv = r.conv
  errorDef : d.contract.errorDef = r.errorDef
  params : d.contract.params = r.params
  accuracy : r.accuracy.implies d.contract.accuracy = true
  overlap : farFrom r d.claim = false

def RefO (evs : List (EvidD m I)) (r : EContract m I) : Prop :=
  ∀ d ∈ evs, d.claim.status = .refuted → ¬ ImplO r d

def RefI (evs : List (EvidD m I)) (r : EContract m I) : Prop :=
  ∀ d ∈ evs, d.claim.status = .refuted → ¬ ServesM .env r d.contract

/-! ## The rules -/

def W0b (evs : List (EvidD m I)) (r : EContract m I) (lv : Level) (e : EvidD m I) : Prop :=
  Wit evs r lv e ∧ Def0 evs r lv e ∧ Ref0 evs r lv e ∧ WR evs r lv e
def W5b (evs : List (EvidD m I)) (r : EContract m I) (lv : Level) (e : EvidD m I) : Prop :=
  Wit evs r lv e ∧ Def5 evs r lv e ∧ Ref0 evs r lv e ∧ WR evs r lv e
def W1b (evs : List (EvidD m I)) (r : EContract m I) (lv : Level) (e : EvidD m I) : Prop :=
  Wit evs r lv e ∧ Ref0 evs r lv e ∧ WR evs r lv e
def W2ob (evs : List (EvidD m I)) (r : EContract m I) (lv : Level) (e : EvidD m I) : Prop :=
  Wit evs r lv e ∧ RefO evs r ∧ WR evs r lv e
def W2b (evs : List (EvidD m I)) (r : EContract m I) (lv : Level) (e : EvidD m I) : Prop :=
  Wit evs r lv e ∧ RefI evs r ∧ WR evs r lv e

/-- **W0**, the current rule: scheme D's admission. -/
def W0 : Rule m I := fun evs r lv => AdmitD evs r lv
/-- **W5**, same-proposition weakest. -/
def W5 : Rule m I := fun evs r lv => ∃ e, W5b evs r lv e
/-- **W1**, refutation-only defeat. -/
def W1 : Rule m I := fun evs r lv => ∃ e, W1b evs r lv e
/-- **W2o**, implied refutation over an overlap. -/
def W2o : Rule m I := fun evs r lv => ∃ e, W2ob evs r lv e
/-- **W2**, implied refutation. -/
def W2 : Rule m I := fun evs r lv => ∃ e, W2b evs r lv e

/-- The serving records (amendment §1, X4). -/
def Srv (evs : List (EvidD m I)) (r : EContract m I) (lv : Level) (d : EvidD m I) : Prop :=
  d ∈ evs ∧ Serves d.contract r ∧ (qD d r lv).Supports d.claim

/-- **W3**: some maximal serving record (under `≤` on `Status`) meets `G`, and no product
refutation applies. -/
def W3 : Rule m I := fun evs r lv =>
  ∃ e, Srv evs r lv e ∧
    (¬ ∃ d, Srv evs r lv d ∧ e.claim.status ≤ d.claim.status ∧ e.claim.status ≠ d.claim.status) ∧
    G e r lv e.claim ∧ Ref0 evs r lv e ∧ WR evs r lv e

/-- **W3r**, the other reading: the witness is maximal among every record the ask reads over the
witness's range, serving or not. -/
def W3r : Rule m I := fun evs r lv =>
  ∃ e, Wit evs r lv e ∧
    (¬ ∃ d ∈ evs, (qD e r lv).Reads d.claim ∧ d.claim.sameRange e.claim = true ∧
      e.claim.status ≤ d.claim.status ∧ e.claim.status ≠ d.claim.status) ∧
    Ref0 evs r lv e ∧ WR evs r lv e

/-! ## Classes of an added record (amendment §3): predicates on `(r, d)` alone -/

/-- The product's `Refutes` without its status conjunct, for the id `cidR` of `r`. -/
def ReadRef (r : EContract m I) (d : EvidD m I) : Prop :=
  d.claim.id = cidR r.key ∧ d.claim.subject = some r.handle.subject ∧ farFrom r d.claim = false

def ClassU (d : EvidD m I) : Prop := d.claim.status ≠ .refuted
def ClassL (r : EContract m I) (d : EvidD m I) : Prop :=
  d.claim.status = .refuted ∧ ServesM .env r d.contract
/-- L″. -/
def ClassL2 (r : EContract m I) (d : EvidD m I) : Prop :=
  d.claim.status = .refuted ∧ ImplO r d ∧ ¬ ServesM .env r d.contract
/-- L′. -/
def ClassL1 (r : EContract m I) (d : EvidD m I) : Prop :=
  d.claim.status = .refuted ∧ ReadRef r d ∧ ¬ ImplO r d

/-! ## Mutants (amendment §5), each one clause away from the rule it mutates -/

/-- M-C1 (of W1): the condition ignores the level. -/
def MC1 : Rule m I := fun evs r lv =>
  ∃ e, (e ∈ evs ∧ Serves e.contract r ∧ (qD e r lv).Supports e.claim ∧
      e.claim.carried.all (· ∈ r.env) = true) ∧ Ref0 evs r lv e ∧ WR evs r lv e
/-- M-C2/C4 (of W1): `Serves` replaced by `True`. -/
def MC2 : Rule m I := fun evs r lv =>
  ∃ e, (e ∈ evs ∧ True ∧ (qD e r lv).Supports e.claim ∧ G e r lv e.claim) ∧ Ref0 evs r lv e ∧
    WR evs r lv e
/-- M-C3 (of W1): `WR` dropped. -/
def MC3 : Rule m I := fun evs r lv => ∃ e, Wit evs r lv e ∧ Ref0 evs r lv e
/-- M-env (of W1): `Serves` → `ServesM .env`, and the condition without the names check. -/
def Menv : Rule m I := fun evs r lv =>
  ∃ e, (e ∈ evs ∧ ServesM .env e.contract r ∧ (qD e r lv).Supports e.claim ∧
      (qD e r lv).required ≤ e.claim.status) ∧ Ref0 evs r lv e ∧ WR evs r lv e
/-- M-B1 (of W1): `Ref0` dropped. -/
def MB1 : Rule m I := fun evs r lv => ∃ e, Wit evs r lv e ∧ WR evs r lv e
/-- M-B2 (of W2): the range row requires equal ranges. -/
def MB2 : Rule m I := fun evs r lv =>
  ∃ e, Wit evs r lv e ∧
    (∀ d ∈ evs, d.claim.status = .refuted →
      ¬ (ServesM .env r d.contract ∧ d.contract.range = r.range)) ∧ WR evs r lv e

/-- `ImplO` with the convention's label in place of the convention function. -/
structure ImplOk (r : EContract m I) (d : EvidD m I) : Prop where
  handle : d.contract.handle = r.handle
  convName : d.contract.convName = r.convName
  errorDef : d.contract.errorDef = r.errorDef
  params : d.contract.params = r.params
  accuracy : r.accuracy.implies d.contract.accuracy = true
  overlap : farFrom r d.claim = false

/-- W2k (of W2o): decided on the label instead of the convention function. -/
def W2k : Rule m I := fun evs r lv =>
  ∃ e, Wit evs r lv e ∧ (∀ d ∈ evs, d.claim.status = .refuted → ¬ ImplOk r d) ∧ WR evs r lv e

/-- `ImplO` without the overlap conjunct. -/
structure ImplNoOv (r : EContract m I) (d : EvidD m I) : Prop where
  handle : d.contract.handle = r.handle
  conv : d.contract.conv = r.conv
  errorDef : d.contract.errorDef = r.errorDef
  params : d.contract.params = r.params
  accuracy : r.accuracy.implies d.contract.accuracy = true

/-- M-overlap (of W2o): without the overlap conjunct. -/
def Moverlap : Rule m I := fun evs r lv =>
  ∃ e, Wit evs r lv e ∧ (∀ d ∈ evs, d.claim.status = .refuted → ¬ ImplNoOv r d) ∧ WR evs r lv e
/-- M-envrow (of W2): the environment row restored (`Serves` instead of `ServesM .env`). -/
def Menvrow : Rule m I := fun evs r lv =>
  ∃ e, Wit evs r lv e ∧ (∀ d ∈ evs, d.claim.status = .refuted → ¬ Serves r d.contract) ∧
    WR evs r lv e
/-- M-A1: W1 with `Def0` restored. -/
def MA1 : Rule m I := fun evs r lv =>
  ∃ e, Wit evs r lv e ∧ Def0 evs r lv e ∧ Ref0 evs r lv e ∧ WR evs r lv e
/-- M-A2: W2 with `Def0` restored. -/
def MA2 : Rule m I := fun evs r lv =>
  ∃ e, Wit evs r lv e ∧ Def0 evs r lv e ∧ RefI evs r ∧ WR evs r lv e
/-- M-A3: W2o with `Def0` restored. -/
def MA3 : Rule m I := fun evs r lv =>
  ∃ e, Wit evs r lv e ∧ Def0 evs r lv e ∧ RefO evs r ∧ WR evs r lv e
/-- M-D (of W1): the witness's range must equal the ask's. -/
def MD : Rule m I := fun evs r lv =>
  ∃ e, Wit evs r lv e ∧ e.contract.range = r.range ∧ Ref0 evs r lv e ∧ WR evs r lv e

/-! ## Helpers: the product requirement under D's ids -/

/-- D's requirement for `r`: the id is `cidR` of `r`'s key. -/
def qR (r : EContract m I) (lv : Level) : Assurance.Requirement :=
  { claim := cidR r.key, required := lv.toStatus, subject := some r.handle.subject,
    domain := some (rangeOf r.params r.range) }

theorem qD_eq {e : EvidD m I} {r : EContract m I} {lv : Level} (h : Serves e.contract r) :
    qD e r lv = qR r lv := by
  have hid : e.claim.id = cidR r.key := e.id_eq.trans (cidR_of_serves h)
  unfold qD qOf askFor qR
  rw [hid]
  rfl

theorem qR_elsewhere (r : EContract m I) (lv : Level) (c : Assurance.Claim) :
    (qR r lv).elsewhere c = farFrom r c := by
  unfold Assurance.Requirement.elsewhere farFrom qR
  cases c.domain <;> rfl

theorem mem_csD {evs : List (EvidD m I)} {c : Assurance.Claim} :
    c ∈ csD evs ↔ ∃ d ∈ evs, d.claim = c := by
  simp [csD, claimsOf]

theorem claim_mem_csD {evs : List (EvidD m I)} {d : EvidD m I} (h : d ∈ evs) :
    d.claim ∈ csD evs :=
  mem_csD.2 ⟨d, h, rfl⟩

theorem cidR_eq_of_rows {d r : EContract m I} (hs : d.handle.subject = r.handle.subject)
    (he : d.errorDef = r.errorDef) (hp : d.params = r.params) : cidR d.key = cidR r.key := by
  simp only [cidR, EContract.key, hs, he, hp]

theorem reads_of_rows {d : EvidD m I} {r : EContract m I} {lv : Level}
    (hh : d.contract.handle = r.handle) (he : d.contract.errorDef = r.errorDef)
    (hp : d.contract.params = r.params) : (qR r lv).Reads d.claim :=
  ⟨d.id_eq.trans (cidR_eq_of_rows (congrArg Handle.subject hh) he hp),
    by rw [d.subject_eq, hh]; rfl⟩

theorem refutes_of_implO {d : EvidD m I} {r : EContract m I} {lv : Level}
    (hst : d.claim.status = .refuted) (h : ImplO r d) : (qR r lv).Refutes d.claim :=
  ⟨reads_of_rows h.handle h.errorDef h.params, hst, (qR_elsewhere r lv _).trans h.overlap⟩

theorem servesKeyM_env {e r : Key} (h : servesKeyM .env e r = true) :
    e.errorDef = r.errorDef ∧ e.accuracy.implies r.accuracy = true ∧ e.params = r.params ∧
      intervalsSub r.range e.range = true := by
  simp only [servesKeyM, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := h
  exact ⟨h1.resolve_left (by decide), h2.resolve_left (by decide), h3, h4.resolve_left (by decide)⟩

theorem rangeOf_sub : ∀ (ps : List String) {a b : List Assurance.Interval},
    intervalsSub a b = true → (rangeOf ps a).sub (rangeOf ps b) = true
  | [], _, _, _ => by simp [rangeOf, Assurance.Domain.sub]
  | _ :: _, [], [], _ => by simp [rangeOf, Assurance.Domain.sub]
  | _ :: _, [], _ :: _, h => by simp [intervalsSub] at h
  | _ :: _, _ :: _, [], h => by simp [intervalsSub] at h
  | p :: ps, i :: a, j :: b, h => by
    simp only [intervalsSub, Bool.and_eq_true] at h
    have ih := rangeOf_sub ps h.2
    simp only [rangeOf, Assurance.Domain.sub, List.all_eq_true, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
    intro q hq
    rw [List.zip_cons_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨(p, i), by simp, rfl, h.1⟩
    · obtain ⟨x, hx, hx1, hx2⟩ := ih q hq
      exact ⟨x, by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hx, hx1, hx2⟩

theorem not_far_of_sub {r : EContract m I} {c : Assurance.Claim} {a : List Assurance.Interval}
    (hd : c.domain = some (rangeOf r.params a)) (hsub : intervalsSub a r.range = true)
    (hwf : Assurance.Domain.wellFormedOpt c.domain = true) : farFrom r c = false := by
  have hwf' : (rangeOf r.params a).wellFormed = true := by rw [hd] at hwf; exact hwf
  obtain ⟨x, hx⟩ := Assurance.Domain.exists_holds_of_wellFormed hwf'
  simp only [farFrom, hd]
  cases hdis : (rangeOf r.params r.range).disjoint (rangeOf r.params a)
  · rfl
  · exact (Assurance.Domain.disjoint_sound hdis
      ⟨x, Assurance.Domain.sub_sound (rangeOf_sub r.params hsub) x hx, hx⟩).elim

theorem implO_of_servesM {r : EContract m I} {d : EvidD m I} (hs : ServesM .env r d.contract)
    (hwf : Assurance.Domain.wellFormedOpt d.claim.domain = true) : ImplO r d := by
  obtain ⟨hed, hacc, hp, hrng⟩ := servesKeyM_env hs.key
  have hp' : d.contract.params = r.params := hp.symm
  have hrng' : intervalsSub d.contract.range r.range = true := hrng
  have hd : d.claim.domain = some (rangeOf r.params d.contract.range) := by
    rw [d.domain_eq, hp']
  exact ⟨(hs.handle.resolve_left (by decide)).symm, (hs.conv.resolve_left (by decide)).symm,
    hed.symm, hp', hacc, not_far_of_sub hd hrng' hwf⟩

theorem not_refuted_of_G {e : EvidD m I} {r : EContract m I} {lv : Level} {c : Assurance.Claim}
    (h : G e r lv c) : c.status ≠ .refuted := by
  intro hst
  have h1 : lv.toStatus ≤ c.status := ((goodFor_iff _ _ _).1 h).1
  rw [hst] at h1
  exact level_ne_refuted lv (Assurance.Status.le_antisymm h1 (Assurance.Status.refuted_le _))

theorem mem_perm_cons {evs evs' : List (EvidD m I)} {d x : EvidD m I}
    (hp : evs'.Perm (d :: evs)) (hx : x ∈ evs') : x = d ∨ x ∈ evs :=
  List.mem_cons.1 (hp.mem_iff.1 hx)

theorem csD_perm_cons {evs evs' : List (EvidD m I)} {d : EvidD m I} {c : Assurance.Claim}
    (hp : evs'.Perm (d :: evs)) (hc : c ∈ csD evs') : c = d.claim ∨ c ∈ csD evs := by
  obtain ⟨x, hx, rfl⟩ := mem_csD.1 hc
  rcases mem_perm_cons hp hx with rfl | hx
  · exact .inl rfl
  · exact .inr (claim_mem_csD hx)

/-! ## The structural theorems of the rules -/

/-- **W0_normal.** The current rule in normal form: the copy of the defeat clause inside
`adopts` is subsumed by taking its claim to be the witness's. -/
theorem W0_normal {evs : List (EvidD m I)} {r : EContract m I} {lv : Level} :
    W0 evs r lv ↔ ∃ e, W0b evs r lv e := by
  constructor
  · rintro ⟨e', he', hs, hE, hP⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    have hser := (Assurance.Requirement.serves_iff
      (Good := fun c => goodFor (qD e r lv) r.env c = true) (fun _ => Iff.rfl) _ _ _).1 (hE rfl)
    obtain ⟨-, href, hwr⟩ := adopts_one.1 (hP rfl)
    exact ⟨e, ⟨he, hs, hser.1, hser.2.1⟩, hser.2.2,
      fun c hc hrf => level_ne_refuted lv (href c hc hrf), hwr⟩
  · rintro ⟨e, ⟨he, hs, hsup, hg⟩, hdef, href, hwr⟩
    refine ⟨e.toEvid, List.mem_map.2 ⟨e, he, rfl⟩, hs, fun _ => ?_, fun _ => ?_⟩
    · exact (Assurance.Requirement.serves_iff
        (Good := fun c => goodFor (qD e r lv) r.env c = true) (fun _ => Iff.rfl) _ _ _).2
        ⟨hsup, hg, hdef⟩
    · apply adopts_one.2
      exact ⟨⟨e.claim, claim_mem_csD he, hsup, (goodFor_iff _ _ _).1 hg,
          fun d hd hrd hsd => (goodFor_iff _ _ _).1 (hdef d hd hrd hsd)⟩,
        fun c hc hrc => absurd hrc (href c hc), hwr⟩

/-- **W1_restored_eq_W0.** W1 with `Def0` restored is W0. -/
theorem W1_restored_eq_W0 (evs : List (EvidD m I)) (r : EContract m I) (lv : Level) :
    MA1 evs r lv ↔ W0 evs r lv :=
  W0_normal.symm

/-- **wit_names_of_serves.** A record that serves `r` and reaches a level carries only names `r`
allows: the names check of the witness is implied by `Serves`. -/
theorem wit_names_of_serves (e : Evid m I) (r : EContract m I) (lv : Level)
    (hs : Serves e.contract r) (hlv : lv.toStatus ≤ e.claim.status) :
    ∀ a ∈ e.claim.carried, a ∈ r.env := by
  have hna : e.claim.status ≠ .assumed := by
    intro h
    rw [h] at hlv
    cases lv <;> exact absurd hlv (by decide)
  intro a ha
  simp only [Assurance.Claim.carried, hna, if_false, List.nil_append, e.env_eq] at ha
  exact hs.rows.2.2.2.2.2 a ha

/-! ## Body-level links of the chain -/

theorem W0b_W5b {evs : List (EvidD m I)} {r : EContract m I} {lv : Level} {e : EvidD m I}
    (h : W0b evs r lv e) : W5b evs r lv e := by
  obtain ⟨hw, hdef, href, hwr⟩ := h
  refine ⟨hw, fun d hd hrd hk => hdef d.claim (claim_mem_csD hd) hrd ?_, href, hwr⟩
  apply Assurance.Claim.sameRange_of_domain_eq
  rw [d.domain_eq, e.domain_eq]
  have hp : d.contract.params = e.contract.params := congrArg Key.params hk
  have hr : d.contract.range = e.contract.range := congrArg Key.range hk
  rw [hp, hr]

theorem W5b_W1b {evs : List (EvidD m I)} {r : EContract m I} {lv : Level} {e : EvidD m I}
    (h : W5b evs r lv e) : W1b evs r lv e :=
  ⟨h.1, h.2.2.1, h.2.2.2⟩

theorem W1b_W2ob {evs : List (EvidD m I)} {r : EContract m I} {lv : Level} {e : EvidD m I}
    (h : W1b evs r lv e) : W2ob evs r lv e := by
  obtain ⟨hw, href, hwr⟩ := h
  refine ⟨hw, fun d hd hst hi => href d.claim (claim_mem_csD hd) ?_, hwr⟩
  rw [qD_eq hw.2.1]
  exact refutes_of_implO hst hi

theorem W2ob_W2b {evs : List (EvidD m I)} {r : EContract m I} {lv : Level} {e : EvidD m I}
    (h : W2ob evs r lv e) : W2b evs r lv e := by
  obtain ⟨hw, href, hwr⟩ := h
  refine ⟨hw, fun d hd hst hs => href d hd hst (implO_of_servesM hs ?_), hwr⟩
  obtain ⟨hed, -, hp, -⟩ := servesKeyM_env hs.key
  have hrd : (qD e r lv).Reads d.claim := by
    rw [qD_eq hw.2.1]
    exact reads_of_rows (hs.handle.resolve_left (by decide)).symm hed.symm hp.symm
  exact hwr.2 d.claim (claim_mem_csD hd) hrd

/-! ## The chain W0 ⇒ W5 ⇒ W1 ⇒ W2o ⇒ W2 (amendment §2) -/

/-- **chain_W0_W5.** Stated without the well-formed-range hypothesis the registration allowed:
equal keys give equal ranges, and `Claim.sameRange` is reflexive on equal ranges. -/
theorem chain_W0_W5 {evs : List (EvidD m I)} {r : EContract m I} {lv : Level} :
    W0 evs r lv → W5 evs r lv := fun h => by
  obtain ⟨e, he⟩ := W0_normal.1 h
  exact ⟨e, W0b_W5b he⟩

theorem chain_W5_W1 {evs : List (EvidD m I)} {r : EContract m I} {lv : Level} :
    W5 evs r lv → W1 evs r lv := fun ⟨e, he⟩ => ⟨e, W5b_W1b he⟩

theorem chain_W1_W2o {evs : List (EvidD m I)} {r : EContract m I} {lv : Level} :
    W1 evs r lv → W2o evs r lv := fun ⟨e, he⟩ => ⟨e, W1b_W2ob he⟩

theorem chain_W2o_W2 {evs : List (EvidD m I)} {r : EContract m I} {lv : Level} :
    W2o evs r lv → W2 evs r lv := fun ⟨e, he⟩ => ⟨e, W2ob_W2b he⟩

/-! ## Decidable parts, for the fixtures -/

/-- The decidable part of a witness (handle and convention apart). -/
def witB (r : EContract m I) (lv : Level) (e : EvidD m I) : Bool :=
  servesKey e.contract.key r.key && (qD e r lv).supports e.claim && goodFor (qD e r lv) r.env e.claim
def ref0B (evs : List (EvidD m I)) (r : EContract m I) (lv : Level) (e : EvidD m I) : Bool :=
  (csD evs).all fun c => !(qD e r lv).refutes c
def wrB (evs : List (EvidD m I)) (r : EContract m I) (lv : Level) (e : EvidD m I) : Bool :=
  (qD e r lv).wellRanged (csD evs)
def def0B (evs : List (EvidD m I)) (r : EContract m I) (lv : Level) (e : EvidD m I) : Bool :=
  (csD evs).all fun d =>
    !((qD e r lv).reads d && d.sameRange e.claim) || goodFor (qD e r lv) r.env d
def def5B (evs : List (EvidD m I)) (r : EContract m I) (lv : Level) (e : EvidD m I) : Bool :=
  evs.all fun d =>
    !((qD e r lv).reads d.claim && decide (d.contract.key = e.contract.key)) ||
      goodFor (qD e r lv) r.env d.claim
/-- The decidable rows of `ImplO`. -/
def implOKey (r : EContract m I) (d : EvidD m I) : Bool :=
  decide (d.contract.errorDef = r.errorDef) && decide (d.contract.params = r.params) &&
    r.accuracy.implies d.contract.accuracy && !farFrom r d.claim

theorem wit_of {evs : List (EvidD m I)} {r : EContract m I} {lv : Level} {e : EvidD m I}
    (he : e ∈ evs) (hh : e.contract.handle = r.handle) (hc : e.contract.conv = r.conv)
    (hb : witB r lv e = true) : Wit evs r lv e := by
  simp only [witB, Bool.and_eq_true] at hb
  exact ⟨he, ⟨hh, hc, hb.1.1⟩, (Assurance.Requirement.supports_iff _ _).1 hb.1.2, hb.2⟩

theorem witB_of_wit {evs : List (EvidD m I)} {r : EContract m I} {lv : Level} {e : EvidD m I}
    (h : Wit evs r lv e) : witB r lv e = true := by
  simp only [witB, Bool.and_eq_true]
  exact ⟨⟨h.2.1.key, (Assurance.Requirement.supports_iff _ _).2 h.2.2.1⟩, h.2.2.2⟩

theorem ref0_iff {evs : List (EvidD m I)} {r : EContract m I} {lv : Level} {e : EvidD m I} :
    Ref0 evs r lv e ↔ ref0B evs r lv e = true := by
  simp only [Ref0, ref0B, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    Assurance.Requirement.refutes_iff]

theorem wr_iff {evs : List (EvidD m I)} {r : EContract m I} {lv : Level} {e : EvidD m I} :
    WR evs r lv e ↔ wrB evs r lv e = true :=
  (Assurance.Requirement.wellRanged_iff _ _).symm

theorem def0_iff {evs : List (EvidD m I)} {r : EContract m I} {lv : Level} {e : EvidD m I} :
    Def0 evs r lv e ↔ def0B evs r lv e = true := by
  unfold Def0 def0B
  rw [List.all_eq_true]
  refine forall_congr' fun d => forall_congr' fun _ => ?_
  dsimp only [G]
  rw [← Assurance.Requirement.reads_iff]
  cases (qD e r lv).reads d <;> cases d.sameRange e.claim <;>
    cases goodFor (qD e r lv) r.env d <;> simp

theorem def5_iff {evs : List (EvidD m I)} {r : EContract m I} {lv : Level} {e : EvidD m I} :
    Def5 evs r lv e ↔ def5B evs r lv e = true := by
  unfold Def5 def5B
  rw [List.all_eq_true]
  refine forall_congr' fun d => forall_congr' fun _ => ?_
  dsimp only [G]
  rw [← Assurance.Requirement.reads_iff]
  by_cases hk : d.contract.key = e.contract.key <;>
    cases (qD e r lv).reads d.claim <;> cases goodFor (qD e r lv) r.env d.claim <;> simp [hk]

theorem refO_of_each {evs : List (EvidD m I)} {r : EContract m I}
    (h : ∀ d ∈ evs, d.claim.status ≠ .refuted ∨ implOKey r d = false ∨
      d.contract.handle ≠ r.handle ∨ d.contract.conv ≠ r.conv) : RefO evs r := by
  intro d hd hst hi
  rcases h d hd with h1 | h1 | h1 | h1
  · exact h1 hst
  · simp [implOKey, hi.errorDef, hi.params, hi.accuracy, hi.overlap] at h1
  · exact h1 hi.handle
  · exact h1 hi.conv

theorem refI_of_each {evs : List (EvidD m I)} {r : EContract m I}
    (h : ∀ d ∈ evs, d.claim.status ≠ .refuted ∨ servesKeyM .env r.key d.contract.key = false ∨
      r.handle ≠ d.contract.handle ∨ r.conv ≠ d.contract.conv) : RefI evs r := by
  intro d hd hst hs
  rcases h d hd with h1 | h1 | h1 | h1
  · exact h1 hst
  · rw [hs.key] at h1; cases h1
  · exact h1 (hs.handle.resolve_left (by decide))
  · exact h1 (hs.conv.resolve_left (by decide))

theorem not_W2_of_each {evs : List (EvidD m I)} {r : EContract m I} {lv : Level}
    (h : ∀ e ∈ evs, (witB r lv e && wrB evs r lv e) = false ∨ e.contract.handle ≠ r.handle ∨
      e.contract.conv ≠ r.conv) : ¬ W2 evs r lv := by
  rintro ⟨e, hw, -, hwr⟩
  rcases h e hw.1 with hb | hh | hc
  · rw [witB_of_wit hw, wr_iff.1 hwr] at hb; cases hb
  · exact hh hw.2.1.handle
  · exact hc hw.2.1.conv

theorem not_W1_of_each {evs : List (EvidD m I)} {r : EContract m I} {lv : Level}
    (h : ∀ e ∈ evs, (witB r lv e && ref0B evs r lv e && wrB evs r lv e) = false ∨
      e.contract.handle ≠ r.handle ∨ e.contract.conv ≠ r.conv) : ¬ W1 evs r lv := by
  rintro ⟨e, hw, href, hwr⟩
  rcases h e hw.1 with hb | hh | hc
  · rw [witB_of_wit hw, ref0_iff.1 href, wr_iff.1 hwr] at hb; cases hb
  · exact hh hw.2.1.handle
  · exact hc hw.2.1.conv

theorem not_W5_of_each {evs : List (EvidD m I)} {r : EContract m I} {lv : Level}
    (h : ∀ e ∈ evs, (witB r lv e && def5B evs r lv e && ref0B evs r lv e && wrB evs r lv e) =
      false ∨ e.contract.handle ≠ r.handle ∨ e.contract.conv ≠ r.conv) : ¬ W5 evs r lv := by
  rintro ⟨e, hw, hdef, href, hwr⟩
  rcases h e hw.1 with hb | hh | hc
  · rw [witB_of_wit hw, def5_iff.1 hdef, ref0_iff.1 href, wr_iff.1 hwr] at hb; cases hb
  · exact hh hw.2.1.handle
  · exact hc hw.2.1.conv

/-- No witness passes `Def0` and `WR`: refuses `MA1`, `MA2` and `MA3` alike. -/
theorem not_def0_of_each {evs : List (EvidD m I)} {r : EContract m I} {lv : Level}
    (h : ∀ e ∈ evs, (witB r lv e && def0B evs r lv e && wrB evs r lv e) = false ∨
      e.contract.handle ≠ r.handle ∨ e.contract.conv ≠ r.conv) :
    ¬ ∃ e, Wit evs r lv e ∧ Def0 evs r lv e ∧ WR evs r lv e := by
  rintro ⟨e, hw, hdef, hwr⟩
  rcases h e hw.1 with hb | hh | hc
  · rw [witB_of_wit hw, def0_iff.1 hdef, wr_iff.1 hwr] at hb; cases hb
  · exact hh hw.2.1.handle
  · exact hc hw.2.1.conv

theorem not_W2_of_refuted {evs : List (EvidD m I)} {r : EContract m I} {lv : Level}
    {d : EvidD m I} (hd : d ∈ evs) (hst : d.claim.status = .refuted)
    (hs : ServesM .env r d.contract) : ¬ W2 evs r lv :=
  fun ⟨_, _, hR, _⟩ => hR d hd hst hs

theorem not_W2o_of_refuted {evs : List (EvidD m I)} {r : EContract m I} {lv : Level}
    {d : EvidD m I} (hd : d ∈ evs) (hst : d.claim.status = .refuted) (hi : ImplO r d) :
    ¬ W2o evs r lv :=
  fun ⟨_, _, hR, _⟩ => hR d hd hst hi

end EvidenceContracts.Weakest
