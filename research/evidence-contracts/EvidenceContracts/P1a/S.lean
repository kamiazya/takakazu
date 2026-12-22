import EvidenceContracts.P1a.Method
import EvidenceContracts.Schemes

/-!
# P1-a, design S: a method on P0's evidence, encoded in the id (KE)

- A record is P0's `Evid` with a `Method` and an `Outcome` (`MEvid`).
- Its status is computed (`status_eq`), and its id is `cidR` of its key with the method tag
  appended (`id_eq`, `idOf`).
- A counterexample is fanned out: one refuted record under every tag (`MRec.fanOut`), so that an ask of
  any tag reads it (the product's F2).
- Admission (`AdmitM`) is P0's two product calls, `Requirement.serves` and `adopts`, on the
  requirement compiled for the witness (`reqR`). The only addition is a Boolean on the method
  (`closed`), which reads no `Status`.

Admission is defined on the plain data of a record (`MRec`: contract, kind, claim, method,
outcome, with no invariant). `MEvid` adds the invariants, and `AdmitM` is `AdmitR` on the data of
`MEvid`s. Two kinds of mutant are then written without a second copy of the judgement:

- a mutant of an invariant is an `MRec` that no `MEvid` has;
- a mutant of a definition is a `Variant` other than `Variant.real`.

Pre-registration: `PREREG-P1.md` §2 with `PREREG-P1-AMEND.md` §1, §2, §3, §8 and §12.
-/

namespace EvidenceContracts.P1

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence

variable {α : Type} {m : α → Nat} {I : Interface α}

/-- KE's id: P0 D's `cidR` of the key, then the method tag, except for a proof tag. -/
def idOf (c : EContract m I) : Tag → String
  | .proof => cidR c.key
  | t => cidR c.key ++ "/" ++ t.text

/-- The data of a record, without invariants. -/
structure MRec (m : α → Nat) (I : Interface α) where
  contract : EContract m I
  kind : Kind
  claim : Assurance.Claim
  method : Method
  outcome : Outcome

/-- A piece of evidence with its method (design S). -/
structure MEvid (m : α → Nat) (I : Interface α) extends Evid m I where
  method : Method
  outcome : Outcome
  kind_eq : kind = method.toKind
  /-- The status is computed, never written. -/
  status_eq : claim.status = method.status outcome
  id_eq : claim.id = idOf contract method.tag
  run_env : method.isRun = true → ∃ n ∈ contract.env, n.startsWith "env:" = true
  range_tok : method.exactRange = true → rangeToken contract.params contract.range ∈ contract.env
  cx_range : ∀ w, outcome = .counterexample w →
    contract.range = w.map fun v => (⟨v, v⟩ : Assurance.Interval)
  proof_pass : method.tag = .proof → outcome = .pass

def MEvid.toRec (e : MEvid m I) : MRec m I := ⟨e.contract, e.kind, e.claim, e.method, e.outcome⟩

/-! ## The definitions a mutant may change -/

/-- The definitions of S that the registered mutants change, with S's own as defaults. -/
structure Variant where
  /-- MQ11b changes it. -/
  tag : Method → Tag := Method.tag
  /-- `false` is MQ3: the closure replaced by exact tag equality. -/
  closure : Bool := true
  /-- MQ5 changes it. -/
  exactR : Method → Bool := Method.exactRange
  /-- `false` is MQ4: no `range:` token in the compiled requirement. -/
  rangeTok : Bool := true
  /-- `false` is MQ6: a counterexample emitted under its own tag only. -/
  fan : Bool := true

def Variant.real : Variant := {}

def Variant.closed (v : Variant) (a : MethodAsk) (μ : Method) : Bool :=
  (a.accept (v.tag μ) ||
      (v.closure && a.upward && Tag.all.any fun t => a.accept t && Tag.le t (v.tag μ))) &&
    a.params.ok μ

theorem Variant.closed_real (a : MethodAsk) (μ : Method) : Variant.real.closed a μ = a.closed μ :=
  rfl

/-- The refuted records a counterexample implies: one per tag, over the counterexample's range. -/
def MRec.fanOut (v : Variant) (e : MRec m I) : List Assurance.Claim :=
  match e.outcome with
  | .pass => []
  | .counterexample _ =>
    if v.fan then Tag.all.map fun t => { e.claim with id := idOf e.contract t } else [e.claim]

def claimsOfR (v : Variant) (es : List (MRec m I)) : List Assurance.Claim :=
  es.map (·.claim) ++ es.flatMap (MRec.fanOut v)

/-- P1's claim list (amendment §8): P0's claims, then the fan-out. -/
def claimsOfM (es : List (MEvid m I)) : List Assurance.Claim :=
  claimsOf (es.map (·.toEvid)) ++ es.flatMap fun e => e.toRec.fanOut .real

/-- The environment of the requirement compiled for witness `e`: the user's names; then, only if
the ask accepts `e`'s method, its tokens and, for an exact-range method, the token of the USE's
range. -/
def askEnvR (v : Variant) (e : MRec m I) (r : EContract m I) (a : MethodAsk) : List String :=
  r.env ++ (if v.closed a e.method then runTokens e.method ++
    (if v.rangeTok && v.exactR e.method then [rangeToken r.params r.range] else []) else [])

def reqR (v : Variant) (e : MRec m I) (r : EContract m I) (a : MethodAsk) : EContract m I :=
  { r with env := askEnvR v e r a }

/-- P0's `askFor` on a claim (`askFor e = askC e.claim`, by `rfl`). -/
def askC (c : Assurance.Claim) (r : EContract m I) (lv : Level) : Ask :=
  { claim := c.id, subject := r.handle.subject, range := rangeOf r.params r.range,
    level := lv, allowed := r.env }

def qC (c : Assurance.Claim) (r : EContract m I) (lv : Level) : Assurance.Requirement :=
  (askC c r lv).toReq.toRequirement

theorem askFor_eq (e : Evid m I) (r : EContract m I) (lv : Level) :
    askFor e r lv = askC e.claim r lv := rfl

/-- The two product calls of P0's `Admit`, over a given claim list. -/
def eServesC (cs : List Assurance.Claim) (r : EContract m I) (lv : Level) (c : Assurance.Claim) :
    Bool :=
  (qC c r lv).serves (goodFor (qC c r lv) r.env) cs c

def productC (cs : List Assurance.Claim) (r : EContract m I) (lv : Level) (c : Assurance.Claim) :
    Bool :=
  adopts cs [askC c r lv]

/-- Admission of data, under a variant. -/
def AdmitR (v : Variant) (es : List (MRec m I)) (r : EContract m I) (lv : Level) (a : MethodAsk) :
    Prop :=
  userEnvOk r = true ∧ ∃ e ∈ es, v.closed a e.method = true ∧ Serves e.contract (reqR v e r a) ∧
    eServesC (claimsOfR v es) (reqR v e r a) lv e.claim = true ∧
    productC (claimsOfR v es) (reqR v e r a) lv e.claim = true

/-- **Admission with a method (design S).** -/
def AdmitM (es : List (MEvid m I)) (r : EContract m I) (lv : Level) (a : MethodAsk) : Prop :=
  AdmitR .real (es.map MEvid.toRec) r lv a

/-- The decidable part of `AdmitR` for one witness. -/
def admitRB (v : Variant) (es : List (MRec m I)) (r : EContract m I) (lv : Level) (a : MethodAsk)
    (e : MRec m I) : Bool :=
  v.closed a e.method && servesKey e.contract.key (reqR v e r a).key &&
    eServesC (claimsOfR v es) (reqR v e r a) lv e.claim &&
    productC (claimsOfR v es) (reqR v e r a) lv e.claim

theorem admitR_of {v : Variant} {es : List (MRec m I)} {r : EContract m I} {lv : Level}
    {a : MethodAsk} {e : MRec m I} (he : e ∈ es) (hh : e.contract.handle = r.handle)
    (hc : e.contract.conv = r.conv) (hb : (userEnvOk r && admitRB v es r lv a e) = true) :
    AdmitR v es r lv a := by
  simp only [admitRB, Bool.and_eq_true] at hb
  exact ⟨hb.1, e, he, hb.2.1.1.1, ⟨hh, hc, hb.2.1.1.2⟩, hb.2.1.2, hb.2.2⟩

theorem not_admitR_of {v : Variant} {es : List (MRec m I)} {r : EContract m I} {lv : Level}
    {a : MethodAsk} (h : (!userEnvOk r || es.all fun e => !admitRB v es r lv a e) = true) :
    ¬ AdmitR v es r lv a := by
  rintro ⟨hu, e, he, hcl, hs, hE, hP⟩
  rw [hu, Bool.not_true, Bool.false_or] at h
  have := List.all_eq_true.1 h e he
  simp [admitRB, hcl, hs.key, hE, hP] at this

/-! ## S as P0's judgement -/

/-- P0's `Admit` from the two product calls over any claim list that contains P0's claims.
This is P0's `admit_antimono` with the claim list given directly. -/
theorem admit_of_claims {evs : List (Evid m I)} {cs : List Assurance.Claim} {r : EContract m I}
    {lv : Level} {e : Evid m I} (he : e ∈ evs) (hsub : ∀ c ∈ claimsOf evs, c ∈ cs)
    (hs : Serves e.contract r) (hE : eServesC cs r lv e.claim = true)
    (hP : productC cs r lv e.claim = true) : Admit evs r lv := by
  have hE' : eServesB evs r lv e = true := by
    unfold eServesB
    unfold eServesC at hE
    simp only [Assurance.Requirement.serves, Bool.and_eq_true, List.all_eq_true] at hE ⊢
    exact ⟨hE.1, hE.2.1, fun d hd => hE.2.2 d (hsub d hd)⟩
  refine ⟨e, he, hs, fun _ => hE', fun _ => ?_⟩
  have hmem : e.claim ∈ claimsOf evs := List.mem_map.2 ⟨e, he, rfl⟩
  unfold productB
  apply adopts_one.2
  obtain ⟨-, href, hwr⟩ := adopts_one.1 hP
  unfold eServesB at hE'
  exact ⟨⟨e.claim, hmem, (Assurance.Requirement.serves_iff (goodFor_iff _ _) _ _ _).1 hE'⟩,
    fun c hc => href c (hsub c hc), ⟨hwr.1, fun c hc => hwr.2 c (hsub c hc)⟩⟩

theorem claimsOf_sub_claimsOfR (v : Variant) (es : List (MEvid m I)) :
    ∀ c ∈ claimsOf (es.map (·.toEvid)), c ∈ claimsOfR v (es.map MEvid.toRec) := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
  exact List.mem_append_left _ (List.mem_map.2 ⟨e.toRec, List.mem_map.2 ⟨e, he, rfl⟩, rfl⟩)

/-- **`AdmitM` is P0's `Admit`** on the requirement compiled for its witness (amendment §12.1). -/
theorem AdmitM.admit {es : List (MEvid m I)} {r : EContract m I} {lv : Level} {a : MethodAsk}
    (h : AdmitM es r lv a) : ∃ e ∈ es, a.closed e.method = true ∧
      Admit (es.map (·.toEvid)) (reqR .real e.toRec r a) lv := by
  obtain ⟨-, d, hd, hc, hs, hE, hP⟩ := h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
  exact ⟨e, he, hc, admit_of_claims (List.mem_map.2 ⟨e, he, rfl⟩)
    (claimsOf_sub_claimsOfR .real es) hs hE hP⟩

/-- The status of a claim that serves a `proven` ask. -/
theorem status_of_eServesC {cs : List Assurance.Claim} {r : EContract m I} {c : Assurance.Claim}
    (h : eServesC cs r .proven c = true) : c.status = .proven := by
  unfold eServesC at h
  simp only [Assurance.Requirement.serves, Bool.and_eq_true] at h
  exact proven_le ((goodFor_iff _ _ _).1 h.2.1).1

/-- The status of a claim that serves a `tested` ask is at least `tested`. -/
theorem status_of_eServesC_tested {cs : List Assurance.Claim} {r : EContract m I}
    {c : Assurance.Claim} (h : eServesC cs r .tested c = true) :
    Assurance.Status.tested ≤ c.status := by
  unfold eServesC at h
  simp only [Assurance.Requirement.serves, Bool.and_eq_true] at h
  exact ((goodFor_iff _ _ _).1 h.2.1).1

/-! ## Q1: never proven without a proof -/

/-- **Q1 (S).** An admission at `proven` has a proof-tag witness whose contract holds. The proof
uses P0's `proven_kind` and `sound` with P1's `kind_eq`; `status_eq` is not needed. -/
theorem Q1_S {es : List (MEvid m I)} {r : EContract m I} {a : MethodAsk}
    (h : AdmitM es r .proven a) : ∃ e ∈ es, e.method.tag = .proof ∧ e.contract.Holds := by
  obtain ⟨-, d, hd, -, -, hE, -⟩ := h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
  have hk : e.kind = .proof := e.proven_kind (status_of_eServesC hE)
  exact ⟨e, he, (Method.toKind_proof_iff _).1 (e.kind_eq.symm.trans hk), e.sound hk⟩

/-- Q1 also gives what the asked contract states (P0's EC7). -/
theorem Q1_S_holds {es : List (MEvid m I)} {r : EContract m I} {a : MethodAsk}
    (h : AdmitM es r .proven a) : ∃ e ∈ es, (reqR .real e.toRec r a).Holds := by
  obtain ⟨-, d, hd, -, hs, hE, -⟩ := h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
  exact ⟨e, he, serves_sound hs (e.sound (e.proven_kind (status_of_eServesC hE)))⟩

/-! ## Q13: the status is computed -/

/-- **Q13a.** A counterexample record is `refuted`. (Stated without the registered `isRun`
hypothesis, which it does not need: a proof tag cannot have a counterexample, `proof_pass`.) -/
theorem Q13a (e : MEvid m I) {w : List Int} (h : e.outcome = .counterexample w) :
    e.claim.status = .refuted := by
  rw [e.status_eq, h]; rfl

/-- **Q13b.** A run that passed is `tested`. -/
theorem Q13b (e : MEvid m I) (hr : e.method.isRun = true) (h : e.outcome = .pass) :
    e.claim.status = .tested := by
  rw [e.status_eq, h]; simp [Method.status, hr]

/-- **Q13c.** A run with a counterexample outcome is never the witness of an admission at
`tested`: its claim serves no `tested` ask, over any claim list. -/
theorem Q13c (e : MEvid m I) {w : List Int} (h : e.outcome = .counterexample w)
    (cs : List Assurance.Claim) (r : EContract m I) : eServesC cs r .tested e.claim ≠ true :=
  fun hE => by
    have hle : Assurance.Status.tested ≤ e.claim.status := status_of_eServesC_tested hE
    rw [Q13a e h] at hle
    exact absurd hle (by decide)

/-- N7: every fan-out record is refuted. -/
theorem MEvid.fanOut_refuted (e : MEvid m I) : ∀ c ∈ e.toRec.fanOut .real, c.status = .refuted := by
  intro c hc
  unfold MRec.fanOut at hc
  split at hc
  · simp at hc
  · rename_i w hw
    have hw' : e.outcome = .counterexample w := hw
    simp only [show Variant.real.fan = true from rfl, ↓reduceIte] at hc
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hc
    exact Q13a e hw'

/-- A counterexample's fan-out holds its record under every tag. -/
theorem MEvid.mem_fanOut (e : MEvid m I) {w : List Int} (h : e.outcome = .counterexample w)
    (t : Tag) : { e.claim with id := idOf e.contract t } ∈ e.toRec.fanOut .real := by
  unfold MRec.fanOut
  split
  · rename_i h'
    cases h.symm.trans h'
  · simp only [show Variant.real.fan = true from rfl, ↓reduceIte]
    exact List.mem_map.2 ⟨t, Tag.mem_all _, rfl⟩

/-! ## Q9: runs name an environment; Q11a -/

/-- **Q9 (S), by type.** -/
theorem Q9_S (e : MEvid m I) (h : e.method.isRun = true) :
    ∃ n ∈ e.contract.env, n.startsWith "env:" = true := e.run_env h

/-- **Q11a** [definitional]. -/
theorem Q11a (e : MEvid m I) (h : e.method.tag = .proof) : e.claim.id = cidR e.contract.key := by
  rw [e.id_eq, h]; rfl

/-! ## Q6: a counterexample is read by every method -/

theorem cidR_congr {c d : EContract m I} (h1 : c.handle.subject = d.handle.subject)
    (h2 : c.errorDef = d.errorDef) (h3 : c.params = d.params) : cidR c.key = cidR d.key := by
  simp only [cidR, EContract.key, h1, h2, h3]

theorem idOf_congr {c d : EContract m I} (t : Tag) (h1 : c.handle.subject = d.handle.subject)
    (h2 : c.errorDef = d.errorDef) (h3 : c.params = d.params) : idOf c t = idOf d t := by
  cases t <;> simp only [idOf, cidR_congr h1 h2 h3]

/-- A refuted claim that the ask reads, over a range not provably elsewhere, makes the product
refuse the ask (F2). -/
theorem productC_false_of_refutes {cs : List Assurance.Claim} {c0 d : Assurance.Claim}
    {r : EContract m I} {lv : Level} (hd : d ∈ cs) (hrf : (qC c0 r lv).Refutes d) :
    productC cs r lv c0 ≠ true := fun h => by
  obtain ⟨-, href, -⟩ := adopts_one.1 h
  exact level_ne_refuted lv (href d hd hrf)

/-- **Q6 (S), narrowed (amendment §3).** A counterexample in the list, with the asked subject,
error definition and parameters, whose point is not provably outside the asked range, refuses
every ask of every method at every level. The registered accuracy hypothesis (the ask is at least
as strong as the refuted contract) is kept; the refusal does not need it, and CX10 is the cost of
that. -/
theorem Q6_S {es : List (MEvid m I)} {r : EContract m I} {lv : Level} {a : MethodAsk}
    {c : MEvid m I} {w : List Int} (hc : c ∈ es) (hcx : c.outcome = .counterexample w)
    (hsub : c.contract.handle.subject = r.handle.subject) (hed : c.contract.errorDef = r.errorDef)
    (hpar : c.contract.params = r.params) (_hacc : r.accuracy.implies c.contract.accuracy = true)
    (hnot : (qC c.claim r lv).elsewhere c.claim = false) : ¬ AdmitM es r lv a := by
  rintro ⟨-, d, hd, -, hs, -, hP⟩
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hd
  obtain ⟨-, hed', ⟨hpar', -⟩, hh, -, -⟩ := hs.rows
  let fc : Assurance.Claim := { c.claim with id := idOf c.contract e.method.tag }
  have hmem : fc ∈ claimsOfR .real (es.map MEvid.toRec) :=
    List.mem_append_right _ (List.mem_flatMap.2
      ⟨c.toRec, List.mem_map.2 ⟨c, hc, rfl⟩, c.mem_fanOut hcx e.method.tag⟩)
  have hid : fc.id = e.claim.id :=
    (idOf_congr _ (hsub.trans (congrArg Handle.subject hh).symm) (hed.trans hed'.symm)
      (hpar.trans hpar'.symm)).trans e.id_eq.symm
  have hsubj : fc.subject = some r.handle.subject := c.subject_eq.trans (congrArg some hsub)
  exact productC_false_of_refutes (r := reqR .real e.toRec r a) (lv := lv) (c0 := e.toRec.claim)
    hmem ⟨⟨hid, hsubj⟩, Q13a c hcx, hnot⟩ hP

/-! ## Q11b: the proof path is P0's -/

theorem fanOut_of_proof (v : Variant) (e : MEvid m I) (h : e.method.tag = .proof) :
    e.toRec.fanOut v = [] := by
  have ho : e.toRec.outcome = .pass := e.proof_pass h
  unfold MRec.fanOut
  split
  · rfl
  · rename_i w hw
    cases ho.symm.trans hw

theorem flatMap_nil_of {β γ : Type} {f : β → List γ} :
    ∀ {l : List β}, (∀ x ∈ l, f x = []) → l.flatMap f = []
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.flatMap_cons, h x (List.mem_cons_self ..), List.nil_append]
    exact flatMap_nil_of fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem claimsOfR_of_proof (v : Variant) (es : List (MEvid m I))
    (h : ∀ e ∈ es, e.method.tag = .proof) :
    claimsOfR v (es.map MEvid.toRec) = claimsOf (es.map (·.toEvid)) := by
  unfold claimsOfR claimsOf
  rw [flatMap_nil_of (l := es.map MEvid.toRec) (f := MRec.fanOut v) (fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact fanOut_of_proof v e (h e he)), List.append_nil, List.map_map, List.map_map]
  rfl

theorem reqR_of_proof {e : MRec m I} (r : EContract m I) (a : MethodAsk)
    (h : e.method.tag = .proof) : reqR .real e r a = r := by
  obtain ⟨h1, h2⟩ := runTokens_of_proof h
  unfold reqR askEnvR
  simp [h1, h2, Variant.real] <;> rfl

/-- The ask of Q11b: proof tag, upward. -/
def aProof : MethodAsk := { accept := fun t => t == .proof }

theorem aProof_closed {μ : Method} (h : μ.tag = .proof) : aProof.closed μ = true := by
  cases μ <;> simp_all [MethodAsk.closed, aProof, Method.tag, ParamAsk.ok]

/-- **Q11b.** With proof-tag evidence only, `AdmitM` under `aProof` is P0's `Admit`. -/
theorem Q11b {es : List (MEvid m I)} {r : EContract m I} {lv : Level}
    (hp : ∀ e ∈ es, e.method.tag = .proof) (hu : userEnvOk r = true) :
    AdmitM es r lv aProof ↔ Admit (es.map (·.toEvid)) r lv := by
  constructor
  · intro h
    obtain ⟨e, he, -, had⟩ := h.admit
    rwa [reqR_of_proof r aProof (e := e.toRec) (hp e he)] at had
  · rintro ⟨d, hd, hs, hE, hP⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
    have hq : reqR .real e.toRec r aProof = r := reqR_of_proof r aProof (hp e he)
    have hcl := claimsOfR_of_proof .real es hp
    refine ⟨hu, e.toRec, List.mem_map.2 ⟨e, he, rfl⟩, aProof_closed (hp e he), ?_, ?_, ?_⟩
    · rw [hq]; exact hs
    · rw [hq, hcl]; exact hE rfl
    · rw [hq, hcl]; exact hP rfl

/-! ## Q10: deletion is detected against the issued inventory -/

/-- The issuer's inventory, issued with the records. The consumer receives it, never computes it. -/
def issueInventory (es : List (MEvid m I)) : Assurance.ClaimInventory :=
  fun id subj => (claimsOfM es).countP fun c => c.id == id && c.subject == subj

/-- The product's complete check of the compiled ask. -/
def completeB (inv : Assurance.ClaimInventory) (es : List (MEvid m I)) (r : EContract m I)
    (lv : Level) (a : MethodAsk) (e : MEvid m I) : Bool :=
  (Assurance.checkAllowingComplete inv (claimsOfM es)
    [(askC e.claim (reqR .real e.toRec r a) lv).toReq]).isEmpty

structure AdmitMComplete (inv : Assurance.ClaimInventory) (es : List (MEvid m I))
    (r : EContract m I) (lv : Level) (a : MethodAsk) : Prop where
  admit : AdmitM es r lv a
  complete : ∃ e ∈ es, a.closed e.method = true ∧ completeB inv es r lv a e = true

theorem sublist_flatMap {β γ : Type} {f : β → List γ} :
    ∀ {l₁ l₂ : List β}, l₁.Sublist l₂ → (l₁.flatMap f).Sublist (l₂.flatMap f)
  | _, _, .slnil => .slnil
  | _, _, .cons a h => by
    rw [List.flatMap_cons]; exact (sublist_flatMap h).trans (List.sublist_append_right _ _)
  | _, _, .cons_cons a h => by
    rw [List.flatMap_cons, List.flatMap_cons]; exact (sublist_flatMap h).append_left _

theorem claimsOfM_sublist {es es₀ : List (MEvid m I)} (h : es.Sublist es₀) :
    (claimsOfM es).Sublist (claimsOfM es₀) :=
  List.Sublist.append ((h.map _).map _) (sublist_flatMap h)

/-- **Q10.** Against the issuer's inventory, a list obtained by deleting records passes the
product's complete check only if the issued list does: deletion never turns unmet into met. -/
theorem Q10 {es es₀ : List (MEvid m I)} {p : Assurance.AllowingProfile} (hsub : es.Sublist es₀)
    (h : Assurance.checkAllowingComplete (issueInventory es₀) (claimsOfM es) p = []) :
    Assurance.checkAllowingComplete (issueInventory es₀) (claimsOfM es₀) p = [] := by
  rw [Assurance.checkAllowingComplete_eq_nil_iff] at h ⊢
  exact fun q hq => (h q hq).of_sublist (claimsOfM_sublist hsub) rfl

end EvidenceContracts.P1
