import RealizationEvidence.Accuracy

/-!
# Evidence held against a structural contract

A contract (`EContract`) names everything a piece of evidence is about: the implementation (a
`Handle`, its subject and its function), the calling convention, the error definition, the
accuracy, the input range and the environment it needs. A piece of evidence (`Evid`) is a
contract with a product `Assurance.Claim`, tied to it by field invariants.

A requirement is a contract too. `Serves e r` is the implication from the provided contract to
the required one: equal implementation and convention (proofs: functions are not decidable),
equal error definition, a stronger accuracy (`Accuracy.implies`), a wider range and fewer
assumptions. The level is decided by the product (`adopts`, `Requirement.serves`), never here.

The tolerance is the product's `Accuracy`, so the accuracy row is `Accuracy.implies` with its
proved `implies_sound`; `DistanceKind` is `Distance` of `Accuracy.lean` without its numbers.

Identifiers are never a ground for `Serves`: `Key` omits the implementation's function and the
convention, so no function of `Key` determines them.
-/

namespace EvidenceContracts

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence

variable {α : Type}

/-- The implementation a piece of evidence is about. -/
structure Handle (I : Interface α) where
  subject : String
  run : I.ρ → I.σ

inductive DistanceKind where
  | absolute
  | steps
  | ulp (u : UlpUnit)
  | bitwise
  | bitwiseUpToNaN
  deriving DecidableEq, Repr

/-- What "error" means: against which reference, by which distance. -/
structure ErrorDef where
  reference : Reference
  distance : DistanceKind
  specials : Specials
  inputEncoding : Encoding
  deriving DecidableEq, Repr

/-- The product's own error definition: the model's value, absolute distance on the numbers
`readOut` gives. -/
def ErrorDef.model : ErrorDef := ⟨.trueValue, .absolute, .finiteOnly, .unsignedBits⟩

/-- A mathematical contract about one implementation under one calling convention. -/
structure EContract (m : α → Nat) (I : Interface α) where
  handle : Handle I
  conv : Convention I
  /-- A label for records only. -/
  convName : String
  errorDef : ErrorDef
  accuracy : Accuracy
  params : List String
  range : List Assurance.Interval
  env : List String

variable {m : α → Nat} {I : Interface α}

/-- Well-formed ranges: one name per interval, distinct names, one interval per argument word. -/
structure EContract.WF (c : EContract m I) : Prop where
  len : c.params.length = c.range.length
  nodup : c.params.Nodup
  arity : ∀ x, (c.conv.args x).length = c.range.length

/-- What the contract states. Only the product's error definition has a meaning here. The
convention's `read` is not used, so requiring equal conventions is stricter than needed. -/
def EContract.Holds (c : EContract m I) : Prop :=
  c.errorDef = .model ∧
    ∀ x, Within c.range (c.conv.args x) →
      c.accuracy.Holds (m (I.readIn x)) (I.readOut (c.handle.run x))

/-- The decidable part of a contract: everything except the two function-valued fields. -/
structure Key where
  subject : String
  convName : String
  errorDef : ErrorDef
  accuracy : Accuracy
  params : List String
  range : List Assurance.Interval
  env : List String
  deriving DecidableEq, Repr

def EContract.key (c : EContract m I) : Key :=
  ⟨c.handle.subject, c.convName, c.errorDef, c.accuracy, c.params, c.range, c.env⟩

/-! ## Ranges -/

/-- Pointwise inclusion of equally long interval lists. -/
def intervalsSub : List Assurance.Interval → List Assurance.Interval → Bool
  | [], [] => true
  | i :: is, j :: js => i.sub j && intervalsSub is js
  | _, _ => false

theorem intervalsSub_sound : ∀ {rs es : List Assurance.Interval} {ws : List (BitVec 32)},
    intervalsSub rs es = true → Within rs ws → Within es ws
  | [], [], _, _, hw => hw
  | _ :: _, _ :: _, _ :: _, h, hw => by
    simp only [intervalsSub, Bool.and_eq_true] at h
    exact ⟨Assurance.Interval.sub_sound h.1 hw.1, intervalsSub_sound h.2 hw.2⟩
  | _ :: _, _ :: _, [], _, hw => by simp [Within] at hw
  | [], _ :: _, _, h, _ => by simp [intervalsSub] at h
  | _ :: _, [], _, h, _ => by simp [intervalsSub] at h

/-! ## The implication between contracts -/

def envSub (e r : List String) : Bool := e.all fun n => r.contains n

theorem envSub_iff {e r : List String} : envSub e r = true ↔ ∀ n ∈ e, n ∈ r := by
  simp [envSub]

/-- The decidable rows: error definition, accuracy, range (with its names), environment. -/
def servesKey (e r : Key) : Bool :=
  decide (e.errorDef = r.errorDef) && e.accuracy.implies r.accuracy &&
    decide (e.params = r.params) && intervalsSub r.range e.range && envSub e.env r.env

theorem servesKey_iff {e r : Key} : servesKey e r = true ↔
    e.errorDef = r.errorDef ∧ e.accuracy.implies r.accuracy = true ∧ e.params = r.params ∧
      intervalsSub r.range e.range = true ∧ envSub e.env r.env = true := by
  simp only [servesKey, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- **The provided contract `e` gives the required contract `r`.** -/
structure Serves (e r : EContract m I) : Prop where
  handle : e.handle = r.handle
  conv : e.conv = r.conv
  key : servesKey e.key r.key = true

/-- The six rows of `Serves` (EC1–EC6 at the `Serves` level). -/
theorem Serves.rows {e r : EContract m I} (h : Serves e r) :
    e.accuracy.implies r.accuracy = true ∧ e.errorDef = r.errorDef ∧
      (e.params = r.params ∧ intervalsSub r.range e.range = true) ∧ e.handle = r.handle ∧
      e.conv = r.conv ∧ (∀ n ∈ e.env, n ∈ r.env) := by
  obtain ⟨hd, ha, hp, hr, he⟩ := servesKey_iff.1 h.key
  exact ⟨ha, hd, ⟨hp, hr⟩, h.handle, h.conv, envSub_iff.1 he⟩

/-- **EC7.** The implication is sound: what the provided contract states gives what the
required one states. -/
theorem serves_sound {e r : EContract m I} (h : Serves e r) (he : e.Holds) : r.Holds := by
  obtain ⟨hd, ha, -, hr, -⟩ := servesKey_iff.1 h.key
  have hd' : e.errorDef = r.errorDef := hd
  refine ⟨hd' ▸ he.1, fun x hx => ?_⟩
  have hx' : Within e.range (e.conv.args x) := by
    rw [h.conv]; exact intervalsSub_sound hr hx
  have := he.2 x hx'
  rw [h.handle] at this
  exact Accuracy.implies_sound ha this

/-! ## Mutants of `Serves`, one per row -/

inductive Row where
  | accuracy
  | errorDef
  | range
  | handle
  | conv
  | env
  deriving DecidableEq, Repr

/-- `servesKey` without the row `k`. -/
def servesKeyM (k : Row) (e r : Key) : Bool :=
  (decide (k = .errorDef) || decide (e.errorDef = r.errorDef)) &&
    (decide (k = .accuracy) || e.accuracy.implies r.accuracy) &&
    decide (e.params = r.params) &&
    (decide (k = .range) || intervalsSub r.range e.range) &&
    (decide (k = .env) || envSub e.env r.env)

/-- `Serves` without the row `k`. -/
structure ServesM (k : Row) (e r : EContract m I) : Prop where
  handle : k = .handle ∨ e.handle = r.handle
  conv : k = .conv ∨ e.conv = r.conv
  key : servesKeyM k e.key r.key = true

/-! ## Evidence -/

/-- How the evidence was obtained. A tag, not a status. -/
inductive Kind where
  | proof
  | exhaustiveRun
  | sampledRun
  | estimate
  deriving DecidableEq, Repr

/-- A piece of evidence: a contract and the product claim that records it. -/
structure Evid (m : α → Nat) (I : Interface α) where
  contract : EContract m I
  kind : Kind
  claim : Assurance.Claim
  wf : contract.WF
  subject_eq : claim.subject = some contract.handle.subject
  domain_eq : claim.domain = some (rangeOf contract.params contract.range)
  env_eq : claim.assumptions = contract.env
  proven_kind : claim.status = .proven → kind = .proof
  estimate_unknown : kind = .estimate → claim.status = .unknown
  sound : kind = .proof → contract.Holds

/-- The same evidence under another claim id. -/
def Evid.withId (e : Evid m I) (id : String) : Evid m I :=
  { e with claim := { e.claim with id }, subject_eq := e.subject_eq, domain_eq := e.domain_eq,
           env_eq := e.env_eq, proven_kind := e.proven_kind,
           estimate_unknown := e.estimate_unknown }

def claimsOf (evs : List (Evid m I)) : List Assurance.Claim := evs.map (·.claim)

/-- The ask for `r` that reads `e`'s claim: the id only pairs the ask with that claim. -/
def askFor (e : Evid m I) (r : EContract m I) (lv : Level) : Ask :=
  { claim := e.claim.id, subject := r.handle.subject, range := rangeOf r.params r.range,
    level := lv, allowed := r.env }

/-- The product requirement of the ask for `r` that reads `e`'s claim. -/
def qOf (e : Evid m I) (r : EContract m I) (lv : Level) : Assurance.Requirement :=
  (askFor e r lv).toReq.toRequirement

/-- The condition of `Requirement.SatisfiedAllowing` on a claim, in the computable form
`Requirement.holdsAllowing` uses. -/
def goodFor (q : Assurance.Requirement) (allowed : List String) (c : Assurance.Claim) : Bool :=
  q.required.ble c.status && c.carried.all (· ∈ allowed)

theorem goodFor_iff (q : Assurance.Requirement) (allowed : List String) (c : Assurance.Claim) :
    goodFor q allowed c = true ↔ q.required ≤ c.status ∧ ∀ a ∈ c.carried, a ∈ allowed := by
  rw [goodFor, Bool.and_eq_true]
  exact and_congr Iff.rfl (by simp)

/-- `e`'s own claim serves the ask, by the product's `Requirement.serves`. -/
def eServesB (evs : List (Evid m I)) (r : EContract m I) (lv : Level) (e : Evid m I) : Bool :=
  (qOf e r lv).serves (goodFor (qOf e r lv) r.env) (claimsOf evs) e.claim

/-- The product's allowing check of the ask over every claim at hand. -/
def productB (evs : List (Evid m I)) (r : EContract m I) (lv : Level) (e : Evid m I) : Bool :=
  adopts (claimsOf evs) [askFor e r lv]

/-- Admission with a chosen implication `S` and either product conjunct switched off: the
mutants of `Admit` are instances. -/
def AdmitG (S : EContract m I → EContract m I → Prop) (useE useP : Bool)
    (evs : List (Evid m I)) (r : EContract m I) (lv : Level) : Prop :=
  ∃ e ∈ evs, S e.contract r ∧ (useE = true → eServesB evs r lv e = true) ∧
    (useP = true → productB evs r lv e = true)

/-- **Admission (scheme C).** Some evidence serves the contract, its own claim serves the ask
in the product's sense, and the product's check over every claim accepts the ask. -/
def Admit (evs : List (Evid m I)) (r : EContract m I) (lv : Level) : Prop :=
  AdmitG Serves true true evs r lv

/-- The registered first form (two product calls), kept as the mutant of KSR. -/
def AdmitReg (evs : List (Evid m I)) (r : EContract m I) (lv : Level) : Prop :=
  ∃ e ∈ evs, Serves e.contract r ∧ adopts [e.claim] [askFor e r lv] = true ∧
    productB evs r lv e = true

theorem admit_of {evs : List (Evid m I)} {r : EContract m I} {lv : Level} {e : Evid m I}
    (he : e ∈ evs) (hh : e.contract.handle = r.handle) (hc : e.contract.conv = r.conv)
    (hb : (servesKey e.contract.key r.key && eServesB evs r lv e && productB evs r lv e) = true) :
    Admit evs r lv := by
  simp only [Bool.and_eq_true] at hb
  exact ⟨e, he, ⟨hh, hc, hb.1.1⟩, fun _ => hb.1.2, fun _ => hb.2⟩

/-- A refusal from the decidable parts: no evidence passes them. -/
theorem not_admit_of {evs : List (Evid m I)} {r : EContract m I} {lv : Level}
    (h : evs.all (fun e => !(servesKey e.contract.key r.key && eServesB evs r lv e &&
      productB evs r lv e)) = true) : ¬ Admit evs r lv := by
  rintro ⟨e, he, hs, hE, hP⟩
  have := List.all_eq_true.1 h e he
  rw [hs.key, hE rfl, hP rfl] at this
  cases this

/-- A refusal on the implementation: no evidence is about the required handle. -/
theorem not_admit_of_handle {evs : List (Evid m I)} {r : EContract m I} {lv : Level}
    (h : ∀ e ∈ evs, e.contract.handle ≠ r.handle) : ¬ Admit evs r lv := by
  rintro ⟨e, he, hs, -, -⟩
  exact h e he hs.handle

/-- A refusal on the convention. -/
theorem not_admit_of_conv {evs : List (Evid m I)} {r : EContract m I} {lv : Level}
    (h : ∀ e ∈ evs, e.contract.conv ≠ r.conv) : ¬ Admit evs r lv := by
  rintro ⟨e, he, hs, -, -⟩
  exact h e he hs.conv

/-- **EC1–EC6 at the `Admit` level.** -/
theorem Admit.rows {evs : List (Evid m I)} {r : EContract m I} {lv : Level}
    (h : Admit evs r lv) : ∃ e ∈ evs,
      e.contract.accuracy.implies r.accuracy = true ∧ e.contract.errorDef = r.errorDef ∧
      (e.contract.params = r.params ∧ intervalsSub r.range e.contract.range = true) ∧
      e.contract.handle = r.handle ∧ e.contract.conv = r.conv ∧
      (∀ n ∈ e.contract.env, n ∈ r.env) := by
  obtain ⟨e, he, hs, -, -⟩ := h
  exact ⟨e, he, hs.rows⟩

/-- **EC-P.** Admission in the product's terms: `e`'s claim is a serving claim of the ask
(`Requirement.Serves` with the condition of `SatisfiedAllowing`), and the ask is satisfied over
every claim at hand. -/
theorem Admit.product {evs : List (Evid m I)} {r : EContract m I} {lv : Level}
    (h : Admit evs r lv) : ∃ e ∈ evs, Serves e.contract r ∧
      (qOf e r lv).Serves
        (fun c => (qOf e r lv).required ≤ c.status ∧ ∀ a ∈ c.carried, a ∈ r.env)
        (claimsOf evs) e.claim ∧
      (qOf e r lv).SatisfiedAllowing r.env (claimsOf evs) := by
  obtain ⟨e, he, hs, hE, hP⟩ := h
  have hE' := hE rfl
  have hP' := hP rfl
  unfold eServesB at hE'
  unfold productB at hP'
  exact ⟨e, he, hs, (Assurance.Requirement.serves_iff (goodFor_iff _ _) _ _ _).1 hE',
    adopts_one.1 hP'⟩

/-- The status of a claim that is good for a `proven` ask. -/
theorem status_of_eServes {evs : List (Evid m I)} {r : EContract m I} {e : Evid m I}
    (h : eServesB evs r .proven e = true) : e.claim.status = .proven := by
  unfold eServesB at h
  simp only [Assurance.Requirement.serves, Bool.and_eq_true] at h
  exact proven_le ((goodFor_iff _ _ _).1 h.2.1).1

/-- **EC8, the proven path.** Admission at `proven` gives what the required contract states. -/
theorem Admit.holds_of_proven {evs : List (Evid m I)} {r : EContract m I}
    (h : Admit evs r .proven) : r.Holds := by
  obtain ⟨e, -, hs, hE, -⟩ := h
  exact serves_sound hs (e.sound (e.proven_kind (status_of_eServes (hE rfl))))

/-! ## EC10: reading more claims never admits more -/

theorem admit_antimono {evs evs' : List (Evid m I)} {r : EContract m I} {lv : Level}
    {e : Evid m I} (he : e ∈ evs') (hsub : ∀ c ∈ claimsOf evs', c ∈ claimsOf evs)
    (hs : Serves e.contract r) (hE : eServesB evs r lv e = true)
    (hP : productB evs r lv e = true) : Admit evs' r lv := by
  unfold eServesB at hE
  unfold productB at hP
  have hE' : (qOf e r lv).serves (goodFor (qOf e r lv) r.env) (claimsOf evs') e.claim = true := by
    simp only [Assurance.Requirement.serves, Bool.and_eq_true, List.all_eq_true] at hE ⊢
    exact ⟨hE.1, hE.2.1, fun d hd => hE.2.2 d (hsub d hd)⟩
  refine ⟨e, he, hs, fun _ => hE', fun _ => ?_⟩
  have hmem : e.claim ∈ claimsOf evs' := List.mem_map.2 ⟨e, he, rfl⟩
  have hsat := adopts_one.1 hP
  unfold productB
  apply adopts_one.2
  obtain ⟨-, href, hwr⟩ := hsat
  exact ⟨⟨e.claim, hmem, (Assurance.Requirement.serves_iff (goodFor_iff _ _) _ _ _).1 hE'⟩,
    fun c hc => href c (hsub c hc), ⟨hwr.1, fun c hc => hwr.2 c (hsub c hc)⟩⟩

/-- **EC10.** For a witness already in `evs`, evidence appended after it never turns a refusal
into an admission: an admission with `e ∈ evs` over `evs ++ more` is one over `evs`. New evidence
that itself serves can still admit. -/
theorem admit_of_append {evs more : List (Evid m I)} {r : EContract m I} {lv : Level}
    {e : Evid m I} (he : e ∈ evs) (hs : Serves e.contract r)
    (hE : eServesB (evs ++ more) r lv e = true) (hP : productB (evs ++ more) r lv e = true) :
    Admit evs r lv :=
  admit_antimono he (fun c hc => by
    simp only [claimsOf, List.map_append, List.mem_append] at hc ⊢; exact .inl hc) hs hE hP

/-! ## Realizations as evidence -/

/-- A product realization, over a range of the convention that its domain covers, is proof-kind
evidence. -/
def evidOfRealization {κ : Type} (r : Realization κ m I) (subject : String) (conv : Convention I)
    (convName : String) (params : List String) (range : List Assurance.Interval)
    (claim : Assurance.Claim)
    (wf : EContract.WF (m := m)
      ⟨⟨subject, r.impl⟩, conv, convName, .model, r.accuracy, params, range, []⟩)
    (cover : ∀ x, Within range (conv.args x) → r.domain (I.readIn x))
    (hs : claim.subject = some subject) (hd : claim.domain = some (rangeOf params range))
    (ha : claim.assumptions = []) : Evid m I where
  contract := ⟨⟨subject, r.impl⟩, conv, convName, .model, r.accuracy, params, range, []⟩
  kind := .proof
  claim := claim
  wf := wf
  subject_eq := hs
  domain_eq := hd
  env_eq := ha
  proven_kind := fun _ => rfl
  estimate_unknown := fun h => nomatch h
  sound := fun _ => ⟨rfl, fun x hx => r.realizes.2 x (cover x hx)⟩

end EvidenceContracts
