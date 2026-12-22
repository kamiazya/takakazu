import EvidenceContracts.P1a.S

/-!
# P1-a, design N: the method as carried names, one id (the comparison)

N is rebuilt as in `PREREG-P1-AMEND.md` §4.

- The method is in the contract's environment, as tag-level tokens (`tok_iff`) and parameter tokens
  (`params_tok`).
- An exact-range method carries the token of its range (`range_tok`).
- Every method of one contract shares one id, P0 D's `cidR` (`id_eqN`).
- The status is written by the issuer: N has no `status_eq`.

Admission is P0's two product calls on the requirement compiled for the witness (`compileN`). At
`proven` the compiled requirement is the user's (the GUARD); otherwise it is S's `askEnvR`.
-/

namespace EvidenceContracts.P1

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence

variable {α : Type} {m : α → Nat} {I : Interface α}

structure NEvid (m : α → Nat) (I : Interface α) extends Evid m I where
  method : Method
  outcome : Outcome
  kind_eq : kind = method.toKind
  tok_iff : ∀ t : Tag, ("method:" ++ t.text) ∈ contract.env ↔ (method.isRun = true ∧ method.tag = t)
  params_tok : method.isRun = true → ∀ n ∈ runTokens method, n ∈ contract.env
  range_tok : method.exactRange = true → rangeToken contract.params contract.range ∈ contract.env
  run_env : method.isRun = true → ∃ n ∈ contract.env, n.startsWith "env:" = true
  id_eqN : claim.id = cidR contract.key

def NEvid.toRec (e : NEvid m I) : MRec m I := ⟨e.contract, e.kind, e.claim, e.method, e.outcome⟩

/-- The requirement compiled for witness `e`, with the GUARD at `proven` when `guard` holds. -/
def compileNG (guard : Bool) (r : EContract m I) (lv : Level) (a : MethodAsk) (e : MRec m I) :
    EContract m I :=
  { r with env := if guard && lv == .proven then r.env else askEnvR .real e r a }

def compileN (r : EContract m I) (lv : Level) (a : MethodAsk) (e : MRec m I) : EContract m I :=
  compileNG true r lv a e

/-- N's admission, with the guard switchable (`guard = false` is MQ1-N). -/
def AdmitNG (guard : Bool) (es : List (NEvid m I)) (r : EContract m I) (lv : Level)
    (a : MethodAsk) : Prop :=
  userEnvOk r = true ∧ ∃ e ∈ es, a.closed e.method = true ∧
    Serves e.contract (compileNG guard r lv a e.toRec) ∧
    eServesB (es.map (·.toEvid)) (compileNG guard r lv a e.toRec) lv e.toEvid = true ∧
    productB (es.map (·.toEvid)) (compileNG guard r lv a e.toRec) lv e.toEvid = true

/-- **Admission in N.** -/
def AdmitN (es : List (NEvid m I)) (r : EContract m I) (lv : Level) (a : MethodAsk) : Prop :=
  AdmitNG true es r lv a

/-- N is P0's `Admit` on the compiled requirement: no combinator is added. -/
theorem AdmitNG.admit {g : Bool} {es : List (NEvid m I)} {r : EContract m I} {lv : Level}
    {a : MethodAsk} (h : AdmitNG g es r lv a) :
    ∃ e ∈ es, Admit (es.map (·.toEvid)) (compileNG g r lv a e.toRec) lv := by
  obtain ⟨-, e, he, -, hs, hE, hP⟩ := h
  exact ⟨e, he, e.toEvid, List.mem_map.2 ⟨e, he, rfl⟩, hs, fun _ => hE, fun _ => hP⟩

/-- **Q1 (N), with or without the guard.** The proof does not use the guard: MQ1-N is redundant
with `proven_kind`, `kind_eq` and `sound` (amendment §2). -/
theorem Q1_N {g : Bool} {es : List (NEvid m I)} {r : EContract m I} {a : MethodAsk}
    (h : AdmitNG g es r .proven a) : ∃ e ∈ es, e.method.tag = .proof ∧ e.contract.Holds := by
  obtain ⟨-, e, he, -, -, hE, -⟩ := h
  have hk : e.kind = .proof := e.proven_kind (status_of_eServes hE)
  exact ⟨e, he, (Method.toKind_proof_iff _).1 (e.kind_eq.symm.trans hk), e.sound hk⟩

/-- CX1, under the rebuilt N: a proof-tag record carries no method token. -/
theorem NEvid.no_token_of_proof (e : NEvid m I) (h : e.method.tag = .proof) (t : Tag) :
    ("method:" ++ t.text) ∉ e.contract.env := fun hm => by
  have := ((e.tok_iff t).1 hm).1
  rw [Method.isRun_iff] at this
  exact this h

/-- **Q9 (N).** Holds by type in the rebuilt N as well. -/
theorem Q9_N (e : NEvid m I) (h : e.method.isRun = true) :
    ∃ n ∈ e.contract.env, n.startsWith "env:" = true := e.run_env h

/-- The decidable part of `AdmitNG` for one witness. -/
def admitNB (g : Bool) (es : List (NEvid m I)) (r : EContract m I) (lv : Level) (a : MethodAsk)
    (e : NEvid m I) : Bool :=
  a.closed e.method && servesKey e.contract.key (compileNG g r lv a e.toRec).key &&
    eServesB (es.map (·.toEvid)) (compileNG g r lv a e.toRec) lv e.toEvid &&
    productB (es.map (·.toEvid)) (compileNG g r lv a e.toRec) lv e.toEvid

theorem admitN_of {g : Bool} {es : List (NEvid m I)} {r : EContract m I} {lv : Level}
    {a : MethodAsk} {e : NEvid m I} (he : e ∈ es) (hh : e.contract.handle = r.handle)
    (hc : e.contract.conv = r.conv) (hb : (userEnvOk r && admitNB g es r lv a e) = true) :
    AdmitNG g es r lv a := by
  simp only [admitNB, Bool.and_eq_true] at hb
  exact ⟨hb.1, e, he, hb.2.1.1.1, ⟨hh, hc, hb.2.1.1.2⟩, hb.2.1.2, hb.2.2⟩

theorem not_admitN_of {g : Bool} {es : List (NEvid m I)} {r : EContract m I} {lv : Level}
    {a : MethodAsk} (h : (!userEnvOk r || es.all fun e => !admitNB g es r lv a e) = true) :
    ¬ AdmitNG g es r lv a := by
  rintro ⟨hu, e, he, hcl, hs, hE, hP⟩
  rw [hu, Bool.not_true, Bool.false_or] at h
  have := List.all_eq_true.1 h e he
  simp [admitNB, hcl, hs.key, hE, hP] at this

end EvidenceContracts.P1
