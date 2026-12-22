import EvidenceContracts.P1a.Controls

/-!
# P1-a: the remaining registered items

- Q7 as registered, over all inputs: false for S (a counterexample).
- Q8: the typed join for S (`Join`, within N3's 15 lines), with CX5 as its mutant (MQ8), and
  Q8 for N on the product's `deriveAbout`.
- S8: the research claim of P0's `evidOfRealization` against the product's claim.
- CX12 under both forms of `AdmitN` that the pre-registration states.
- P0's controls K1–K7 (with K5a, K5b, K6b), KREF, KREF2, KSUP and KSR, and the reuse cases R2–R5,
  under each run method (`RunM`), for S and for N.

Pre-registration: `PREREG-P1.md` §4–§5, `PREREG-P1-AMEND.md` §4, §6, §7 and §12 (N3).
-/

namespace EvidenceContracts.P1

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open Evidentc.Realization.Examples

variable {α : Type} {m : α → Nat} {I : Interface α}

/-! ## Q7 over all inputs is false for S -/

/-- A sampled pass of the same contract as `smE 0 65535`, with a distribution the ask does not
accept. -/
def smG : MEvid scale W :=
  mE (ct hFixed (.within 2) 0 65535
    ["env:a", toolCompiled, "method:sampled", "param:gauss/1000", rangeToken ["x"] [⟨0, 65535⟩]])
    (.sampled "gauss" 1000) wfW

/-- **Q7 is false for S.** `smG` is not refuted and the ask does not accept its method (its
distribution fails `ParamAsk.ok`), yet adding it defeats the witness: it has the witness's tag,
so its id, and its `param:` token is not allowed (F1). The record is an instance of Q7′'s
registered limit, but Q7's statement does not exclude it. -/
theorem Q7_S_false : AdmitM [smE 0 65535] (rq 0 65535) .tested aSmp ∧
    smG.claim.status ≠ .refuted ∧ aSmp.closed smG.method = false ∧
    ¬ AdmitM [smG, smE 0 65535] (rq 0 65535) .tested aSmp :=
  ⟨admitM_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel), by decide, by decide +kernel,
    not_admitM_of (by decide +kernel)⟩

/-! ## Q8: a derived claim keeps its method -/

/-- **Q8's typed join (S).** A conclusion whose method is its premises' method; its id then
carries that method's tag (`id_eq`). -/
structure Join (m : α → Nat) (I : Interface α) where
  premises : List (MEvid m I)
  conclusion : MEvid m I
  same : ∀ p ∈ premises, p.method = conclusion.method

/-- **Q8 (S).** A conclusion is never admitted under an ask that refuses a premise's method. -/
theorem Q8_S {j : Join m I} {r : EContract m I} {lv : Level} {a : MethodAsk} {p : MEvid m I}
    (hp : p ∈ j.premises) (hx : a.closed p.method = false) : ¬ AdmitM [j.conclusion] r lv a := by
  rintro ⟨-, d, hd, hc, -⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
  rw [List.mem_singleton.1 he] at hc
  change a.closed j.conclusion.method = true at hc
  rw [← j.same p hp, hx] at hc
  cases hc

/-- A conclusion `within 4` from the sampled premise `smE 0 65535`. -/
def j8 : Join scale W where
  premises := [smE 0 65535]
  conclusion := mE (ct hFixed (.within 4) 0 65535 (envS 0 65535)) smp wfW
  same := fun p hp => by rw [List.mem_singleton.1 hp]; rfl

/-- Q8 on its fixture: refused by the exhaustive-only ask, admitted by the sampled ask. -/
theorem Q8_S_fixture : ¬ AdmitM [j8.conclusion] (rq 0 65535 (.within 4)) .tested aExhOnly ∧
    AdmitM [j8.conclusion] (rq 0 65535 (.within 4)) .tested aSmp :=
  ⟨Q8_S (p := smE 0 65535) (List.mem_singleton.2 rfl) (by decide +kernel),
    admitM_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)⟩

/-- **CX5 (MQ8: the deriver chooses the conclusion's method and id).** The same conclusion,
named `…/exhaustiveRun` from the sampled premise, is admitted by the exhaustive-only ask. -/
def cx5 : MRec scale W :=
  rawR (ct hFixed (.within 4) 0 65535 envE) .exhaustiveRun
    (idOf (ct hFixed (.within 4) 0 65535 envE) .exhaustiveRun) .tested exh

theorem CX5 : AdmitR .real [cx5] (rq 0 65535 (.within 4)) .tested aExhOnly :=
  admitR_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)

/-- No `Join` from the sampled premise has that conclusion's method. -/
theorem CX5_unbuildable (j : Join scale W) (hp : smE 0 65535 ∈ j.premises) :
    j.conclusion.method ≠ exh := fun h => by
  have h' : smp = exh := (j.same _ hp).trans h
  cases h'

/-- The conclusion of N: the product's `deriveAbout` over the premise's subject and range. -/
def d8N (ps : List Assurance.Claim) : Assurance.Claim :=
  Assurance.deriveAbout (some fixedSubject) (some (rangeOf ["x"] [⟨0, 65535⟩]))
    (cidR (rq 0 65535 (.within 4)).key) "" "" ps

/-- **Q8 (N).** The derived claim carries the premise's method token
(`combineAssumptions_superset`), so the requirement compiled for an exhaustive witness, which
does not allow it, is not served; the same derivation from an exhaustive premise is. -/
theorem Q8_N : "method:sampled" ∈ (d8N [smN.claim]).assumptions ∧
    (d8N [smN.claim]).status = .tested ∧
    eServesC [d8N [smN.claim]] (rq 0 65535 (.within 4) envE) .tested (d8N [smN.claim]) = false ∧
    eServesC [d8N [(exN 0 65535).claim]] (rq 0 65535 (.within 4) envE) .tested
      (d8N [(exN 0 65535).claim]) = true :=
  ⟨Assurance.combineAssumptions_superset (List.mem_singleton_self _) (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## S8: the proof path and the product claim -/

/-- P0's `evidOfRealization` on the product's `split`, issuing the research claim under `cidR`. -/
def s8E : Evid scale W :=
  evidOfRealization split splitSubject wordConvention "word" ["x"] [⟨0, maxW⟩]
    (claimOf (ct hSplit .exact 0 maxW) (cidR (ct hSplit .exact 0 maxW).key) .proven) wfW
    (fun x _ => x.isLt) rfl rfl rfl

/-- The product's claim for `split`, as its examples state it. -/
def s8P : Assurance.Claim :=
  Evidentc.Realization.Examples.provenAbout "scale.split.realizes" .rust splitRust 0 4294967295

/-- **S8.** The research claim has the product claim's status, subject and domain; only the id
differs. The product's `Realization.claim` is unchanged, and S's proof record of the same
contract issues exactly the research claim. -/
theorem S8 : s8E.claim.status = s8P.status ∧ s8E.claim.subject = s8P.subject ∧
    s8E.claim.domain = s8P.domain ∧ s8E.claim.id ≠ s8P.id ∧ split.claim = s8P.id ∧
    (mE (ct hSplit .exact 0 maxW) (.proof "split.realizes") wfW
      (hs := fun _ => split_holds _ rfl _ _)).claim = s8E.claim :=
  ⟨rfl, rfl, rfl, by decide +kernel, rfl, rfl⟩

/-! ## CX12 under both registered forms of `AdmitN` -/

/-- N's admission with the method test as a parameter: `MethodAsk.closed` is the amended form
(`AdmitN`); `fun _ _ => true` is P1 §3's form, P0's `Admit` on the compiled requirement alone. -/
def AdmitNC (cl : MethodAsk → Method → Bool) (es : List (NEvid m I)) (r : EContract m I)
    (lv : Level) (a : MethodAsk) : Prop :=
  userEnvOk r = true ∧ ∃ e ∈ es, cl a e.method = true ∧
    Serves e.contract (compileN r lv a e.toRec) ∧
    eServesB (es.map (·.toEvid)) (compileN r lv a e.toRec) lv e.toEvid = true ∧
    productB (es.map (·.toEvid)) (compileN r lv a e.toRec) lv e.toEvid = true

theorem AdmitNC_closed (es : List (NEvid m I)) (r : EContract m I) (lv : Level) (a : MethodAsk) :
    AdmitNC MethodAsk.closed es r lv a ↔ AdmitN es r lv a := Iff.rfl

/-- P1 §3's form. -/
def AdmitN0 : List (NEvid m I) → EContract m I → Level → MethodAsk → Prop :=
  AdmitNC fun _ _ => true

/-- MQ3 for N: the closure replaced by exact tag equality. -/
def AdmitNX : List (NEvid m I) → EContract m I → Level → MethodAsk → Prop :=
  AdmitNC fun a μ => a.accept μ.tag && a.params.ok μ

/-- **CX12, both forms.** The proof record `pfN` under the sampled-only ask at `tested`:
refused by the amended `AdmitN`, admitted by P1 §3's `AdmitN0` (CX12 as predicted there). -/
theorem CX12_both : ¬ AdmitN [pfN] (rq 0 65535 (env := [])) .tested aSmpOnly ∧
    AdmitN0 [pfN] (rq 0 65535 (env := [])) .tested aSmpOnly :=
  ⟨CX12_N.1, ⟨rfl, pfN, List.mem_singleton.2 rfl, rfl, ⟨rfl, rfl, by decide +kernel⟩,
    by decide +kernel, by decide +kernel⟩⟩

/-- **MQ3 for N, both forms.** Under the amended form MQ3 refuses Q3's fixture, so it is not
vacuous; under `AdmitN0` the fixture is admitted with or without the closure, since that form
reads no method test (MQ3 vacuous, as P1 predicted from CX12). -/
theorem MQ3_N_both : ¬ AdmitNX [r1N] r1Req .tested aExh ∧ AdmitN0 [r1N] r1Req .tested aExh :=
  ⟨fun ⟨_, e, he, hc, _⟩ => by rw [List.mem_singleton.1 he] at hc; exact absurd hc (by decide),
    ⟨rfl, r1N, List.mem_singleton.2 rfl, rfl, ⟨rfl, rfl, by decide +kernel⟩, by decide +kernel,
      by decide +kernel⟩⟩

/-! ## The run methods, generically -/

inductive RunM where
  | exhaustive
  | examples
  | sampled
  | propertyBased
  deriving DecidableEq, Repr

def pbt : Method := .propertyBased "gen" 1000

def RunM.meth : RunM → Method
  | .exhaustive => exh
  | .examples => .examples
  | .sampled => smp
  | .propertyBased => pbt

theorem RunM.not_proof (ρ : RunM) : ρ.meth.toKind ≠ .proof := by cases ρ <;> decide
theorem RunM.tag_ne (ρ : RunM) : ρ.meth.tag ≠ .proof := by cases ρ <;> decide

/-- The ask of a run method: its tag (and anything stronger), with the fixtures' parameters. -/
def aR (ρ : RunM) : MethodAsk :=
  { accept := fun t => t == ρ.meth.tag, params := { dists := ["uniform"], gens := ["gen"] } }

def envName : Bool → String
  | false => "env:a"
  | true => "env:b"

def rtok (μ : Method) (lo hi : Int) : List String :=
  if μ.exactRange then [rangeToken ["x"] [⟨lo, hi⟩]] else []

/-- A run's environment: a named environment, the evaluator, the method's tokens and, for an
exact-range method, the range token. -/
def envR (ρ : RunM) (b : Bool) (lo hi : Int) : List String :=
  [envName b, toolCompiled] ++ runTokens ρ.meth ++ rtok ρ.meth lo hi

theorem envR_named (ρ : RunM) (b : Bool) (lo hi : Int) :
    ∃ n ∈ envR ρ b lo hi, n.startsWith "env:" = true :=
  ⟨envName b, by simp [envR], by cases b <;> decide +kernel⟩

theorem envR_rt (ρ : RunM) (b : Bool) (lo hi : Int) (h : ρ.meth.exactRange = true) :
    rangeToken ["x"] [⟨lo, hi⟩] ∈ envR ρ b lo hi := by simp [envR, rtok, h]

theorem envR_par (ρ : RunM) (b : Bool) (lo hi : Int) : ∀ n ∈ runTokens ρ.meth, n ∈ envR ρ b lo hi :=
  fun n hn => by simp [envR, hn]

theorem method_ne_range (s s' : String) : "method:" ++ s ≠ "range:" ++ s' := fun h => by
  have := congrArg String.toList h
  simp only [String.toList_append] at this
  exact absurd (List.cons.inj this).1 (by decide +kernel)

theorem envR_tok (ρ : RunM) (b : Bool) (lo hi : Int) (t : Tag) :
    ("method:" ++ t.text) ∈ envR ρ b lo hi ↔ (ρ.meth.isRun = true ∧ ρ.meth.tag = t) := by
  have hr : ("method:" ++ t.text) ∉ rtok ρ.meth lo hi := by
    unfold rtok
    split
    · simp only [List.mem_singleton, rangeToken]; exact method_ne_range _ _
    · simp
  unfold envR
  rw [List.mem_append, or_iff_left hr]
  cases ρ <;> cases b <;> cases t <;> decide +kernel

/-- An S run record of `ct h acc lo hi`, in environment `b`. -/
def rS (ρ : RunM) (h : Handle W) (acc : Accuracy) (lo hi : Int) (b : Bool := false)
    (conv : Convention W := wordConvention) (cn : String := "word") (ed : ErrorDef := .model)
    (hconv : ∀ x, (conv.args x).length = 1 := by intro _; rfl) : MEvid scale W :=
  mE (ct h acc lo hi (envR ρ b lo hi) conv cn ed) ρ.meth (ct_wf h acc lo hi _ conv cn ed hconv)
    (hs := fun hk => absurd hk ρ.not_proof) (hrun := fun _ => envR_named ρ b lo hi)
    (hrt := envR_rt ρ b lo hi) (hcx := fun _ h => by cases h)
    (hpp := fun h => absurd h ρ.tag_ne)

/-- The same record in N, `tested` as its issuer writes it. -/
def rN (ρ : RunM) (h : Handle W) (acc : Accuracy) (lo hi : Int) (b : Bool := false)
    (conv : Convention W := wordConvention) (cn : String := "word") (ed : ErrorDef := .model)
    (hconv : ∀ x, (conv.args x).length = 1 := by intro _; rfl) : NEvid scale W :=
  nE (ct h acc lo hi (envR ρ b lo hi) conv cn ed) ρ.meth .tested (ct_wf h acc lo hi _ conv cn ed hconv)
    (hpk := fun h => nomatch h) (hs := fun hk => absurd hk ρ.not_proof)
    (htok := envR_tok ρ b lo hi) (hpar := fun _ => envR_par ρ b lo hi)
    (hrt := envR_rt ρ b lo hi) (hrun := fun _ => envR_named ρ b lo hi)

/-- P0's KSUP, KSR proof records in S and in N. -/
def ksupM : MEvid scale W :=
  mE (ct hMixed .exact 0 93623) (.proof "mixed.realizes") wfW (hs := fun _ => mixed_holds 0 93623)
def ksupN : NEvid scale W :=
  nE (ct hMixed .exact 0 93623) (.proof "mixed.realizes") .proven wfW
    (hs := fun _ => mixed_holds 0 93623)
def ksrEM : MEvid scale W :=
  mE (ct hSplit .exact 0 65535) (.proof "split.realizes") wfW (hs := fun _ => split_holds .exact rfl _ _)
def ksrFM : MEvid scale W :=
  mE (ct hSplit .exact 0 93623) (.proof "split.realizes") wfW (hs := fun _ => split_holds .exact rfl _ _)
def ksrEN : NEvid scale W :=
  nE (ct hSplit .exact 0 65535) (.proof "split.realizes") .proven wfW
    (hs := fun _ => split_holds .exact rfl _ _)
def ksrFN : NEvid scale W :=
  nE (ct hSplit .exact 0 93623) (.proof "split.realizes") .proven wfW
    (hs := fun _ => split_holds .exact rfl _ _)

/-- A case: the records, the use, the level and the method ask. -/
abbrev CaseS := List (MEvid scale W) × EContract scale W × Level × MethodAsk
abbrev CaseN := List (NEvid scale W) × EContract scale W × Level × MethodAsk

/-- P0's misuse controls that a Boolean decides, under run method `ρ`, in P0's order: K1, K2, K3,
K4, K7, KREF, KREF2. The use is P0's, with the user's environment `uEnv`. (K5a, K5b, K6, K6b and
KSUP differ in a handle or a convention, which no Boolean reads; they are below.) -/
def kCasesS (ρ : RunM) : List CaseS :=
  [([rS ρ hFixed (.within 2) 0 65535], rq 0 65535 .exact, .tested, aR ρ),
   ([rS ρ hFixed (.within 4) 0 65535], rq 0 65535 (.within 1), .tested, aR ρ),
   ([rS ρ hFixed (.within 2) 0 65535 (ed := edDirect)], rq 0 65535, .tested, aR ρ),
   ([rS ρ hFixed (.within 2) 0 65535], rq 0 93623, .tested, aR ρ),
   ([rS ρ hFixed (.within 2) 0 65535 (b := true)], rq 0 65535, .tested, aR ρ),
   ([rS ρ hFixed (.within 2) 65536 100000, cxE 93624], rq 65536 100000, .tested, aR ρ),
   ([rS ρ hFixed .exact 65536 100000, cxE 93624], rq 65536 100000 .exact, .tested, aR ρ)]

def kCasesN (ρ : RunM) : List CaseN :=
  [([rN ρ hFixed (.within 2) 0 65535], rq 0 65535 .exact, .tested, aR ρ),
   ([rN ρ hFixed (.within 4) 0 65535], rq 0 65535 (.within 1), .tested, aR ρ),
   ([rN ρ hFixed (.within 2) 0 65535 (ed := edDirect)], rq 0 65535, .tested, aR ρ),
   ([rN ρ hFixed (.within 2) 0 65535], rq 0 93623, .tested, aR ρ),
   ([rN ρ hFixed (.within 2) 0 65535 (b := true)], rq 0 65535, .tested, aR ρ),
   ([rN ρ hFixed (.within 2) 65536 100000, cxN], rq 65536 100000, .tested, aR ρ),
   ([rN ρ hFixed .exact 65536 100000, cxN], rq 65536 100000 .exact, .tested, aR ρ)]

/-- A refusal record by record: another handle, another convention, or the Boolean part. -/
theorem not_admitM_each {es : List (MEvid m I)} {r : EContract m I} {lv : Level} {a : MethodAsk}
    (h : ∀ e ∈ es, e.contract.handle ≠ r.handle ∨ e.contract.conv ≠ r.conv ∨
      admitRB .real (es.map MEvid.toRec) r lv a e.toRec = false) : ¬ AdmitM es r lv a := by
  rintro ⟨-, d, hd, hc, hs, hE, hP⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
  rcases h e he with h1 | h1 | h1
  · exact h1 hs.handle
  · exact h1 hs.conv
  · simp [admitRB, hc, hs.key, hE, hP] at h1

theorem not_admitN_each {es : List (NEvid m I)} {r : EContract m I} {lv : Level} {a : MethodAsk}
    (h : ∀ e ∈ es, e.contract.handle ≠ r.handle ∨ e.contract.conv ≠ r.conv ∨
      admitNB true es r lv a e = false) : ¬ AdmitN es r lv a := by
  rintro ⟨-, e, he, hc, hs, hE, hP⟩
  rcases h e he with h1 | h1 | h1
  · exact h1 hs.handle
  · exact h1 hs.conv
  · simp [admitNB, hc, hs.key, hE, hP] at h1

/-- **K5a, K5b, K6, K6b and KSUP under every run method (S): refused**, by the handle or the
convention, and, for KSUP's run record, by the Boolean part (a run is not `proven`). -/
theorem K5_K6_KSUP_S (ρ : RunM) :
    ¬ AdmitM [rS ρ hSplit .exact 0 maxW] (rq 0 65535) .tested (aR ρ) ∧
    ¬ AdmitM [rS ρ hFixed (.within 2) 0 65535] (ct hMixed (.within 2) 0 65535 uEnv) .tested (aR ρ) ∧
    ¬ AdmitM [rS ρ hFixed (.within 2) 0 65535 (conv := flipConvention) (cn := "flip")]
      (rq 0 65535) .tested (aR ρ) ∧
    ¬ AdmitM [rS ρ hFixed (.within 2) 0 65535 (conv := flipConvention)] (rq 0 65535) .tested (aR ρ) ∧
    ¬ AdmitM [rS ρ hFixed .exact 0 65535, ksupM] (rq 0 65535 .exact) .proven (aR ρ) := by
  refine ⟨not_admitM_each fun e he => ?_, not_admitM_each fun e he => ?_,
    not_admitM_each fun e he => ?_, not_admitM_each fun e he => ?_, not_admitM_each fun e he => ?_⟩
  · rw [List.mem_singleton.1 he]; exact .inl split_ne_fixed
  · rw [List.mem_singleton.1 he]; exact .inl fixed_ne_mixed
  · rw [List.mem_singleton.1 he]; exact .inr (.inl flip_ne_word)
  · rw [List.mem_singleton.1 he]; exact .inr (.inl flip_ne_word)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · cases ρ <;> exact .inr (.inr (by decide +kernel))
    · exact .inl mixed_ne_fixed

theorem K5_K6_KSUP_N (ρ : RunM) :
    ¬ AdmitN [rN ρ hSplit .exact 0 maxW] (rq 0 65535) .tested (aR ρ) ∧
    ¬ AdmitN [rN ρ hFixed (.within 2) 0 65535] (ct hMixed (.within 2) 0 65535 uEnv) .tested (aR ρ) ∧
    ¬ AdmitN [rN ρ hFixed (.within 2) 0 65535 (conv := flipConvention) (cn := "flip")]
      (rq 0 65535) .tested (aR ρ) ∧
    ¬ AdmitN [rN ρ hFixed (.within 2) 0 65535 (conv := flipConvention)] (rq 0 65535) .tested (aR ρ) ∧
    ¬ AdmitN [rN ρ hFixed .exact 0 65535, ksupN] (rq 0 65535 .exact) .proven (aR ρ) := by
  refine ⟨not_admitN_each fun e he => ?_, not_admitN_each fun e he => ?_,
    not_admitN_each fun e he => ?_, not_admitN_each fun e he => ?_, not_admitN_each fun e he => ?_⟩
  · rw [List.mem_singleton.1 he]; exact .inl split_ne_fixed
  · rw [List.mem_singleton.1 he]; exact .inl fixed_ne_mixed
  · rw [List.mem_singleton.1 he]; exact .inr (.inl flip_ne_word)
  · rw [List.mem_singleton.1 he]; exact .inr (.inl flip_ne_word)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · cases ρ <;> exact .inr (.inr (by decide +kernel))
    · exact .inl mixed_ne_fixed

def refS (x : CaseS) : Bool :=
  !userEnvOk x.2.1 ||
    (x.1.map MEvid.toRec).all fun e => !admitRB .real (x.1.map MEvid.toRec) x.2.1 x.2.2.1 x.2.2.2 e

def refN (x : CaseN) : Bool :=
  !userEnvOk x.2.1 || x.1.all fun e => !admitNB true x.1 x.2.1 x.2.2.1 x.2.2.2 e

theorem kCasesS_refused (ρ : RunM) : (kCasesS ρ).all refS = true := by
  cases ρ <;> decide +kernel

theorem kCasesN_refused (ρ : RunM) : (kCasesN ρ).all refN = true := by
  cases ρ <;> decide +kernel

/-- **P0's controls under every run method (S): all refused.** -/
theorem K_S_all (ρ : RunM) : ∀ x ∈ kCasesS ρ, ¬ AdmitM x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  fun x hx => not_admitM_of (List.all_eq_true.1 (kCasesS_refused ρ) x hx)

/-- **P0's controls under every run method (N): all refused.** -/
theorem K_N_all (ρ : RunM) : ∀ x ∈ kCasesN ρ, ¬ AdmitN x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  fun x hx => not_admitN_of (List.all_eq_true.1 (kCasesN_refused ρ) x hx)

/-- The control of the grid: each method's record is admitted for its own contract. -/
theorem K_ctrl (ρ : RunM) : AdmitM [rS ρ hFixed (.within 2) 0 65535] (rq 0 65535) .tested (aR ρ) ∧
    AdmitN [rN ρ hFixed (.within 2) 0 65535] (rq 0 65535) .tested (aR ρ) := by
  cases ρ <;> exact ⟨admitM_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel),
    admitN_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)⟩

set_option maxHeartbeats 800000 in
/-- **KSR under every run method.** S admits through `ksrEM` itself, since the run record has its
own id; N refuses `ksrEM` as witness (the run shares its id and carries tokens the guarded
`proven` requirement does not allow, F1) and admits through `ksrFN`, as P0 does. The four
methods' kernel checks exceed the default heartbeat budget of one declaration. -/
theorem KSR_S_N (ρ : RunM) :
    admitRB .real ([ksrEM, rS ρ hSplit .exact 0 65535, ksrFM].map MEvid.toRec)
        (ct hSplit .exact 0 65535 uEnv) .proven aProof ksrEM.toRec = true ∧
      AdmitM [ksrEM, rS ρ hSplit .exact 0 65535, ksrFM] (ct hSplit .exact 0 65535 uEnv) .proven
        aProof ∧
      admitNB true [ksrEN, rN ρ hSplit .exact 0 65535, ksrFN] (ct hSplit .exact 0 65535 uEnv)
        .proven aProof ksrEN = false ∧
      AdmitN [ksrEN, rN ρ hSplit .exact 0 65535, ksrFN] (ct hSplit .exact 0 65535 uEnv) .proven
        aProof := by
  cases ρ <;> exact ⟨by decide +kernel,
    admitM_of (List.mem_cons_self ..) rfl rfl (by decide +kernel), by decide +kernel,
    admitN_of (e := ksrFN) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      rfl rfl (by decide +kernel)⟩

/-! ## The reuse cases under every run method -/

/-- R2 (within 1 gives within 4), R3 (a wider range gives a narrower one) and R5's three tiers,
under run method `ρ`, in S and in N. R3 is admitted for `exhaustive` only (Q4 refuses the exact-
range methods, as registered). -/
theorem R2_all (ρ : RunM) :
    AdmitM [rS ρ hFixed (.within 1) 0 65535] (rq 0 65535 (.within 4)) .tested (aR ρ) ∧
    AdmitN [rN ρ hFixed (.within 1) 0 65535] (rq 0 65535 (.within 4)) .tested (aR ρ) := by
  cases ρ <;> exact ⟨admitM_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel),
    admitN_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)⟩

theorem R3_exh : AdmitM [rS .exhaustive hFixed (.within 2) 0 93623] (rq 65536 93623) .tested
      (aR .exhaustive) ∧
    AdmitN [rN .exhaustive hFixed (.within 2) 0 93623] (rq 65536 93623) .tested (aR .exhaustive) :=
  ⟨admitM_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel),
    admitN_of (List.mem_singleton.2 rfl) rfl rfl (by decide +kernel)⟩

theorem R3_exact_range (ρ : RunM) (h : ρ ≠ .exhaustive) :
    ¬ AdmitM [rS ρ hFixed (.within 2) 0 93623] (rq 65536 93623) .tested (aR ρ) ∧
    ¬ AdmitN [rN ρ hFixed (.within 2) 0 93623] (rq 65536 93623) .tested (aR ρ) := by
  cases ρ
  · exact absurd rfl h
  all_goals exact ⟨not_admitM_of (by decide +kernel), not_admitN_of (by decide +kernel)⟩

/-- R4 is not expressible for a run: a run's environment is never empty (`run_env`). -/
theorem R4_run (e : MEvid m I) (h : e.method.isRun = true) : e.contract.env ≠ [] := fun he => by
  obtain ⟨n, hn, -⟩ := e.run_env h
  rw [he] at hn
  cases hn

/-- R5: a proof, a run of method `ρ` and a sampled counterexample. Tier 1 (proven) and tier 2
(the run, tested) are admitted; tier 3, whose range reaches the counterexample, is refused. -/
theorem R5_S (ρ : RunM) :
    AdmitM [pfE, rS ρ hFixed (.within 2) 65536 93623, cxE 93624] (rq 0 65535) .proven aProof ∧
    AdmitM [pfE, rS ρ hFixed (.within 2) 65536 93623, cxE 93624] (rq 65536 93623) .tested (aR ρ) ∧
    ¬ AdmitM [pfE, rS ρ hFixed (.within 2) 65536 93623, cxE 93624] (rq 65536 93624) .tested
      (aR ρ) := by
  cases ρ <;> exact ⟨admitM_of (List.mem_cons_self ..) rfl rfl (by decide +kernel),
    admitM_of (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl rfl (by decide +kernel),
    not_admitM_of (by decide +kernel)⟩

theorem R5_N (ρ : RunM) :
    AdmitN [pfN, rN ρ hFixed (.within 2) 65536 93623, cxN] (rq 0 65535) .proven aProof ∧
    AdmitN [pfN, rN ρ hFixed (.within 2) 65536 93623, cxN] (rq 65536 93623) .tested (aR ρ) ∧
    ¬ AdmitN [pfN, rN ρ hFixed (.within 2) 65536 93623, cxN] (rq 65536 93624) .tested
      (aR ρ) := by
  cases ρ <;> exact ⟨admitN_of (List.mem_cons_self ..) rfl rfl (by decide +kernel),
    admitN_of (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl rfl (by decide +kernel),
    not_admitN_of (by decide +kernel)⟩

end EvidenceContracts.P1
