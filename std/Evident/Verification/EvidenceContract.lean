-- SPDX-License-Identifier: MIT OR Apache-2.0
import Evident.Computation.Realization
import Evident.Verification.Assurance

/-!
# Evidence held against a structural contract

A claim of the assurance model (`Assurance.Claim`) records a status about an id, a subject and
a range. It does not say which implementation, which reading of the inputs, which error
definition or which accuracy it is about. This module adds that: an `EvidenceContract` names
everything a piece of evidence is about, and an `EvidenceContract.Evidence` is a contract with
the claim that records it, tied to it by field invariants.

The module holds four things, and changes none of the definitions of the assurance model:

* **The structural contract check**, `EvidenceContract.Serves e r`: the provided contract `e`
  gives the required contract `r`. The implementation and the reading of the inputs are equal
  (as functions: they are compared by proof, never by a name), the subject and the error
  definition are equal, the accuracy of `e` implies that of `r` (`Accuracy.implies`), the
  parameter names are equal, the range of `r` lies inside the range of `e`, and `e` needs no
  environment name that `r` does not allow. It is sound: what `e` states gives what `r` states
  (`EvidenceContract.serves_sound`). No id is ever a ground for it.
* **The identity of a claim**, `EvidenceContract.claimId`: the id of the claim of a
  piece of evidence is computed from the contract's subject, error definition and parameter
  names, length-prefixed, and nothing else; the type of `Evidence` enforces it (`id_eq`).
  Contracts that serve one another share it (`EvidenceContract.claimId_of_serves`), so every
  record of a family, refutations included, is read by the requirement of any member of the
  family. The id selects what is read; it grants nothing. Reading only the records filed under
  the id (`EvidenceContract.hit`) decides exactly as reading all of them: for the alternative
  rule always (`EvidenceContract.admitsW2o_hit_iff`), and for the current rule at every
  required status but `refuted` (`EvidenceContract.admits_hit_iff`); not for the fail-closed
  rule, which reads refutations under every id (`EvidenceContract.not_admitsW2oSafe_hit_iff`).
* **Two decision rules over the same records.** `EvidenceContract.Admits` is the current rule:
  some record serves the contract structurally, its own claim serves the requirement of the
  contract by `Requirement.Serves`, and the requirement is satisfied over every claim at hand
  by `Requirement.SatisfiedAllowing`, the assurance model's rule as it stands.
  `EvidenceContract.AdmitsW2o` is an alternative that a consumer opts into by
  calling it; no definition of the assurance model refers to it. It keeps the witness and the
  well-formed ranges of the current rule, drops the defeat of a witness by a weaker record over
  the same range, and replaces the refutation clause: a refuted record blocks only when the
  required contract implies its contract (implementation, reading of the inputs, subject, error
  definition and parameter names equal, the required accuracy implies the refuted one), and
  their ranges are not provably disjoint (`EvidenceContract.ImpliedOverlap`).
* **A fail-closed variant of the alternative rule**, `EvidenceContract.AdmitsW2oSafe`, also opt-in.
  It reverses the burden of the refutation clause: every refuted record at hand, under any id,
  blocks unless it is provably irrelevant to the ask, that is, written under the reading of the
  inputs and the parameter names of the ask over a range provably disjoint from the ask's
  (`EvidenceContract.SetAside`).

Every piece of evidence is well-formed (`EvidenceContract.WF`): one interval for each
parameter name, distinct names, and one coordinate for each interval on every input. So the
range a claim states is the range its contract states, and a `proven` claim holds on every
point of it (`EvidenceContract.Evidence.holds_on_claim_domain`); a contract that a record
serves is well-formed too (`EvidenceContract.Serves.wf`).

## What is proved about the two rules

* **Conservativity.** Every admission of the current rule is one of the alternative rule, at
  every required status but `refuted` (`EvidenceContract.admitsW2o_of_admits`).
* **Where they differ, and why.** When the alternative rule admits and the current rule
  refuses, its witness is defeated in the current rule either by a record over the same range
  that does not reach the level, or by a refutation that the assurance model applies but whose
  contract the required one does not imply (`EvidenceContract.admitsW2o_not_admits`). The
  controls at the end of this module show that each kind occurs: a true tested record of a
  weaker contract beside a proof, an estimate beside a tested record, a refutation of a
  contract with a stronger accuracy, and a refutation under another reading of the inputs.
* **Adding valid evidence.** Adding a record that is not refuted, over a well-formed range or
  none, never turns an admission of the alternative rule into a refusal; the added record's
  truth is not assumed (`EvidenceContract.admitsW2o_of_add`). The current rule does not have
  this property: a control adds an estimate that refutes nothing and turns an admission into a
  refusal.
* **Refutations.** A refuted record whose contract the required one implies, the environment
  apart, blocks both rules (`EvidenceContract.not_admitsW2o_of_refuted_implied`,
  `EvidenceContract.not_admits_of_refuted_implied`), and so does a refuted record whose ranges
  only overlap (`EvidenceContract.not_admitsW2o_of_implied_overlap`,
  `EvidenceContract.not_admits_of_implied_overlap`).
* **Safety.** An admission at `proven` gives what the required contract states
  (`EvidenceContract.holds_of_admitsW2o_proven`); an admitted contract is well-formed
  (`EvidenceContract.wf_of_admitsW2o`); an admission has a witness that serves, reaches the
  level and carries only allowed names (`EvidenceContract.witness_of_admitsW2o`); a
  requirement over an ill-formed range, or a record read under the requirement's id over an
  ill-formed range, refuses (`EvidenceContract.not_admitsW2o_of_illFormed`,
  `EvidenceContract.not_admitsW2o_of_illFormed_record`); and a control shows that both rules
  refuse each misuse: a weaker accuracy, another error definition, a wider range, another
  implementation under another or the same subject, another reading of the inputs under either
  label, an environment that is not allowed, a supporting claim about another function, and the
  same through the fast path.
* **Changing the list.** Both rules read the list only through membership, so order and copies of
  a record already present change no answer (`EvidenceContract.admits_congr`,
  `EvidenceContract.admitsW2o_congr`). Removing records keeps an admission of the alternative
  rule exactly when a witness remains (`EvidenceContract.admitsW2o_sub_iff`); for the current
  rule, at every required status but `refuted`, a remaining witness must also pass the
  weakest-record test (`EvidenceContract.admits_sub_iff`), and a remaining witness alone is not enough
  (`EvidenceContract.not_witness_keeps_admits`). A refusal turns into an admission by removal only
  when a removed record is an implied refutation or a read record over an ill-formed range
  (alternative rule, `EvidenceContract.admitsW2o_remove_cause`), or an applied refutation, a read
  record over an ill-formed range or a read record over the new witness's range below the
  condition (current rule at every required status but `refuted`,
  `EvidenceContract.admits_remove_cause`). Adding a record that meets
  the condition over a well-formed range never turns an admission of the current rule into a
  refusal at every required status but `refuted`, so removing one never turns a refusal into an
  admission there (`EvidenceContract.admits_of_add_good`). An added refutation
  never turns a refusal into an admission, at every required status but `refuted`
  (`EvidenceContract.not_admitsW2o_add_refuted`, `EvidenceContract.not_admits_add_refuted`); at
  `refuted` it can, in both rules (`EvidenceContract.not_refuted_add_safe_admitsW2o`,
  `EvidenceContract.not_refuted_add_safe_admits`).
* **Records under the ask's id with another contract.** Neither rule takes a witness by id. At
  every required status but `refuted`, the current rule refuses on a refuted record with the ask's
  id and subject over a range that is not provably disjoint, whatever its implementation, reading of the inputs and accuracy
  (`EvidenceContract.not_admits_of_collision_refuted`), and an estimate of another
  implementation under the same id can turn its admission into a refusal
  (`EvidenceContract.not_collision_inert_admits`). For the alternative rule a record of another
  implementation or reading, of any status, over a well-formed range, changes no admission
  (`EvidenceContract.admitsW2o_of_add_other_impl`).
* **Agreement on one record.** On a list of one record the two rules agree, at every required
  status but `refuted` (`EvidenceContract.admitsW2o_singleton_iff`).
* **What both keep.** Controls show that a refutation over a narrower range, a refutation of a
  weaker contract and a refutation over a range that only overlaps the ask's block both rules,
  and that a refutation over a disjoint range blocks neither.
* **Refutations the alternative rule does not count.** Its refutation clause fails open: a
  refutation whose implication by the ask it cannot establish is dropped. For some model and
  interface it admits a false ask beside a genuine refutation filed under the ask's id (same
  subject, error definition and parameter names) with an input in the asked range, where the
  current rule refuses, in three cases: under another reading of the inputs, with the same
  implementation and accuracy
  (`EvidenceContract.admitsW2o_misses_refutation_reading`), of another implementation whose
  results equal the ask's on the asked range (`EvidenceContract.admitsW2o_misses_refutation_build`),
  and of a stronger accuracy at an input where the ask fails too
  (`EvidenceContract.admitsW2o_misses_refutation_accuracy`). The current rule misses one too: it
  compares the coordinates of two readings as if they were one
  (`EvidenceContract.admits_misses_refutation_reading`), and, like the alternative rule, it does
  not read a refutation filed under another id.

## What is proved about the fail-closed rule

* **Fail-closed.** What it sets aside has no input in the asked range
  (`EvidenceContract.SetAside.no_common_input`), so an admission leaves no refuted record at hand
  with such an input (`EvidenceContract.refuted_disjoint_of_admitsW2oSafe`); every other refuted
  record blocks (`EvidenceContract.not_admitsW2oSafe_of_refuted`).
* **Relation to the other rules.** It is the alternative rule with the stronger refutation clause
  (`EvidenceContract.admitsW2oSafe_iff`), so each of its admissions is one of the alternative rule
  (`EvidenceContract.admitsW2o_of_admitsW2oSafe`). Whenever the current rule refuses because of a
  refutation, it refuses too, at every required status
  (`EvidenceContract.noRefutation_of_admitsW2oSafe`, `EvidenceContract.not_admitsW2oSafe_of_refutes`);
  what it lacks of the current rule is the weakest-record test
  (`EvidenceContract.admits_of_admitsW2oSafe`). Neither it nor the current rule contains the
  other: controls show each admitting where the other refuses.
* **What it keeps.** Soundness at `proven` (`EvidenceContract.holds_of_admitsW2oSafe_proven`),
  order and copies (`EvidenceContract.admitsW2oSafe_congr`, `EvidenceContract.admitsW2oSafe_perm`,
  `EvidenceContract.admitsW2oSafe_dup`), adding a record that is not refuted over a well-formed
  range or none (`EvidenceContract.admitsW2oSafe_of_add`), and an added refutation never turning
  a refusal into an admission at every required status but `refuted`
  (`EvidenceContract.not_admitsW2oSafe_add_refuted`). Controls show that it keeps the admissions
  of the alternative rule that rest on dropping the weakest-record test.
* **What it costs.** It refuses true asks that the alternative rule admits beside a refutation it
  cannot set aside (`EvidenceContract.not_admitsW2oSafe_of_admitsW2o_true`): controls show a
  refutation of a stronger accuracy over an overlapping range, one under another reading and one
  of another implementation; the current rule refuses those three too. Relative to the current
  rule, the extra refusals are of two kinds, and controls show a true ask that the current rule
  admits in each: (a) a refutation under another id, which the current rule does not read; (b) a
  refutation under the ask's id but under another reading of the inputs or other parameter
  names, whose coordinates the current rule finds disjoint from the ask's, although they are
  coordinates of another reading. Kind (b) is the price of catching the miss of
  `EvidenceContract.admits_misses_refutation_reading`. Since a refutation is set aside only under
  the ask's reading and parameter names, one refutation of an unrelated family at hand (another
  subject, implementation and parameter name) refuses every ask, true or not, whose reading or
  parameter names differ from the refutation's; an ask with the same reading and parameter names
  over a provably disjoint range sets it aside. Unless the caller narrows the records at hand to
  the ask's family, such a refutation blocks every ask written differently. The fast path is not
  exact for it (`EvidenceContract.not_admitsW2oSafe_hit_iff`).
  `SetAside` requires exactly four things of a refuted record: the ask's reading of the inputs,
  the ask's parameter names, a well-formed range, and a range provably disjoint from the ask's.
  A refutation whose range is not well-formed (a reversed interval) is never set aside, under any
  id, as it already blocks under the ask's id (`RangesWellFormed`; `kSafeReversed`). Its implementation,
  accuracy, subject, error definition and id are not read, so they neither set it aside nor stop
  it from being set aside.

The controls are private theorems over finite fixtures: they show that each case occurs, not
how often it does. They use a toy model (`n / 2` on natural numbers) and toy implementations,
chosen so that the truth of every ask is proved (`EvidenceContract.Holds`), never inferred
from a rule.

## Limits

* The required status is an `Assurance.Status`. At `refuted`, which every status reaches, the
  assurance model lets refutations pass and the alternative rule does not; the theorems that
  compare the rules exclude it.
* The error definition is a label. Only `EvidenceContract.modelError` has a meaning in
  `EvidenceContract.Holds`: the model's value, compared by the accuracy on the numbers that the
  interface reads. Contracts with another label are compared by equality of labels only.
* The reading of the inputs (`coords`) maps a representation to integer coordinates, one for
  each parameter name, which the range bounds. A consumer whose calling convention passes other
  data states the coordinates it bounds.
* The id is the length-prefixed serialisation of three fields. That it is injective is not
  proved; the rules do not need it for their safety, since `Serves` and `ImpliedOverlap`
  compare the fields themselves.
* A record may be false: the invariants tie a claim to its contract, and a `proven` claim to a
  proof of the contract (`Evidence.sound`), but a `tested` or `refuted` claim is the issuer's
  word.
* The rules ask for proofs that functions are equal, so none is decided by evaluation alone;
  the controls decide the remaining, decidable parts (`EvidenceContract.admitsB`,
  `EvidenceContract.witB`).
* Well-formedness asks for one coordinate for each interval on every input. A reading whose
  number of coordinates depends on the input has no well-formed contract.

This module does not change `Requirement.Serves`, `Requirement.SatisfiedWith` or
`Requirement.Refutes`.
-/

namespace Evident.Verification

open Evident.Computation
open Evident.Verification.Assurance

variable {α : Type}

/-- A contract about one implementation under one reading of its inputs: the subject and the
implementation, the reading of an input as integer coordinates (with a label used in records
only), the error definition, the accuracy, the parameter names with one interval for each, and
the environment names it needs. The model `m` and the interface `I` are indices of the type. -/
structure EvidenceContract (m : α → Nat) (I : Interface α) where
  /-- What the claims about this contract name as their subject. -/
  subject : String
  /-- The implementation the contract is about. -/
  impl : I.ρ → I.σ
  /-- The coordinates of an input that the range bounds, one for each parameter name. -/
  coords : I.ρ → List Int
  /-- A label of `coords`, for records only. It is never compared. -/
  convName : String
  /-- What "error" means; only `EvidenceContract.modelError` has a meaning in `Holds`. -/
  errorDef : String
  /-- How the results relate to the model's value. -/
  accuracy : Accuracy
  /-- The parameter names of the range. -/
  params : List String
  /-- One interval for each parameter name. -/
  range : List Interval
  /-- The environment names the contract needs. -/
  env : List String

namespace EvidenceContract

variable {m : α → Nat} {I : Interface α}

/-- The error definition of the model's value, read by the interface, compared by the accuracy. -/
def modelError : String := "model"

/-- The coordinates are inside the intervals: one interval for each coordinate. -/
def Within : List Interval → List Int → Prop
  | [], [] => True
  | i :: is, v :: vs => i.Mem v ∧ Within is vs
  | _, _ => False

/-- What a contract states: the model's error definition, and the accuracy on every
representation whose coordinates lie in the range. -/
def Holds (c : EvidenceContract m I) : Prop :=
  c.errorDef = modelError ∧
    ∀ x, Within c.range (c.coords x) → c.accuracy.Holds (m (I.readIn x)) (I.readOut (c.impl x))

/-- The decidable part of a contract: everything except the two function-valued fields. -/
structure Key where
  subject : String
  convName : String
  errorDef : String
  accuracy : Accuracy
  params : List String
  range : List Interval
  env : List String
  deriving DecidableEq, Repr

/-- The decidable part of `c`. -/
def key (c : EvidenceContract m I) : Key :=
  ⟨c.subject, c.convName, c.errorDef, c.accuracy, c.params, c.range, c.env⟩

/-! ## Ranges -/

/-- Pointwise inclusion of equally long interval lists. -/
def intervalsSub : List Interval → List Interval → Bool
  | [], [] => true
  | i :: is, j :: js => i.sub j && intervalsSub is js
  | _, _ => false

theorem intervalsSub_sound : ∀ {rs es : List Interval} {vs : List Int},
    intervalsSub rs es = true → Within rs vs → Within es vs
  | [], [], _, _, hw => hw
  | _ :: _, _ :: _, _ :: _, h, hw => by
    simp only [intervalsSub, Bool.and_eq_true] at h
    exact ⟨Interval.sub_sound h.1 hw.1, intervalsSub_sound h.2 hw.2⟩
  | _ :: _, _ :: _, [], _, hw => by simp [Within] at hw
  | [], _ :: _, _, h, _ => by simp [intervalsSub] at h
  | _ :: _, [], _, h, _ => by simp [intervalsSub] at h

/-- The range of the parameter names `ps` with the intervals `is`, as an assurance domain. -/
def zipDomain (ps : List String) (is : List Interval) : Domain := ⟨ps.zip is⟩

/-- The range of a contract, as the domain its claims state and its requirement asks for. -/
def domain (c : EvidenceContract m I) : Domain := zipDomain c.params c.range

theorem zipDomain_sub : ∀ (ps : List String) {a b : List Interval},
    intervalsSub a b = true → (zipDomain ps a).sub (zipDomain ps b) = true
  | [], _, _, _ => by simp [zipDomain, Domain.sub]
  | _ :: _, [], [], _ => by simp [zipDomain, Domain.sub]
  | _ :: _, [], _ :: _, h => by simp [intervalsSub] at h
  | _ :: _, _ :: _, [], h => by simp [intervalsSub] at h
  | p :: ps, i :: a, j :: b, h => by
    simp only [intervalsSub, Bool.and_eq_true] at h
    have ih := zipDomain_sub ps h.2
    simp only [zipDomain, Domain.sub, List.all_eq_true, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
    intro q hq
    rw [List.zip_cons_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨(p, i), by simp, rfl, h.1⟩
    · obtain ⟨x, hx, hx1, hx2⟩ := ih q hq
      exact ⟨x, by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hx, hx1, hx2⟩

theorem intervalsSub_length : ∀ {a b : List Interval}, intervalsSub a b = true →
    a.length = b.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [intervalsSub, Bool.and_eq_true] at h
    simp [intervalsSub_length h.2]
  | [], _ :: _, h => by simp [intervalsSub] at h
  | _ :: _, [], h => by simp [intervalsSub] at h

/-! ## Well-formed contracts -/

/-- **A well-formed contract**: one interval for each parameter name, distinct names, and one
coordinate for each interval on every input. Without it, `Within` is false on an input with too
few or too many coordinates, so `Holds` would say nothing there, and `domain` would drop the
intervals or names left over. -/
structure WF (c : EvidenceContract m I) : Prop where
  len : c.params.length = c.range.length
  nodup : c.params.Nodup
  arity : ∀ x, (c.coords x).length = c.range.length

/-- The coordinates `vs` assigned to the parameter names `ps`, and `0` to any other name. -/
def assignment (ps : List String) (vs : List Int) : String → Int :=
  fun a => ((ps.zip vs).lookup a).getD 0

theorem assignment_cons_self (p : String) (ps : List String) (v : Int) (vs : List Int) :
    assignment (p :: ps) (v :: vs) p = v := by
  simp [assignment]

theorem assignment_cons_ne {p a : String} (h : a ≠ p) (ps : List String) (v : Int)
    (vs : List Int) : assignment (p :: ps) (v :: vs) a = assignment ps vs a := by
  have hb : (a == p) = false := by simp [h]
  simp [assignment, List.lookup, hb]

/-- On distinct names with one interval and one coordinate each, a point of the domain is a
point of the intervals. -/
theorem within_of_holds : ∀ {ps : List String} {is : List Interval} {vs : List Int},
    ps.Nodup → ps.length = is.length → is.length = vs.length →
    (zipDomain ps is).Holds (assignment ps vs) → Within is vs
  | [], [], [], _, _, _, _ => trivial
  | p :: ps, i :: is, v :: vs, hnd, hl, hv, h => by
    have hnd' := List.nodup_cons.1 hnd
    refine ⟨?_, within_of_holds hnd'.2 (by simpa using hl) (by simpa using hv) ?_⟩
    · have := h (p, i) (by simp [zipDomain])
      rw [assignment_cons_self] at this
      exact this
    · intro q hq
      obtain ⟨a, b⟩ := q
      have ha : a ∈ ps := (List.of_mem_zip hq).1
      have hne : a ≠ p := fun e => hnd'.1 (e ▸ ha)
      have := h (a, b) (by simp only [zipDomain, List.zip_cons_cons, List.mem_cons]; exact .inr hq)
      rw [assignment_cons_ne hne] at this
      exact this
  | [], [], _ :: _, _, _, hv, _ => by simp at hv
  | [], _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, hv, _ => by simp at hv

/-! ## The structural contract check -/

/-- Every name of `e` is in `r`. -/
def envSub (e r : List String) : Bool := e.all fun n => r.contains n

theorem envSub_iff {e r : List String} : envSub e r = true ↔ ∀ n ∈ e, n ∈ r := by
  simp [envSub]

/-- The decidable rows of the check: subject, error definition, accuracy, parameter names,
range, environment. -/
def servesKey (e r : Key) : Bool :=
  decide (e.subject = r.subject) && decide (e.errorDef = r.errorDef) &&
    e.accuracy.implies r.accuracy && decide (e.params = r.params) &&
    intervalsSub r.range e.range && envSub e.env r.env

theorem servesKey_iff {e r : Key} : servesKey e r = true ↔
    e.subject = r.subject ∧ e.errorDef = r.errorDef ∧ e.accuracy.implies r.accuracy = true ∧
      e.params = r.params ∧ intervalsSub r.range e.range = true ∧ envSub e.env r.env = true := by
  simp only [servesKey, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- **The structural contract check.** The provided contract `e` gives the required contract
`r`: equal implementation and reading of the inputs (proofs: functions are not decided), and
the decidable rows of `servesKey`. -/
structure Serves (e r : EvidenceContract m I) : Prop where
  impl : e.impl = r.impl
  coords : e.coords = r.coords
  key : servesKey e.key r.key = true

/-- The rows of `Serves`, on the contracts' fields. -/
theorem Serves.rows {e r : EvidenceContract m I} (h : Serves e r) :
    e.subject = r.subject ∧ e.errorDef = r.errorDef ∧ e.accuracy.implies r.accuracy = true ∧
      e.params = r.params ∧ intervalsSub r.range e.range = true ∧ ∀ n ∈ e.env, n ∈ r.env := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := servesKey_iff.1 h.key
  exact ⟨h1, h2, h3, h4, h5, envSub_iff.1 h6⟩

/-- **The check is sound.** What the provided contract states gives what the required one
states. -/
theorem serves_sound {e r : EvidenceContract m I} (h : Serves e r) (he : e.Holds) : r.Holds := by
  obtain ⟨-, hd, ha, -, hr, -⟩ := h.rows
  refine ⟨hd.symm.trans he.1, fun x hx => ?_⟩
  have hx' : Within e.range (e.coords x) := by
    rw [h.coords]; exact intervalsSub_sound hr hx
  have := he.2 x hx'
  rw [h.impl] at this
  exact Accuracy.implies_sound ha this

/-- A contract that a well-formed contract serves is well-formed. -/
theorem Serves.wf {e r : EvidenceContract m I} (h : Serves e r) (he : e.WF) : r.WF := by
  obtain ⟨-, -, -, hp, hr, -⟩ := h.rows
  have hlen : r.range.length = e.range.length := intervalsSub_length hr
  refine ⟨?_, hp ▸ he.nodup, fun x => ?_⟩
  · rw [← hp, hlen]; exact he.len
  · rw [← h.coords, hlen]; exact he.arity x

/-! ## The identity of a claim -/

/-- A length-prefixed field. -/
def enc (s : String) : String := toString s.length ++ ":" ++ s

/-- A length-prefixed list of length-prefixed fields. -/
def encList (l : List String) : String := enc (String.join (l.map enc))

/-- **The id of every claim about `c`**: its subject, error definition and parameter names,
and nothing else. The accuracy, the range, the implementation, the reading of the inputs and
the environment are left out, so that the records of one family share the id and a requirement
reads all of them, refutations included. -/
def claimId (c : EvidenceContract m I) : String :=
  enc c.subject ++ enc c.errorDef ++ encList c.params

/-- Contracts that serve one another share the id. -/
theorem claimId_of_serves {e r : EvidenceContract m I} (h : Serves e r) :
    e.claimId = r.claimId := by
  obtain ⟨hs, hd, -, hp, -, -⟩ := h.rows
  unfold claimId
  rw [hs, hd, hp]

/-- The requirement of the assurance model for the contract `r` at the status `s`: the id, the
subject and the range of `r`. -/
def requirement (r : EvidenceContract m I) (s : Status) : Requirement :=
  { claim := r.claimId, required := s, subject := some r.subject, domain := some r.domain }

/-- A piece of evidence: a well-formed contract and the claim that records it. The claim's id is
the contract's, its subject, range and assumptions are the contract's, and a `proven` claim
comes with a proof of the contract. -/
structure Evidence (m : α → Nat) (I : Interface α) where
  contract : EvidenceContract m I
  claim : Claim
  wf : contract.WF
  id_eq : claim.id = contract.claimId
  subject_eq : claim.subject = some contract.subject
  domain_eq : claim.domain = some contract.domain
  env_eq : claim.assumptions = contract.env
  sound : claim.status = .proven → contract.Holds

/-- **The range a `proven` claim states is the range proved.** On every representation whose
coordinates, assigned to the contract's parameter names, lie in the domain the claim states,
the result relates to the model's value as the contract's accuracy says. -/
theorem Evidence.holds_on_claim_domain (e : Evidence m I) (hp : e.claim.status = .proven)
    {D : Domain} (hD : e.claim.domain = some D) (x : I.ρ)
    (hx : D.Holds (assignment e.contract.params (e.contract.coords x))) :
    e.contract.accuracy.Holds (m (I.readIn x)) (I.readOut (e.contract.impl x)) := by
  have hDe : D = e.contract.domain := Option.some.inj (hD.symm.trans e.domain_eq)
  subst hDe
  exact (e.sound hp).2 x
    (within_of_holds e.wf.nodup e.wf.len (e.wf.arity x).symm hx)

/-- The claims of a list of evidence. -/
def claims (evs : List (Evidence m I)) : List Claim := evs.map (·.claim)

theorem mem_claims {evs : List (Evidence m I)} {c : Claim} :
    c ∈ claims evs ↔ ∃ d ∈ evs, d.claim = c := by
  simp [claims]

theorem claim_mem_claims {evs : List (Evidence m I)} {d : Evidence m I} (h : d ∈ evs) :
    d.claim ∈ claims evs :=
  mem_claims.2 ⟨d, h, rfl⟩

/-- The condition of `Requirement.SatisfiedAllowing` on a claim: it reaches `s` and carries no
assumption outside `allowed`. -/
def Good (allowed : List String) (s : Status) (c : Claim) : Prop :=
  s ≤ c.status ∧ ∀ a ∈ c.carried, a ∈ allowed

/-! ## The current rule -/

/-- **The current rule.** Some record serves `r` structurally, its own claim serves the
requirement of `r` by `Requirement.Serves`, and the requirement is satisfied over every claim at
hand by `Requirement.SatisfiedAllowing`, with the names that `r` allows. -/
def Admits (evs : List (Evidence m I)) (r : EvidenceContract m I) (s : Status) : Prop :=
  ∃ e ∈ evs, Serves e.contract r ∧
    (r.requirement s).Serves (Good r.env s) (claims evs) e.claim ∧
    (r.requirement s).SatisfiedAllowing r.env (claims evs)

/-! ## The pieces both rules are made of -/

/-- `e` is a witness: a record at hand that serves `r`, whose claim supports the requirement and
meets its condition. -/
def Witness (evs : List (Evidence m I)) (r : EvidenceContract m I) (s : Status)
    (e : Evidence m I) : Prop :=
  e ∈ evs ∧ Serves e.contract r ∧ (r.requirement s).Supports e.claim ∧ Good r.env s e.claim

/-- The weakest-record test of the current rule: every claim read over the witness's range
meets the condition. -/
def SameRangeGood (evs : List (Evidence m I)) (r : EvidenceContract m I) (s : Status)
    (e : Evidence m I) : Prop :=
  ∀ d ∈ claims evs, (r.requirement s).Reads d → d.sameRange e.claim = true → Good r.env s d

/-- No refutation that the assurance model applies to the requirement is at hand. -/
def NoRefutation (evs : List (Evidence m I)) (r : EvidenceContract m I) (s : Status) : Prop :=
  ∀ c ∈ claims evs, ¬ (r.requirement s).Refutes c

/-- The ranges that the requirement compares are well-formed. -/
def RangesWellFormed (evs : List (Evidence m I)) (r : EvidenceContract m I) (s : Status) :
    Prop :=
  (r.requirement s).WellRanged (claims evs)

/-- The range of `r` is provably elsewhere than the claim's (`Requirement.elsewhere`). -/
def farFrom (r : EvidenceContract m I) (c : Claim) : Bool :=
  match c.domain with
  | some E => r.domain.disjoint E
  | none => false

/-- `r` implies the contract of `d` on every row but range and environment, and their ranges
are not provably disjoint. -/
structure ImpliedOverlap (r : EvidenceContract m I) (d : Evidence m I) : Prop where
  subject : d.contract.subject = r.subject
  impl : d.contract.impl = r.impl
  coords : d.contract.coords = r.coords
  errorDef : d.contract.errorDef = r.errorDef
  params : d.contract.params = r.params
  accuracy : r.accuracy.implies d.contract.accuracy = true
  overlap : farFrom r d.claim = false

/-- No refuted record at hand is about a contract that `r` implies over an overlapping range. -/
def NoImpliedRefutation (evs : List (Evidence m I)) (r : EvidenceContract m I) : Prop :=
  ∀ d ∈ evs, d.claim.status = .refuted → ¬ ImpliedOverlap r d

/-! ## The alternative rule -/

/-- **The opt-in alternative rule.** A witness, no refuted record about a contract that `r`
implies over an overlapping range, and well-formed ranges. A weaker record over the witness's
range does not defeat it, and a refutation of a contract that `r` does not imply does not
block. -/
def AdmitsW2o (evs : List (Evidence m I)) (r : EvidenceContract m I) (s : Status) : Prop :=
  ∃ e, Witness evs r s e ∧ NoImpliedRefutation evs r ∧ RangesWellFormed evs r s

/-- `r` implies the contract `e` on every row but the environment: `Serves r e` without its
environment row. -/
structure ImpliesExceptEnv (r e : EvidenceContract m I) : Prop where
  subject : r.subject = e.subject
  impl : r.impl = e.impl
  coords : r.coords = e.coords
  errorDef : r.errorDef = e.errorDef
  accuracy : r.accuracy.implies e.accuracy = true
  params : r.params = e.params
  range : intervalsSub e.range r.range = true

/-! ## Lemmas on the requirement -/

theorem requirement_elsewhere (r : EvidenceContract m I) (s : Status) (c : Claim) :
    (r.requirement s).elsewhere c = farFrom r c := by
  unfold Requirement.elsewhere farFrom requirement
  cases c.domain <;> rfl

/-- The requirement of `r` reads the claim of a record with `r`'s subject, error definition and
parameter names. -/
theorem reads_of_rows {d : Evidence m I} {r : EvidenceContract m I} {s : Status}
    (hs : d.contract.subject = r.subject) (he : d.contract.errorDef = r.errorDef)
    (hp : d.contract.params = r.params) : (r.requirement s).Reads d.claim := by
  refine ⟨d.id_eq.trans ?_, by rw [d.subject_eq, hs]; rfl⟩
  show d.contract.claimId = r.claimId
  unfold claimId
  rw [hs, he, hp]

/-- A refuted record about a contract that `r` implies over an overlapping range is a refutation
that the assurance model applies to the requirement of `r`. -/
theorem refutes_of_implied {d : Evidence m I} {r : EvidenceContract m I} {s : Status}
    (hst : d.claim.status = .refuted) (h : ImpliedOverlap r d) :
    (r.requirement s).Refutes d.claim :=
  ⟨reads_of_rows h.subject h.errorDef h.params, hst,
    (requirement_elsewhere r s _).trans h.overlap⟩

/-- A claim over a well-formed range inside `r`'s, written on `r`'s parameter names, is not
provably elsewhere. -/
theorem not_farFrom_of_sub {r : EvidenceContract m I} {c : Claim} {a : List Interval}
    (hd : c.domain = some (zipDomain r.params a)) (hsub : intervalsSub a r.range = true)
    (hwf : Domain.wellFormedOpt c.domain = true) : farFrom r c = false := by
  have hwf' : (zipDomain r.params a).wellFormed = true := by rw [hd] at hwf; exact hwf
  obtain ⟨x, hx⟩ := Domain.exists_holds_of_wellFormed hwf'
  simp only [farFrom, hd]
  cases hdis : r.domain.disjoint (zipDomain r.params a)
  · rfl
  · exact (Domain.disjoint_sound hdis
      ⟨x, Domain.sub_sound (zipDomain_sub r.params hsub) x hx, hx⟩).elim

/-- A record about a contract that `r` implies, the environment apart, over a well-formed range,
is about a contract that `r` implies over an overlapping range. -/
theorem impliedOverlap_of_implies {r : EvidenceContract m I} {d : Evidence m I}
    (hs : ImpliesExceptEnv r d.contract)
    (hwf : Domain.wellFormedOpt d.claim.domain = true) : ImpliedOverlap r d := by
  have hd : d.claim.domain = some (zipDomain r.params d.contract.range) := by
    rw [d.domain_eq, hs.params]; rfl
  exact ⟨hs.subject.symm, hs.impl.symm, hs.coords.symm, hs.errorDef.symm, hs.params.symm,
    hs.accuracy, not_farFrom_of_sub hd hs.range hwf⟩

/-- A claim that meets the condition at a status other than `refuted` is not refuted. -/
theorem not_refuted_of_good {allowed : List String} {s : Status} {c : Claim}
    (hs : s ≠ .refuted) (h : Good allowed s c) : c.status ≠ .refuted := by
  intro hst
  have h1 := h.1
  rw [hst] at h1
  exact hs (Status.le_antisymm h1 (Status.refuted_le _))

/-! ## The current rule in normal form -/

/-- The current rule is a witness, the weakest-record test, no applied refutation and
well-formed ranges. The direction from the right needs no hypothesis. -/
theorem admits_of_normal {evs : List (Evidence m I)} {r : EvidenceContract m I} {s : Status}
    (h : ∃ e, Witness evs r s e ∧ SameRangeGood evs r s e ∧ NoRefutation evs r s ∧
      RangesWellFormed evs r s) : Admits evs r s := by
  obtain ⟨e, ⟨he, hs, hsup, hg⟩, hdef, href, hwr⟩ := h
  exact ⟨e, he, hs, ⟨hsup, hg, hdef⟩,
    ⟨⟨e.claim, claim_mem_claims he, hsup, hg, hdef⟩, fun c hc hrf => absurd hrf (href c hc),
      hwr⟩⟩

/-- **The current rule in normal form**, at every required status but `refuted`. -/
theorem admits_iff {evs : List (Evidence m I)} {r : EvidenceContract m I} {s : Status}
    (hs : s ≠ .refuted) :
    Admits evs r s ↔ ∃ e, Witness evs r s e ∧ SameRangeGood evs r s e ∧ NoRefutation evs r s ∧
      RangesWellFormed evs r s := by
  refine ⟨fun h => ?_, admits_of_normal⟩
  obtain ⟨e, he, hsv, hser, hsat⟩ := h
  exact ⟨e, ⟨he, hsv, hser.1, hser.2.1⟩, hser.2.2, fun c hc hrf => hs (hsat.2.1 c hc hrf),
    hsat.2.2⟩

/-! ## Conservativity and the difference -/

/-- **Conservativity.** Every admission of the current rule is an admission of the alternative
rule, at every required status but `refuted`. -/
theorem admitsW2o_of_admits {evs : List (Evidence m I)} {r : EvidenceContract m I} {s : Status}
    (hs : s ≠ .refuted) (h : Admits evs r s) : AdmitsW2o evs r s := by
  obtain ⟨e, hw, -, href, hwr⟩ := (admits_iff hs).1 h
  exact ⟨e, hw, fun d hd hst hi => href d.claim (claim_mem_claims hd) (refutes_of_implied hst hi),
    hwr⟩

/-- **Where the rules differ, and why.** When the alternative rule admits and the current rule
refuses, the witness is defeated in the current rule by a record over its range that does not
meet the condition, or by a refutation that the assurance model applies and whose contract `r`
does not imply over an overlapping range. -/
theorem admitsW2o_not_admits {evs : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} (hW : AdmitsW2o evs r s) (hn : ¬ Admits evs r s) :
    ∃ e, Witness evs r s e ∧
      ((∃ d ∈ evs, (r.requirement s).Reads d.claim ∧ d.claim.sameRange e.claim = true ∧
          ¬ Good r.env s d.claim) ∨
        (∃ d ∈ evs, (r.requirement s).Refutes d.claim ∧ ¬ ImpliedOverlap r d)) := by
  obtain ⟨e, hw, hR, hwr⟩ := hW
  refine ⟨e, hw, ?_⟩
  by_cases hdef : SameRangeGood evs r s e
  · by_cases href : NoRefutation evs r s
    · exact absurd (admits_of_normal ⟨e, hw, hdef, href, hwr⟩) hn
    · right
      have : ∃ c ∈ claims evs, (r.requirement s).Refutes c :=
        Classical.byContradiction fun h => href fun c hc hrc => h ⟨c, hc, hrc⟩
      obtain ⟨c, hc, hrc⟩ := this
      obtain ⟨d, hd, rfl⟩ := mem_claims.1 hc
      exact ⟨d, hd, hrc, fun hi => hR d hd hrc.2.1 hi⟩
  · left
    have : ∃ c ∈ claims evs, (r.requirement s).Reads c ∧ c.sameRange e.claim = true ∧
        ¬ Good r.env s c :=
      Classical.byContradiction fun h => hdef fun c hc hrd hsr =>
        Classical.byContradiction fun hg => h ⟨c, hc, hrd, hsr, hg⟩
    obtain ⟨c, hc, hrd, hsr, hng⟩ := this
    obtain ⟨d, hd, rfl⟩ := mem_claims.1 hc
    exact ⟨d, hd, hrd, hsr, hng⟩

/-! ## Adding valid evidence -/

theorem mem_perm_cons {evs evs' : List (Evidence m I)} {d x : Evidence m I}
    (hp : evs'.Perm (d :: evs)) (hx : x ∈ evs') : x = d ∨ x ∈ evs :=
  List.mem_cons.1 (hp.mem_iff.1 hx)

theorem claims_perm_cons {evs evs' : List (Evidence m I)} {d : Evidence m I} {c : Claim}
    (hp : evs'.Perm (d :: evs)) (hc : c ∈ claims evs') : c = d.claim ∨ c ∈ claims evs := by
  obtain ⟨x, hx, rfl⟩ := mem_claims.1 hc
  rcases mem_perm_cons hp hx with rfl | hx
  · exact .inl rfl
  · exact .inr (claim_mem_claims hx)

/-- **Adding valid evidence.** Adding a record that is not refuted, over a well-formed range or
none, anywhere in the list, never turns an admission of the alternative rule into a refusal.
The added record's truth is not assumed: it may be a false `tested` record or an estimate. -/
theorem admitsW2o_of_add {evs evs' : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} {d : Evidence m I} (hp : evs'.Perm (d :: evs)) (hst : d.claim.status ≠ .refuted)
    (hwf : Domain.wellFormedOpt d.claim.domain = true) (h : AdmitsW2o evs r s) :
    AdmitsW2o evs' r s := by
  obtain ⟨e, hw, hR, hwr⟩ := h
  refine ⟨e, ⟨hp.mem_iff.2 (List.mem_cons_of_mem _ hw.1), hw.2⟩, fun x hx hx' hi => ?_,
    ⟨hwr.1, fun c hc hrc => ?_⟩⟩
  · rcases mem_perm_cons hp hx with rfl | hx
    · exact hst hx'
    · exact hR x hx hx' hi
  · rcases claims_perm_cons hp hc with rfl | hc
    · exact hwf
    · exact hwr.2 c hc hrc

/-! ## Refutations -/

/-- **A refutation of an implied contract blocks.** A refuted record whose contract `r`
implies, the environment apart, blocks the alternative rule, wherever its range lies inside
`r`'s. -/
theorem not_admitsW2o_of_refuted_implied {evs : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} {d : Evidence m I} (hd : d ∈ evs) (hst : d.claim.status = .refuted)
    (hi : ImpliesExceptEnv r d.contract) : ¬ AdmitsW2o evs r s := by
  rintro ⟨e, -, hR, hwr⟩
  have hrd : (r.requirement s).Reads d.claim :=
    reads_of_rows hi.subject.symm hi.errorDef.symm hi.params.symm
  exact hR d hd hst (impliedOverlap_of_implies hi (hwr.2 d.claim (claim_mem_claims hd) hrd))

/-- **A refutation over an overlapping range blocks.** A refuted record whose contract `r`
implies, over a range that only overlaps `r`'s, blocks the alternative rule. -/
theorem not_admitsW2o_of_implied_overlap {evs : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} {d : Evidence m I} (hd : d ∈ evs) (hst : d.claim.status = .refuted)
    (hi : ImpliedOverlap r d) : ¬ AdmitsW2o evs r s :=
  fun ⟨_, _, hR, _⟩ => hR d hd hst hi

/-- A refutation of an implied contract blocks the current rule too, at every required status
but `refuted`. -/
theorem not_admits_of_refuted_implied {evs : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} {d : Evidence m I} (hs : s ≠ .refuted) (hd : d ∈ evs)
    (hst : d.claim.status = .refuted) (hi : ImpliesExceptEnv r d.contract) :
    ¬ Admits evs r s :=
  fun h => not_admitsW2o_of_refuted_implied hd hst hi (admitsW2o_of_admits hs h)

/-- A refutation over an overlapping range blocks the current rule too, at every required
status but `refuted`. -/
theorem not_admits_of_implied_overlap {evs : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} {d : Evidence m I} (hs : s ≠ .refuted) (hd : d ∈ evs)
    (hst : d.claim.status = .refuted) (hi : ImpliedOverlap r d) : ¬ Admits evs r s :=
  fun h => not_admitsW2o_of_implied_overlap hd hst hi (admitsW2o_of_admits hs h)

/-! ## Safety -/

/-- **An admission at `proven` is sound**: it gives what the required contract states. -/
theorem holds_of_admitsW2o_proven {evs : List (Evidence m I)} {r : EvidenceContract m I}
    (h : AdmitsW2o evs r .proven) : r.Holds := by
  obtain ⟨e, ⟨-, hs, -, hg⟩, -⟩ := h
  have hst : e.claim.status = .proven := Status.le_antisymm (Status.le_proven _) hg.1
  exact serves_sound hs (e.sound hst)

/-- The same for the current rule. -/
theorem holds_of_admits_proven {evs : List (Evidence m I)} {r : EvidenceContract m I}
    (h : Admits evs r .proven) : r.Holds :=
  holds_of_admitsW2o_proven (admitsW2o_of_admits (by decide) h)

/-- **An admitted contract is well-formed**, so what it states is not vacuous on inputs whose
coordinates do not match its range. -/
theorem wf_of_admitsW2o {evs : List (Evidence m I)} {r : EvidenceContract m I} {s : Status}
    (h : AdmitsW2o evs r s) : r.WF := by
  obtain ⟨e, ⟨-, hs, -, -⟩, -⟩ := h
  exact hs.wf e.wf

/-- **A witness.** An admission has a witness at hand that serves `r`, reaches the status and
carries only names that `r` allows. -/
theorem witness_of_admitsW2o {evs : List (Evidence m I)} {r : EvidenceContract m I} {s : Status}
    (h : AdmitsW2o evs r s) : ∃ e ∈ evs, Serves e.contract r ∧ s ≤ e.claim.status ∧
      ∀ a ∈ e.claim.carried, a ∈ r.env := by
  obtain ⟨e, ⟨he, hs, -, hg⟩, -⟩ := h
  exact ⟨e, he, hs, hg.1, hg.2⟩

/-- **Ill-formed ranges refuse**, the asked range: a contract over an ill-formed range is not
admitted. -/
theorem not_admitsW2o_of_illFormed {evs : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} (h : Domain.wellFormedOpt (some r.domain) = false) : ¬ AdmitsW2o evs r s :=
  fun ⟨_, _, _, hwr⟩ => Bool.false_ne_true (h.symm.trans hwr.1)

/-- **Ill-formed ranges refuse**, a record: a record read under the requirement's id over an
ill-formed range refuses, whatever its status. -/
theorem not_admitsW2o_of_illFormed_record {evs : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} {d : Evidence m I} (hd : d ∈ evs) (hid : d.claim.id = r.claimId)
    (hsub : d.claim.subject = some r.subject)
    (h : Domain.wellFormedOpt d.claim.domain = false) : ¬ AdmitsW2o evs r s :=
  fun ⟨_, _, _, hwr⟩ =>
    Bool.false_ne_true (h.symm.trans (hwr.2 d.claim (claim_mem_claims hd) ⟨hid, hsub⟩))

/-! ## Agreement on one record -/

/-- **Agreement on one record.** On one record the two rules agree, at every required status
but `refuted`. -/
theorem admitsW2o_singleton_iff {d : Evidence m I} {r : EvidenceContract m I} {s : Status}
    (hs : s ≠ .refuted) : AdmitsW2o [d] r s ↔ Admits [d] r s := by
  refine ⟨fun ⟨e, hw, _, hwr⟩ => ?_, admitsW2o_of_admits hs⟩
  have he : e = d := List.mem_singleton.1 hw.1
  subst he
  refine admits_of_normal ⟨e, hw, fun c hc _ _ => ?_, fun c hc hrf => ?_, hwr⟩
  · rw [List.mem_singleton.1 hc]
    exact hw.2.2.2
  · rw [List.mem_singleton.1 hc] at hrf
    exact not_refuted_of_good hs hw.2.2.2 hrf.2.1

/-! ## The fast path: reading the records filed under the id -/

/-- The records filed under the id of `r`. -/
def hit (evs : List (Evidence m I)) (r : EvidenceContract m I) : List (Evidence m I) :=
  evs.filter fun d => d.claim.id == r.claimId

theorem mem_hit {evs : List (Evidence m I)} {r : EvidenceContract m I} {d : Evidence m I} :
    d ∈ hit evs r ↔ d ∈ evs ∧ d.claim.id = r.claimId := by
  simp [hit]

theorem mem_claims_hit {evs : List (Evidence m I)} {r : EvidenceContract m I} {c : Claim} :
    c ∈ claims (hit evs r) ↔ c ∈ claims evs ∧ c.id = r.claimId := by
  simp only [mem_claims, mem_hit]
  constructor
  · rintro ⟨d, ⟨hd, hid⟩, rfl⟩
    exact ⟨⟨d, hd, rfl⟩, hid⟩
  · rintro ⟨⟨d, hd, rfl⟩, hid⟩
    exact ⟨d, ⟨hd, hid⟩, rfl⟩

/-- The claims read by the requirement of `r` are the same in `hit evs r` and in `evs`. -/
theorem read_mem_hit_iff {evs : List (Evidence m I)} {r : EvidenceContract m I} {s : Status}
    {c : Claim} (hr : (r.requirement s).Reads c) : c ∈ claims (hit evs r) ↔ c ∈ claims evs :=
  ⟨fun h => (mem_claims_hit.1 h).1, fun h => mem_claims_hit.2 ⟨h, hr.1⟩⟩

theorem witness_hit_iff {evs : List (Evidence m I)} {r : EvidenceContract m I} {s : Status}
    {e : Evidence m I} : Witness (hit evs r) r s e ↔ Witness evs r s e := by
  constructor
  · rintro ⟨he, hw⟩
    exact ⟨(mem_hit.1 he).1, hw⟩
  · rintro ⟨he, hs, hsup, hg⟩
    exact ⟨mem_hit.2 ⟨he, e.id_eq.trans (claimId_of_serves hs)⟩, hs, hsup, hg⟩

theorem rangesWellFormed_hit_iff {evs : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} : RangesWellFormed (hit evs r) r s ↔ RangesWellFormed evs r s :=
  and_congr_right fun _ => forall_congr' fun _ =>
    ⟨fun h hc hr => h ((read_mem_hit_iff hr).2 hc) hr,
      fun h hc hr => h ((read_mem_hit_iff hr).1 hc) hr⟩

/-- **The fast path is exact for the alternative rule.** -/
theorem admitsW2o_hit_iff {evs : List (Evidence m I)} {r : EvidenceContract m I} {s : Status} :
    AdmitsW2o (hit evs r) r s ↔ AdmitsW2o evs r s := by
  constructor
  · rintro ⟨e, hw, hR, hwr⟩
    refine ⟨e, witness_hit_iff.1 hw, fun d hd hst hi => ?_, rangesWellFormed_hit_iff.1 hwr⟩
    have hrd := (refutes_of_implied (s := s) hst hi).1
    exact hR d (mem_hit.2 ⟨hd, hrd.1⟩) hst hi
  · rintro ⟨e, hw, hR, hwr⟩
    exact ⟨e, witness_hit_iff.2 hw, fun d hd => hR d (mem_hit.1 hd).1,
      rangesWellFormed_hit_iff.2 hwr⟩

/-- **The fast path is exact for the current rule**, at every required status but `refuted`. -/
theorem admits_hit_iff {evs : List (Evidence m I)} {r : EvidenceContract m I} {s : Status}
    (hs : s ≠ .refuted) : Admits (hit evs r) r s ↔ Admits evs r s := by
  rw [admits_iff hs, admits_iff hs]
  constructor
  · rintro ⟨e, hw, hdef, href, hwr⟩
    exact ⟨e, witness_hit_iff.1 hw, fun c hc hr => hdef c ((read_mem_hit_iff hr).2 hc) hr,
      fun c hc hrf => href c ((read_mem_hit_iff hrf.1).2 hc) hrf, rangesWellFormed_hit_iff.1 hwr⟩
  · rintro ⟨e, hw, hdef, href, hwr⟩
    exact ⟨e, witness_hit_iff.2 hw, fun c hc hr => hdef c ((read_mem_hit_iff hr).1 hc) hr,
      fun c hc hrf => href c ((read_mem_hit_iff hrf.1).1 hc) hrf, rangesWellFormed_hit_iff.2 hwr⟩

/-! ## Changing the list of records

Both rules read the list only through membership, so order and copies do not matter. Adding
records is `admitsW2o_of_add` and `not_mono_admits`; the theorems below cover removal, an added
refutation, an added record that meets the condition, and records whose id is the ask's while
their contract is not. -/

theorem mem_claims_of_sub {evs evs' : List (Evidence m I)} (hsub : ∀ x ∈ evs', x ∈ evs)
    {c : Claim} (hc : c ∈ claims evs') : c ∈ claims evs := by
  obtain ⟨d, hd, rfl⟩ := mem_claims.1 hc
  exact claim_mem_claims (hsub d hd)

/-- **Membership decides the current rule**: two lists with the same records, in any order and
with any number of copies, get the same answer, at every required status. -/
theorem admits_congr {evs evs' : List (Evidence m I)} {r : EvidenceContract m I} {s : Status}
    (h : ∀ x, x ∈ evs ↔ x ∈ evs') : Admits evs r s ↔ Admits evs' r s := by
  have hc : ∀ c, c ∈ claims evs ↔ c ∈ claims evs' := fun c => by simp only [mem_claims, h]
  simp only [Admits, Requirement.Serves, Requirement.SatisfiedAllowing, Requirement.SatisfiedWith,
    Requirement.WellRanged, h, hc]

/-- **Membership decides the alternative rule**, at every required status. -/
theorem admitsW2o_congr {evs evs' : List (Evidence m I)} {r : EvidenceContract m I} {s : Status}
    (h : ∀ x, x ∈ evs ↔ x ∈ evs') : AdmitsW2o evs r s ↔ AdmitsW2o evs' r s := by
  have hc : ∀ c, c ∈ claims evs ↔ c ∈ claims evs' := fun c => by simp only [mem_claims, h]
  simp only [AdmitsW2o, Witness, NoImpliedRefutation, RangesWellFormed, Requirement.WellRanged, h,
    hc]

/-- **Order.** The current rule is invariant under every permutation of the records. -/
theorem admits_perm {evs evs' : List (Evidence m I)} {r : EvidenceContract m I} {s : Status}
    (hp : evs.Perm evs') : Admits evs r s ↔ Admits evs' r s :=
  admits_congr fun _ => hp.mem_iff

/-- **Order.** The alternative rule is invariant under every permutation of the records. -/
theorem admitsW2o_perm {evs evs' : List (Evidence m I)} {r : EvidenceContract m I} {s : Status}
    (hp : evs.Perm evs') : AdmitsW2o evs r s ↔ AdmitsW2o evs' r s :=
  admitsW2o_congr fun _ => hp.mem_iff

theorem mem_perm_cons_iff_of_mem {evs evs' : List (Evidence m I)} {d : Evidence m I}
    (hp : evs'.Perm (d :: evs)) (hd : d ∈ evs) (x : Evidence m I) : x ∈ evs' ↔ x ∈ evs :=
  ⟨fun hx => (mem_perm_cons hp hx).elim (fun e => e ▸ hd) id,
    fun hx => hp.mem_iff.2 (List.mem_cons_of_mem _ hx)⟩

/-- **Duplication.** A copy of a record already present, put anywhere, changes no answer of the
current rule, at every required status. -/
theorem admits_dup {evs evs' : List (Evidence m I)} {r : EvidenceContract m I} {s : Status}
    {d : Evidence m I} (hp : evs'.Perm (d :: evs)) (hd : d ∈ evs) :
    Admits evs' r s ↔ Admits evs r s :=
  admits_congr (mem_perm_cons_iff_of_mem hp hd)

/-- **Duplication** for the alternative rule. -/
theorem admitsW2o_dup {evs evs' : List (Evidence m I)} {r : EvidenceContract m I} {s : Status}
    {d : Evidence m I} (hp : evs'.Perm (d :: evs)) (hd : d ∈ evs) :
    AdmitsW2o evs' r s ↔ AdmitsW2o evs r s :=
  admitsW2o_congr (mem_perm_cons_iff_of_mem hp hd)

/-- **Removal, the alternative rule.** Removing records from an admitted list keeps the admission
exactly when a witness remains. -/
theorem admitsW2o_sub_iff {evs evs' : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} (hsub : ∀ x ∈ evs', x ∈ evs) (h : AdmitsW2o evs r s) :
    AdmitsW2o evs' r s ↔ ∃ e, Witness evs' r s e := by
  refine ⟨fun ⟨e, hw, _⟩ => ⟨e, hw⟩, fun ⟨e, hw⟩ => ?_⟩
  obtain ⟨-, -, hR, hwr⟩ := h
  exact ⟨e, hw, fun d hd => hR d (hsub d hd),
    ⟨hwr.1, fun c hc hrc => hwr.2 c (mem_claims_of_sub hsub hc) hrc⟩⟩

/-- **Removal, the current rule**, at every required status but `refuted`. Removing records from
an admitted list keeps the admission exactly when some remaining witness passes the
weakest-record test among the remaining records; a remaining witness alone is not enough
(`not_witness_keeps_admits`). -/
theorem admits_sub_iff {evs evs' : List (Evidence m I)} {r : EvidenceContract m I} {s : Status}
    (hs : s ≠ .refuted) (hsub : ∀ x ∈ evs', x ∈ evs) (h : Admits evs r s) :
    Admits evs' r s ↔ ∃ e, Witness evs' r s e ∧ SameRangeGood evs' r s e := by
  rw [admits_iff hs]
  refine ⟨fun ⟨e, hw, hd, _⟩ => ⟨e, hw, hd⟩, fun ⟨e, hw, hd⟩ => ?_⟩
  obtain ⟨-, -, -, href, hwr⟩ := (admits_iff hs).1 h
  exact ⟨e, hw, hd, fun c hc => href c (mem_claims_of_sub hsub hc),
    ⟨hwr.1, fun c hc => hwr.2 c (mem_claims_of_sub hsub hc)⟩⟩

/-- **What removal must take for the alternative rule to turn a refusal into an admission**: a
removed record is a refuted one whose contract `r` implies over an overlapping range, or one
that the requirement reads over an ill-formed range. -/
theorem admitsW2o_remove_cause {evs evs' : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} (hsub : ∀ x ∈ evs', x ∈ evs) (hn : ¬ AdmitsW2o evs r s)
    (h : AdmitsW2o evs' r s) :
    ∃ d ∈ evs, d ∉ evs' ∧ ((d.claim.status = .refuted ∧ ImpliedOverlap r d) ∨
      ((r.requirement s).Reads d.claim ∧ Domain.wellFormedOpt d.claim.domain = false)) := by
  obtain ⟨e, hw, hR, hwr⟩ := h
  refine Classical.byContradiction fun hno => hn ⟨e, ⟨hsub e hw.1, hw.2⟩,
    fun d hd hst hi => ?_, ⟨hwr.1, fun c hc hrc => ?_⟩⟩
  · by_cases hd' : d ∈ evs'
    · exact hR d hd' hst hi
    · exact hno ⟨d, hd, hd', .inl ⟨hst, hi⟩⟩
  · obtain ⟨d, hd, rfl⟩ := mem_claims.1 hc
    by_cases hd' : d ∈ evs'
    · exact hwr.2 _ (claim_mem_claims hd') hrc
    · cases hwf : Domain.wellFormedOpt d.claim.domain
      · exact (hno ⟨d, hd, hd', .inr ⟨hrc, hwf⟩⟩).elim
      · rfl

/-- **What removal must take for the current rule to turn a refusal into an admission**, at every
required status but `refuted`: a removed record is a refutation that the assurance model applies,
one that the requirement reads over an ill-formed range, or one that it reads over the range of
the new witness and that does not meet the condition. A removed record that meets the condition
over a well-formed range is none of these (`admits_of_add_good`, read backwards). -/
theorem admits_remove_cause {evs evs' : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} (hs : s ≠ .refuted) (hsub : ∀ x ∈ evs', x ∈ evs) (hn : ¬ Admits evs r s)
    (h : Admits evs' r s) :
    ∃ e, Witness evs' r s e ∧ ∃ d ∈ evs, d ∉ evs' ∧
      ((r.requirement s).Refutes d.claim ∨
      ((r.requirement s).Reads d.claim ∧ Domain.wellFormedOpt d.claim.domain = false) ∨
      ((r.requirement s).Reads d.claim ∧ d.claim.sameRange e.claim = true ∧
        ¬ Good r.env s d.claim)) := by
  obtain ⟨e, hw, hd, href, hwr⟩ := (admits_iff hs).1 h
  refine ⟨e, hw, Classical.byContradiction fun hno => hn (admits_of_normal
    ⟨e, ⟨hsub e hw.1, hw.2⟩, fun c hc hrd hsr => ?_, fun c hc hrf => ?_,
      ⟨hwr.1, fun c hc hrc => ?_⟩⟩)⟩
  · obtain ⟨d, hdm, rfl⟩ := mem_claims.1 hc
    by_cases hd' : d ∈ evs'
    · exact hd _ (claim_mem_claims hd') hrd hsr
    · exact Classical.byContradiction fun hg =>
        hno ⟨d, hdm, hd', .inr (.inr ⟨hrd, hsr, hg⟩)⟩
  · obtain ⟨d, hdm, rfl⟩ := mem_claims.1 hc
    by_cases hd' : d ∈ evs'
    · exact href _ (claim_mem_claims hd') hrf
    · exact hno ⟨d, hdm, hd', .inl hrf⟩
  · obtain ⟨d, hdm, rfl⟩ := mem_claims.1 hc
    by_cases hd' : d ∈ evs'
    · exact hwr.2 _ (claim_mem_claims hd') hrc
    · cases hwf : Domain.wellFormedOpt d.claim.domain
      · exact (hno ⟨d, hdm, hd', .inr (.inl ⟨hrc, hwf⟩)⟩).elim
      · rfl

/-- **Adding a record that meets the condition keeps an admission of the current rule**, at every
required status but `refuted`, when its range is well-formed or absent. The record's truth is not
assumed. Read backwards: removing such a record never turns a refusal into an admission. -/
theorem admits_of_add_good {evs evs' : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} {d : Evidence m I} (hs : s ≠ .refuted) (hp : evs'.Perm (d :: evs))
    (hg : Good r.env s d.claim) (hwf : Domain.wellFormedOpt d.claim.domain = true)
    (h : Admits evs r s) : Admits evs' r s := by
  obtain ⟨e, hw, hd, href, hwr⟩ := (admits_iff hs).1 h
  refine admits_of_normal ⟨e, ⟨hp.mem_iff.2 (List.mem_cons_of_mem _ hw.1), hw.2⟩,
    fun c hc hrd hsr => ?_, fun c hc hrf => ?_, ⟨hwr.1, fun c hc hrc => ?_⟩⟩
  · rcases claims_perm_cons hp hc with rfl | hc
    · exact hg
    · exact hd c hc hrd hsr
  · rcases claims_perm_cons hp hc with rfl | hc
    · exact not_refuted_of_good hs hg hrf.2.1
    · exact href c hc hrf
  · rcases claims_perm_cons hp hc with rfl | hc
    · exact hwf
    · exact hwr.2 c hc hrc

/-- **An added refutation never turns a refusal of the alternative rule into an admission**, at
every required status but `refuted`. At `refuted` it can (`not_refuted_add_safe_admitsW2o`). -/
theorem not_admitsW2o_add_refuted {evs evs' : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} {d : Evidence m I} (hs : s ≠ .refuted) (hp : evs'.Perm (d :: evs))
    (hst : d.claim.status = .refuted) (hn : ¬ AdmitsW2o evs r s) : ¬ AdmitsW2o evs' r s := by
  intro h
  have hsub : ∀ x ∈ evs, x ∈ evs' := fun x hx => hp.mem_iff.2 (List.mem_cons_of_mem _ hx)
  obtain ⟨e, hw, -⟩ := id h
  have he : e ∈ evs := (mem_perm_cons hp hw.1).resolve_left fun hed =>
    not_refuted_of_good hs hw.2.2.2 (by rw [hed]; exact hst)
  exact hn ((admitsW2o_sub_iff hsub h).2 ⟨e, he, hw.2⟩)

/-- **An added refutation never turns a refusal of the current rule into an admission**, at every
required status but `refuted`. At `refuted` it can (`not_refuted_add_safe_admits`). -/
theorem not_admits_add_refuted {evs evs' : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} {d : Evidence m I} (hs : s ≠ .refuted) (hp : evs'.Perm (d :: evs))
    (hst : d.claim.status = .refuted) (hn : ¬ Admits evs r s) : ¬ Admits evs' r s := by
  intro h
  have hsub : ∀ x ∈ evs, x ∈ evs' := fun x hx => hp.mem_iff.2 (List.mem_cons_of_mem _ hx)
  obtain ⟨e, hw, hd, -, -⟩ := (admits_iff hs).1 h
  have he : e ∈ evs := (mem_perm_cons hp hw.1).resolve_left fun hed =>
    not_refuted_of_good hs hw.2.2.2 (by rw [hed]; exact hst)
  exact hn ((admits_sub_iff hs hsub h).2
    ⟨e, ⟨he, hw.2⟩, fun c hc => hd c (mem_claims_of_sub hsub hc)⟩)

/-- **A collision blocks the current rule.** A refuted record with the id and the subject of `r`,
over a range not provably disjoint from `r`'s, blocks the current rule at every required status
but `refuted`, whatever its implementation, reading of the inputs, accuracy and environment: for
refusal, the current rule identifies a record by id, subject and range. -/
theorem not_admits_of_collision_refuted {evs : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} {d : Evidence m I} (hs : s ≠ .refuted) (hd : d ∈ evs)
    (hid : d.contract.claimId = r.claimId) (hsub : d.contract.subject = r.subject)
    (hst : d.claim.status = .refuted) (hfar : farFrom r d.claim = false) : ¬ Admits evs r s :=
  fun h => by
    obtain ⟨-, -, -, href, -⟩ := (admits_iff hs).1 h
    exact href d.claim (claim_mem_claims hd)
      ⟨⟨d.id_eq.trans hid, by rw [d.subject_eq, hsub]; rfl⟩, hst,
        (requirement_elsewhere r s _).trans hfar⟩

/-- **A collision is inert for the alternative rule.** Adding a record of another implementation
or another reading of the inputs, of any status (refuted included), over a well-formed range or
none, never turns an admission of the alternative rule into a refusal: the alternative rule
decides a refutation by its contract, not its id. The id matters only to the range check, which is
why the added record's range must be well formed. -/
theorem admitsW2o_of_add_other_impl {evs evs' : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} {d : Evidence m I} (hp : evs'.Perm (d :: evs))
    (hdiff : d.contract.impl ≠ r.impl ∨ d.contract.coords ≠ r.coords)
    (hwf : Domain.wellFormedOpt d.claim.domain = true) (h : AdmitsW2o evs r s) :
    AdmitsW2o evs' r s := by
  obtain ⟨e, hw, hR, hwr⟩ := h
  refine ⟨e, ⟨hp.mem_iff.2 (List.mem_cons_of_mem _ hw.1), hw.2⟩, fun x hx hx' hi => ?_,
    ⟨hwr.1, fun c hc hrc => ?_⟩⟩
  · rcases mem_perm_cons hp hx with rfl | hx
    · exact hdiff.elim (fun h => h hi.impl) (fun h => h hi.coords)
    · exact hR x hx hx' hi
  · rcases claims_perm_cons hp hc with rfl | hc
    · exact hwf
    · exact hwr.2 c hc hrc

/-! ## The decidable parts, for deciding fixtures -/

/-- The computable form of `Good`. -/
def goodB (allowed : List String) (s : Status) (c : Claim) : Bool :=
  s.ble c.status && c.carried.all fun a => decide (a ∈ allowed)

theorem goodB_iff (allowed : List String) (s : Status) (c : Claim) :
    goodB allowed s c = true ↔ Good allowed s c := by
  rw [goodB, Bool.and_eq_true]
  exact and_congr Iff.rfl (by simp)

/-- The decidable part of the current rule for the record `e` (`Serves` apart from the
implementation and the reading of the inputs). -/
def admitsB (evs : List (Evidence m I)) (r : EvidenceContract m I) (s : Status)
    (e : Evidence m I) : Bool :=
  servesKey e.contract.key r.key &&
    (r.requirement s).serves (goodB r.env s) (claims evs) e.claim &&
    (r.requirement s).holdsAllowing r.env (claims evs)

theorem admits_of {evs : List (Evidence m I)} {r : EvidenceContract m I} {s : Status}
    {e : Evidence m I} (he : e ∈ evs) (hi : e.contract.impl = r.impl)
    (hc : e.contract.coords = r.coords) (hb : admitsB evs r s e = true) : Admits evs r s := by
  simp only [admitsB, Bool.and_eq_true] at hb
  exact ⟨e, he, ⟨hi, hc, hb.1.1⟩,
    (Requirement.serves_iff (goodB_iff r.env s) _ _ _).1 hb.1.2,
    (Requirement.holdsAllowing_iff _ _ _).1 hb.2⟩

theorem not_admits_of_each {evs : List (Evidence m I)} {r : EvidenceContract m I} {s : Status}
    (h : ∀ e ∈ evs, admitsB evs r s e = false ∨ e.contract.impl ≠ r.impl ∨
      e.contract.coords ≠ r.coords) : ¬ Admits evs r s := by
  rintro ⟨e, he, hs, hser, hsat⟩
  rcases h e he with hb | hi | hc
  · rw [admitsB, hs.key, (Requirement.serves_iff (goodB_iff r.env s) _ _ _).2 hser,
      (Requirement.holdsAllowing_iff _ _ _).2 hsat] at hb
    cases hb
  · exact hi hs.impl
  · exact hc hs.coords

/-- The decidable part of a witness. -/
def witB (r : EvidenceContract m I) (s : Status) (e : Evidence m I) : Bool :=
  servesKey e.contract.key r.key && (r.requirement s).supports e.claim && goodB r.env s e.claim

/-- The computable form of `RangesWellFormed`. -/
def wrB (evs : List (Evidence m I)) (r : EvidenceContract m I) (s : Status) : Bool :=
  (r.requirement s).wellRanged (claims evs)

/-- The decidable rows of `ImpliedOverlap`. -/
def impliedB (r : EvidenceContract m I) (d : Evidence m I) : Bool :=
  decide (d.contract.subject = r.subject) && decide (d.contract.errorDef = r.errorDef) &&
    decide (d.contract.params = r.params) && r.accuracy.implies d.contract.accuracy &&
    !farFrom r d.claim

theorem impliedB_of {r : EvidenceContract m I} {d : Evidence m I} (h : ImpliedOverlap r d) :
    impliedB r d = true := by
  simp [impliedB, h.subject, h.errorDef, h.params, h.accuracy, h.overlap]

/-- No refuted record passes the decidable rows of `ImpliedOverlap`. -/
theorem noImpliedRefutation_of {evs : List (Evidence m I)} {r : EvidenceContract m I}
    (h : (evs.all fun d => d.claim.status != .refuted || !impliedB r d) = true) :
    NoImpliedRefutation evs r := by
  intro d hd hst hi
  have := List.all_eq_true.1 h d hd
  rw [hst, impliedB_of hi] at this
  cases this

theorem admitsW2o_of {evs : List (Evidence m I)} {r : EvidenceContract m I} {s : Status}
    {e : Evidence m I} (he : e ∈ evs) (hi : e.contract.impl = r.impl)
    (hc : e.contract.coords = r.coords) (hw : witB r s e = true)
    (hR : NoImpliedRefutation evs r) (hwr : wrB evs r s = true) : AdmitsW2o evs r s := by
  simp only [witB, Bool.and_eq_true] at hw
  exact ⟨e, ⟨he, ⟨hi, hc, hw.1.1⟩, (Requirement.supports_iff _ _).1 hw.1.2,
    (goodB_iff _ _ _).1 hw.2⟩, hR, (Requirement.wellRanged_iff _ _).1 hwr⟩

theorem not_admitsW2o_of_each {evs : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status}
    (h : ∀ e ∈ evs, (witB r s e && wrB evs r s) = false ∨ e.contract.impl ≠ r.impl ∨
      e.contract.coords ≠ r.coords) : ¬ AdmitsW2o evs r s := by
  rintro ⟨e, ⟨he, hs, hsup, hg⟩, -, hwr⟩
  rcases h e he with hb | hi | hc
  · rw [witB, hs.key, (Requirement.supports_iff _ _).2 hsup, (goodB_iff _ _ _).2 hg, wrB,
      (Requirement.wellRanged_iff _ _).2 hwr] at hb
    cases hb
  · exact hi hs.impl
  · exact hc hs.coords

/-! ## The fail-closed alternative rule

`AdmitsW2o` lets a refutation block only when the required contract provably implies the refuted
one; a refutation whose relation to the ask it cannot establish (another reading of the inputs,
another implementation, an accuracy the ask does not imply, another id) is dropped.
`AdmitsW2oSafe` reverses the burden: every refuted record at hand blocks unless it is provably
irrelevant to the ask (`SetAside`), whatever its id. It keeps the witness and the well-formed
ranges of the alternative rule, and drops, as it does, the weakest-record test of the current
rule. No definition of the assurance model refers to it. -/

/-- A refuted record that is provably irrelevant to `r`: written under the reading of the
inputs and the parameter names of `r`, over a well-formed range provably disjoint from `r`'s.
Such a record has no input in the range of `r` (`SetAside.no_common_input`). The range must be
well-formed because a reversed interval is disjoint from every range, so `far` alone would set
aside a record whose range cannot be judged. -/
structure SetAside (r : EvidenceContract m I) (d : Evidence m I) : Prop where
  coords : d.contract.coords = r.coords
  params : d.contract.params = r.params
  wf : Domain.wellFormedOpt d.claim.domain = true
  far : farFrom r d.claim = true

/-- Every refuted record at hand, under any id, is provably irrelevant to `r`. -/
def NoRelevantRefutation (evs : List (Evidence m I)) (r : EvidenceContract m I) : Prop :=
  ∀ d ∈ evs, d.claim.status = .refuted → SetAside r d

/-- **The fail-closed alternative rule.** A witness, every refuted record at hand provably
irrelevant to `r`, and well-formed ranges. A weaker record over the witness's range does not
defeat the witness; a refutation that is not provably irrelevant blocks. -/
def AdmitsW2oSafe (evs : List (Evidence m I)) (r : EvidenceContract m I) (s : Status) : Prop :=
  ∃ e, Witness evs r s e ∧ NoRelevantRefutation evs r ∧ RangesWellFormed evs r s

/-- On distinct names with one interval each, a point of the intervals is a point of the
domain: the converse of `within_of_holds`. -/
theorem holds_of_within : ∀ {ps : List String} {is : List Interval} {vs : List Int},
    ps.Nodup → ps.length = is.length → Within is vs →
    (zipDomain ps is).Holds (assignment ps vs)
  | [], [], _, _, _, _ => by
    intro q hq
    simp [zipDomain] at hq
  | p :: ps, i :: is, v :: vs, hnd, hl, hw => by
    have hnd' := List.nodup_cons.1 hnd
    have ih := holds_of_within hnd'.2 (by simpa using hl) hw.2
    intro q hq
    obtain ⟨a, b⟩ := q
    simp only [zipDomain, List.zip_cons_cons, List.mem_cons] at hq
    rcases hq with h | hq
    · rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
      show i.Mem (assignment (p :: ps) (v :: vs) p)
      rw [assignment_cons_self]
      exact hw.1
    · have ha : a ∈ ps := (List.of_mem_zip hq).1
      have hne : a ≠ p := fun e => hnd'.1 (e ▸ ha)
      show b.Mem (assignment (p :: ps) (v :: vs) a)
      rw [assignment_cons_ne hne]
      exact ih (a, b) hq
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, hw => by simp [Within] at hw

/-- **What is set aside is irrelevant.** A refuted record that `SetAside` sets aside has no
input in the range of a well-formed `r`: no input whose coordinates lie in its range has
coordinates in the range of `r`. -/
theorem SetAside.no_common_input {r : EvidenceContract m I} {d : Evidence m I}
    (h : SetAside r d) (hr : r.WF) (x : I.ρ)
    (hd : Within d.contract.range (d.contract.coords x)) : ¬ Within r.range (r.coords x) :=
  fun hx => by
    have hfar := h.far
    simp only [farFrom, d.domain_eq] at hfar
    refine Domain.disjoint_sound hfar
      ⟨assignment r.params (r.coords x), holds_of_within hr.nodup hr.len hx, ?_⟩
    have hdh := holds_of_within d.wf.nodup d.wf.len hd
    rw [h.coords] at hdh
    show (zipDomain d.contract.params d.contract.range).Holds _
    rw [h.params] at hdh ⊢
    exact hdh

/-- A record that the alternative rule takes to block is not set aside. -/
theorem not_setAside_of_implied {r : EvidenceContract m I} {d : Evidence m I}
    (hi : ImpliedOverlap r d) : ¬ SetAside r d :=
  fun h => Bool.false_ne_true (hi.overlap.symm.trans h.far)

/-- A refutation that the assurance model applies to the requirement of `r` is not set aside. -/
theorem not_setAside_of_refutes {r : EvidenceContract m I} {s : Status} {d : Evidence m I}
    (hrf : (r.requirement s).Refutes d.claim) : ¬ SetAside r d :=
  fun h => Bool.false_ne_true
    (hrf.2.2.symm.trans ((requirement_elsewhere r s d.claim).trans h.far))

/-- **A refuted record that is not set aside blocks the fail-closed rule**, at every required
status, whatever its id, implementation, reading of the inputs and accuracy. -/
theorem not_admitsW2oSafe_of_refuted {evs : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} {d : Evidence m I} (hd : d ∈ evs) (hst : d.claim.status = .refuted)
    (hn : ¬ SetAside r d) : ¬ AdmitsW2oSafe evs r s :=
  fun ⟨_, _, hR, _⟩ => hn (hR d hd hst)

/-- **Fail-closed, semantically.** An admission of the fail-closed rule leaves no refuted record
at hand with an input in the range of `r`. -/
theorem refuted_disjoint_of_admitsW2oSafe {evs : List (Evidence m I)}
    {r : EvidenceContract m I} {s : Status} (h : AdmitsW2oSafe evs r s) {d : Evidence m I}
    (hd : d ∈ evs) (hst : d.claim.status = .refuted) (x : I.ρ)
    (hx : Within d.contract.range (d.contract.coords x)) : ¬ Within r.range (r.coords x) := by
  obtain ⟨e, hw, hR, -⟩ := h
  exact (hR d hd hst).no_common_input (hw.2.1.wf e.wf) x hx

/-- **The fail-closed rule is the alternative rule with a stronger refutation clause.** -/
theorem admitsW2oSafe_iff {evs : List (Evidence m I)} {r : EvidenceContract m I} {s : Status} :
    AdmitsW2oSafe evs r s ↔ AdmitsW2o evs r s ∧ NoRelevantRefutation evs r := by
  constructor
  · rintro ⟨e, hw, hR, hwr⟩
    exact ⟨⟨e, hw, fun d hd hst hi => not_setAside_of_implied hi (hR d hd hst), hwr⟩, hR⟩
  · rintro ⟨⟨e, hw, -, hwr⟩, hR⟩
    exact ⟨e, hw, hR, hwr⟩

/-- Every admission of the fail-closed rule is one of the alternative rule. -/
theorem admitsW2o_of_admitsW2oSafe {evs : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} (h : AdmitsW2oSafe evs r s) : AdmitsW2o evs r s :=
  (admitsW2oSafe_iff.1 h).1

/-- **No refutation that the current rule applies survives the fail-closed rule**, at every
required status. -/
theorem noRefutation_of_admitsW2oSafe {evs : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} (h : AdmitsW2oSafe evs r s) : NoRefutation evs r s := by
  obtain ⟨-, -, hR, -⟩ := h
  intro c hc hrf
  obtain ⟨d, hd, rfl⟩ := mem_claims.1 hc
  exact not_setAside_of_refutes hrf (hR d hd hrf.2.1)

/-- **Whenever the current rule refuses because of a refutation, the fail-closed rule refuses
too**, at every required status. -/
theorem not_admitsW2oSafe_of_refutes {evs : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} {c : Claim} (hc : c ∈ claims evs) (hrf : (r.requirement s).Refutes c) :
    ¬ AdmitsW2oSafe evs r s :=
  fun h => noRefutation_of_admitsW2oSafe h c hc hrf

/-- **What the fail-closed rule lacks of the current rule is the weakest-record test**: an
admission of the fail-closed rule with a witness that passes it is one of the current rule. -/
theorem admits_of_admitsW2oSafe {evs : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} {e : Evidence m I} (h : AdmitsW2oSafe evs r s) (hw : Witness evs r s e)
    (hd : SameRangeGood evs r s e) : Admits evs r s := by
  have href := noRefutation_of_admitsW2oSafe h
  obtain ⟨-, -, -, hwr⟩ := h
  exact admits_of_normal ⟨e, hw, hd, href, hwr⟩

/-- An admission of the fail-closed rule at `proven` gives what the required contract states. -/
theorem holds_of_admitsW2oSafe_proven {evs : List (Evidence m I)} {r : EvidenceContract m I}
    (h : AdmitsW2oSafe evs r .proven) : r.Holds :=
  holds_of_admitsW2o_proven (admitsW2o_of_admitsW2oSafe h)

/-- **Membership decides the fail-closed rule**, at every required status: order and copies
change no answer. -/
theorem admitsW2oSafe_congr {evs evs' : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} (h : ∀ x, x ∈ evs ↔ x ∈ evs') :
    AdmitsW2oSafe evs r s ↔ AdmitsW2oSafe evs' r s := by
  have hc : ∀ c, c ∈ claims evs ↔ c ∈ claims evs' := fun c => by simp only [mem_claims, h]
  simp only [AdmitsW2oSafe, Witness, NoRelevantRefutation, RangesWellFormed,
    Requirement.WellRanged, h, hc]

/-- **Order.** The fail-closed rule is invariant under every permutation of the records. -/
theorem admitsW2oSafe_perm {evs evs' : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} (hp : evs.Perm evs') : AdmitsW2oSafe evs r s ↔ AdmitsW2oSafe evs' r s :=
  admitsW2oSafe_congr fun _ => hp.mem_iff

/-- **Duplication.** A copy of a record already present changes no answer of the fail-closed
rule. -/
theorem admitsW2oSafe_dup {evs evs' : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} {d : Evidence m I} (hp : evs'.Perm (d :: evs)) (hd : d ∈ evs) :
    AdmitsW2oSafe evs' r s ↔ AdmitsW2oSafe evs r s :=
  admitsW2oSafe_congr (mem_perm_cons_iff_of_mem hp hd)

/-- **Adding a record that is not refuted**, over a well-formed range or none, never turns an
admission of the fail-closed rule into a refusal; its truth is not assumed. -/
theorem admitsW2oSafe_of_add {evs evs' : List (Evidence m I)} {r : EvidenceContract m I}
    {s : Status} {d : Evidence m I} (hp : evs'.Perm (d :: evs)) (hst : d.claim.status ≠ .refuted)
    (hwf : Domain.wellFormedOpt d.claim.domain = true) (h : AdmitsW2oSafe evs r s) :
    AdmitsW2oSafe evs' r s := by
  obtain ⟨e, hw, hR, hwr⟩ := h
  refine ⟨e, ⟨hp.mem_iff.2 (List.mem_cons_of_mem _ hw.1), hw.2⟩, fun x hx hx' => ?_,
    ⟨hwr.1, fun c hc hrc => ?_⟩⟩
  · rcases mem_perm_cons hp hx with rfl | hx
    · exact absurd hx' hst
    · exact hR x hx hx'
  · rcases claims_perm_cons hp hc with rfl | hc
    · exact hwf
    · exact hwr.2 c hc hrc

/-- **An added refutation never turns a refusal of the fail-closed rule into an admission**, at
every required status but `refuted`. -/
theorem not_admitsW2oSafe_add_refuted {evs evs' : List (Evidence m I)}
    {r : EvidenceContract m I} {s : Status} {d : Evidence m I} (hs : s ≠ .refuted)
    (hp : evs'.Perm (d :: evs)) (hst : d.claim.status = .refuted)
    (hn : ¬ AdmitsW2oSafe evs r s) : ¬ AdmitsW2oSafe evs' r s := by
  rintro ⟨e, hw, hR, hwr⟩
  have he : e ∈ evs := (mem_perm_cons hp hw.1).resolve_left fun hed =>
    not_refuted_of_good hs hw.2.2.2 (by rw [hed]; exact hst)
  exact hn ⟨e, ⟨he, hw.2⟩, fun x hx => hR x (hp.mem_iff.2 (List.mem_cons_of_mem _ hx)),
    ⟨hwr.1, fun c hc => hwr.2 c (mem_claims_of_sub
      (fun x hx => hp.mem_iff.2 (List.mem_cons_of_mem _ hx)) hc)⟩⟩

/-- A list with no refuted record has no relevant refutation. -/
theorem noRelevantRefutation_of_none {evs : List (Evidence m I)} {r : EvidenceContract m I}
    (h : (evs.all fun d => d.claim.status != .refuted) = true) : NoRelevantRefutation evs r :=
  fun d hd hst => by
    have := List.all_eq_true.1 h d hd
    simp [hst] at this

theorem admitsW2oSafe_of {evs : List (Evidence m I)} {r : EvidenceContract m I} {s : Status}
    {e : Evidence m I} (he : e ∈ evs) (hi : e.contract.impl = r.impl)
    (hc : e.contract.coords = r.coords) (hw : witB r s e = true)
    (hR : NoRelevantRefutation evs r) (hwr : wrB evs r s = true) : AdmitsW2oSafe evs r s :=
  (admitsW2oSafe_iff.2 ⟨admitsW2o_of he hi hc hw (fun d hd hst hi =>
    not_setAside_of_implied hi (hR d hd hst)) hwr, hR⟩)

/-! ## Controls

Finite fixtures over a toy model, `half n = n / 2` on natural numbers read as themselves, with
three implementations: `exactImpl` (exact everywhere), `upImpl` (within 1 everywhere) and
`capImpl` (exact below 1000, and 0 from 1000 on). Every record is filed under the contract's id
(`run`, `proof`). Some records are false on purpose, as an issuer can write them: each says so.
The truth of an ask is proved from `Holds`, never taken from a rule. Every fixture is private. -/

namespace Controls

/-- Natural numbers in and out, each read as itself. -/
private abbrev natI : Interface Nat := ⟨Nat, Nat, id, id⟩

/-- The toy model. -/
private def half (n : Nat) : Nat := n / 2

/-- The input as its one coordinate. -/
private def plain : Nat → List Int := fun x => [(x : Int)]

/-- Another reading of the input: its successor. -/
private def shifted : Nat → List Int := fun x => [(x : Int) + 1]

private def exactImpl : Nat → Nat := fun n => n / 2
private def upImpl : Nat → Nat := fun n => (n + 1) / 2
private def capImpl : Nat → Nat := fun n => if n < 1000 then n / 2 else 0

/-- A contract over `lo..hi` of the one parameter `x`. -/
private def ct (subject : String) (impl : Nat → Nat) (acc : Accuracy) (lo hi : Int)
    (env : List String := []) (coords : Nat → List Int := plain) (cn : String := "plain")
    (ed : String := modelError) : EvidenceContract half natI :=
  ⟨subject, impl, coords, cn, ed, acc, ["x"], [⟨lo, hi⟩], env⟩

/-- A contract of `ct` is well-formed when its reading gives one coordinate. -/
private theorem ct_wf {subject : String} {impl : Nat → Nat} {acc : Accuracy} {lo hi : Int}
    {env : List String} {coords : Nat → List Int} {cn ed : String}
    (hc : ∀ x, (coords x).length = 1) : (ct subject impl acc lo hi env coords cn ed).WF :=
  ⟨rfl, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, hc⟩

/-- The claim that records a contract, under its id. -/
private def claimOf (c : EvidenceContract half natI) (st : Status) : Claim :=
  { id := c.claimId, status := st, evidence := "", scope := "", premises := [],
    assumptions := c.env, subject := some c.subject, domain := some c.domain }

/-- A record of any status but `proven`: the issuer's word. -/
private def run (c : EvidenceContract half natI) (st : Status := .tested)
    (hst : st ≠ .proven := by decide)
    (hwf : c.WF := by exact ct_wf fun _ => rfl) : Evidence half natI :=
  ⟨c, claimOf c st, hwf, rfl, rfl, rfl, rfl, fun h => absurd h hst⟩

/-- A proof record. -/
private def proof (c : EvidenceContract half natI) (hs : c.Holds)
    (hwf : c.WF := by exact ct_wf fun _ => rfl) : Evidence half natI :=
  ⟨c, claimOf c .proven, hwf, rfl, rfl, rfl, rfl, fun _ => hs⟩

/-- A contract whose reading gives no coordinate on any input is not well-formed, and no record
can be made of it: without well-formedness its statement would be vacuously true. -/
private theorem ct_noCoords_not_wf :
    ¬ (ct "cap" capImpl .exact 0 999 (coords := fun _ => [])).WF :=
  fun h => absurd (h.arity 0) (by decide)

/-- That contract states nothing without well-formedness: it holds although `capImpl` is not
exact at all, which is why `Evidence` asks for well-formedness. -/
private theorem ct_noCoords_vacuous :
    (ct "cap" capImpl .exact 0 2999 (coords := fun _ => [])).Holds :=
  ⟨rfl, fun _ h => absurd h (by simp [ct, Within])⟩

private theorem exact_holds (subject : String) (acc : Accuracy)
    (hacc : Accuracy.implies .exact acc = true) (lo hi : Int) :
    (ct subject exactImpl acc lo hi).Holds :=
  ⟨rfl, fun _ _ => Accuracy.implies_sound (p := .exact) hacc rfl⟩

private theorem up_holds (lo hi : Int) : (ct "up" upImpl (.within 1) lo hi).Holds := by
  refine ⟨rfl, fun (x : Nat) _ => ?_⟩
  show (x + 1) / 2 ≤ x / 2 + 1 ∧ x / 2 ≤ (x + 1) / 2 + 1
  omega

private theorem cap_low_holds {acc : Accuracy} (hacc : Accuracy.implies .exact acc = true)
    {lo hi : Int} (h : hi ≤ 999) : (ct "cap" capImpl acc lo hi).Holds := by
  refine ⟨rfl, fun (x : Nat) hx => Accuracy.implies_sound (p := .exact) hacc ?_⟩
  have hx' : (x : Int) ≤ hi := hx.1.2
  have hlt : x < 1000 := by omega
  show capImpl x = half x
  simp [capImpl, half, hlt]

private theorem cap_far_holds : (ct "cap" capImpl (.within 1500) 1000 3000).Holds := by
  refine ⟨rfl, fun (x : Nat) hx => ?_⟩
  have h1 : (1000 : Int) ≤ x := hx.1.1
  have h2 : (x : Int) ≤ 3000 := hx.1.2
  have hc : capImpl x = 0 := by simp only [capImpl]; split <;> omega
  show capImpl x ≤ half x + 1500 ∧ half x ≤ capImpl x + 1500
  rw [hc]
  simp only [half]
  omega

/-- A contract of `capImpl` over a range with 2000 in it, at an accuracy that 2000 fails, is
false. -/
private theorem cap_fails_at_2000 {acc : Accuracy} {lo hi : Int} {coords : Nat → List Int}
    {cn : String} (hin : Within [⟨lo, hi⟩] (coords 2000))
    (hacc : ¬ acc.Holds (half 2000) (capImpl 2000)) :
    ¬ (ct "cap" capImpl acc lo hi [] coords cn).Holds :=
  fun h => hacc (h.2 2000 hin)

private theorem cap_ne_exact : capImpl ≠ exactImpl :=
  fun h => absurd (congrFun h 1000) (by decide)

private theorem shifted_ne_plain : shifted ≠ plain := fun h => absurd (congrFun h 0) (by decide)

/-! ### The misuse controls -/

/-- Within 2 offered for exact. -/
private def k1e : Evidence half natI := run (ct "cap" capImpl (.within 2) 0 999)
private def k1r : EvidenceContract half natI := ct "cap" capImpl .exact 0 999
/-- Within 4 offered for within 1. -/
private def k2e : Evidence half natI := run (ct "cap" capImpl (.within 4) 0 999)
private def k2r : EvidenceContract half natI := ct "cap" capImpl (.within 1) 0 999
/-- Another error definition. -/
private def k3e : Evidence half natI :=
  run (ct "cap" capImpl (.within 2) 0 999 (ed := "other:exact"))
private def k3r : EvidenceContract half natI := ct "cap" capImpl (.within 2) 0 999
/-- A wider range asked (with `k1e`). -/
private def k4r : EvidenceContract half natI := ct "cap" capImpl (.within 2) 0 1999
/-- Another implementation under another subject. -/
private def k5ae : Evidence half natI := run (ct "exact" exactImpl (.within 2) 0 999)
/-- Another implementation under the same subject (with `k1e`). -/
private def k5br : EvidenceContract half natI := ct "cap" exactImpl (.within 2) 0 999
/-- Another reading of the inputs, labelled as such. -/
private def k6e : Evidence half natI :=
  run (ct "cap" capImpl (.within 2) 0 999 (coords := shifted) (cn := "shifted"))
/-- Another reading of the inputs under the label of the plain one. -/
private def k6be : Evidence half natI :=
  run (ct "cap" capImpl (.within 2) 0 999 (coords := shifted))
/-- An environment that the ask does not allow. -/
private def k7e : Evidence half natI := run (ct "cap" capImpl (.within 2) 0 999 ["env:a"])
private def k7r : EvidenceContract half natI := ct "cap" capImpl (.within 2) 0 999 ["env:b"]
/-- A false tested record of the ask, beside a true proof about another function under the same
subject and id over a wider range. -/
private def ksupE : Evidence half natI := run (ct "cap" capImpl .exact 0 1999)
private def ksupF : Evidence half natI :=
  proof (ct "cap" exactImpl .exact 0 2999) (exact_holds "cap" .exact rfl 0 2999)
private def ksupReq : EvidenceContract half natI := ct "cap" capImpl .exact 0 1999

/-- The ask beside the proof about another function is false: `capImpl` is 0 at 1000. -/
private theorem ksupReq_false : ¬ ksupReq.Holds := fun h =>
  absurd (h.2 1000 ⟨⟨by decide, by decide⟩, trivial⟩)
    (show ¬ capImpl 1000 = half 1000 by decide)

/-- The misuse controls, for a rule `R`: each is refused. -/
private def Misuse
    (R : List (Evidence half natI) → EvidenceContract half natI → Status → Prop) : Prop :=
  ¬ R [k1e] k1r .tested ∧ ¬ R [k2e] k2r .tested ∧ ¬ R [k3e] k3r .tested ∧
    ¬ R [k1e] k4r .tested ∧ ¬ R [k5ae] k3r .tested ∧ ¬ R [k1e] k5br .tested ∧
    ¬ R [k6e] k3r .tested ∧ ¬ R [k6be] k3r .tested ∧ ¬ R [k7e] k7r .tested ∧
    ¬ R [ksupE, ksupF] ksupReq .proven ∧ ¬ R (hit [k1e] k5br) k5br .tested

private theorem misuse_refused_W2o : Misuse AdmitsW2o := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine not_admitsW2o_of_each ?_ <;>
    intro e he
  · rw [List.mem_singleton.1 he]; exact .inl (by decide +kernel)
  · rw [List.mem_singleton.1 he]; exact .inl (by decide +kernel)
  · rw [List.mem_singleton.1 he]; exact .inl (by decide +kernel)
  · rw [List.mem_singleton.1 he]; exact .inl (by decide +kernel)
  · rw [List.mem_singleton.1 he]; exact .inl (by decide +kernel)
  · rw [List.mem_singleton.1 he]; exact .inr (.inl cap_ne_exact)
  · rw [List.mem_singleton.1 he]; exact .inr (.inr shifted_ne_plain)
  · rw [List.mem_singleton.1 he]; exact .inr (.inr shifted_ne_plain)
  · rw [List.mem_singleton.1 he]; exact .inl (by decide +kernel)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact .inl (by decide +kernel)
    · exact .inr (.inl (fun h => cap_ne_exact h.symm))
  · rw [List.mem_singleton.1 (mem_hit.1 he).1]; exact .inr (.inl cap_ne_exact)

/-- Both rules refuse every misuse control (C4). -/
private theorem misuse_refused : Misuse AdmitsW2o ∧ Misuse Admits := by
  refine ⟨misuse_refused_W2o, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := misuse_refused_W2o
  have t : Status.tested ≠ .refuted := by decide
  have p : Status.proven ≠ .refuted := by decide
  exact ⟨fun h => h1 (admitsW2o_of_admits t h), fun h => h2 (admitsW2o_of_admits t h),
    fun h => h3 (admitsW2o_of_admits t h), fun h => h4 (admitsW2o_of_admits t h),
    fun h => h5 (admitsW2o_of_admits t h), fun h => h6 (admitsW2o_of_admits t h),
    fun h => h7 (admitsW2o_of_admits t h), fun h => h8 (admitsW2o_of_admits t h),
    fun h => h9 (admitsW2o_of_admits t h), fun h => h10 (admitsW2o_of_admits p h),
    fun h => h11 (admitsW2o_of_admits t h)⟩

/-! ### Refutations that both rules keep -/

/-- A genuine refutation at 2000: `capImpl` is 0 there, 1000 from the model's value. -/
private def krefR : Evidence half natI :=
  run (ct "cap" capImpl (.within 2) 2000 2000) .refuted
/-- A false tested record over `[1000, 3000]`. -/
private def krefE : Evidence half natI := run (ct "cap" capImpl (.within 2) 1000 3000)
private def krefReq : EvidenceContract half natI := ct "cap" capImpl (.within 2) 1000 3000
/-- A false tested record of a stronger contract. -/
private def kref2E : Evidence half natI := run (ct "cap" capImpl .exact 1000 3000)
private def kref2Req : EvidenceContract half natI := ct "cap" capImpl .exact 1000 3000

private theorem not_within2_at_2000 : ¬ (Accuracy.within 2).Holds (half 2000) (capImpl 2000) :=
  show ¬ (capImpl 2000 ≤ half 2000 + 2 ∧ half 2000 ≤ capImpl 2000 + 2) by decide

private theorem krefR_genuine : ¬ krefR.contract.Holds :=
  cap_fails_at_2000 ⟨⟨by decide, by decide⟩, trivial⟩ not_within2_at_2000

/-- A refutation over a narrower range blocks both rules; the ask is false. -/
private theorem kref : ¬ krefReq.Holds ∧ ¬ AdmitsW2o [krefE, krefR] krefReq .tested ∧
    ¬ Admits [krefE, krefR] krefReq .tested := by
  have hi : ImpliedOverlap krefReq krefR :=
    ⟨rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
  exact ⟨cap_fails_at_2000 ⟨⟨by decide, by decide⟩, trivial⟩ not_within2_at_2000,
    not_admitsW2o_of_implied_overlap (by simp) rfl hi,
    not_admits_of_implied_overlap (by decide) (by simp) rfl hi⟩

/-- A refutation of a weaker contract blocks a stronger ask, in both rules; the ask is false. -/
private theorem kref2 : ¬ kref2Req.Holds ∧ ¬ AdmitsW2o [kref2E, krefR] kref2Req .tested ∧
    ¬ Admits [kref2E, krefR] kref2Req .tested := by
  have hi : ImpliedOverlap kref2Req krefR :=
    ⟨rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
  exact ⟨cap_fails_at_2000 ⟨⟨by decide, by decide⟩, trivial⟩
      (show ¬ capImpl 2000 = half 2000 by decide),
    not_admitsW2o_of_implied_overlap (by simp) rfl hi,
    not_admits_of_implied_overlap (by decide) (by simp) rfl hi⟩

/-- A true record over `[0, 999]`. -/
private def nrefoE : Evidence half natI := run (ct "cap" capImpl (.within 2) 0 999)
/-- A genuine refutation over `[900, 1100]`, which only overlaps `[0, 999]`. -/
private def nrefoR : Evidence half natI :=
  run (ct "cap" capImpl (.within 2) 900 1100) .refuted
private def nrefoReq : EvidenceContract half natI := ct "cap" capImpl (.within 2) 0 999

/-- A refutation of the same contract over a range that only overlaps the ask's blocks both
rules, although the ask is true. -/
private theorem nrefo : nrefoReq.Holds ∧ ¬ nrefoR.contract.Holds ∧
    ¬ AdmitsW2o [nrefoE, nrefoR] nrefoReq .tested ∧
    ¬ Admits [nrefoE, nrefoR] nrefoReq .tested := by
  have hi : ImpliedOverlap nrefoReq nrefoR :=
    ⟨rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
  exact ⟨cap_low_holds rfl (by decide),
    fun h => absurd (h.2 1000 ⟨⟨by decide, by decide⟩, trivial⟩)
      (show ¬ (capImpl 1000 ≤ half 1000 + 2 ∧ half 1000 ≤ capImpl 1000 + 2) by decide),
    not_admitsW2o_of_implied_overlap (by simp) rfl hi,
    not_admits_of_implied_overlap (by decide) (by simp) rfl hi⟩

/-- A refutation of the same contract over a range disjoint from the ask's blocks neither rule:
the true record over `[0, 999]` is admitted beside `krefR` at 2000. -/
private theorem kfar : nrefoReq.Holds ∧ Admits [nrefoE, krefR] nrefoReq .tested ∧
    AdmitsW2o [nrefoE, krefR] nrefoReq .tested :=
  ⟨cap_low_holds rfl (by decide), admits_of (e := nrefoE) (by simp) rfl rfl (by decide +kernel),
    admitsW2o_of (e := nrefoE) (by simp) rfl rfl (by decide +kernel)
      (noImpliedRefutation_of (by decide +kernel)) (by decide +kernel)⟩

/-! ### Where the rules differ -/

/-- An exact proof over `[0, 9999]`. -/
private def kf1E : Evidence half natI :=
  proof (ct "exact" exactImpl .exact 0 9999) (exact_holds "exact" .exact rfl 0 9999)
/-- A true tested record of a weaker contract over the same range, under the same id. -/
private def kf1D : Evidence half natI := run (ct "exact" exactImpl (.within 2) 0 9999)
private def kf1Req : EvidenceContract half natI := ct "exact" exactImpl (.within 2) 0 9999

/-- A true tested record of a weaker contract over the proof's range defeats the proof at
`proven` in the current rule, and not in the alternative rule. The ask is true. -/
private theorem kf1 : kf1Req.Holds ∧ ¬ Admits [kf1E, kf1D] kf1Req .proven ∧
    AdmitsW2o [kf1E, kf1D] kf1Req .proven := by
  refine ⟨exact_holds "exact" (.within 2) rfl 0 9999, not_admits_of_each ?_,
    admitsW2o_of (e := kf1E) (by simp) rfl rfl (by decide +kernel)
      (noImpliedRefutation_of (by decide +kernel)) (by decide +kernel)⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact .inl (by decide +kernel)

/-- A tested record of `within 1` over `[0, 999]`. -/
private def e6Run : Evidence half natI := run (ct "up" upImpl (.within 1) 0 999)
/-- An estimate of the same contract: status `unknown`. -/
private def e6Est : Evidence half natI := run (ct "up" upImpl (.within 1) 0 999) .unknown
private def e6Req : EvidenceContract half natI := ct "up" upImpl (.within 1) 0 999

/-- Both rules admit the tested record alone. Adding an estimate of the same contract, which
refutes nothing, makes the current rule refuse, and not the alternative rule. The ask is
true. -/
private theorem e6 : e6Req.Holds ∧ Admits [e6Run] e6Req .tested ∧
    AdmitsW2o [e6Run] e6Req .tested ∧ ¬ Admits [e6Run, e6Est] e6Req .tested ∧
    AdmitsW2o [e6Run, e6Est] e6Req .tested := by
  have h1 : Admits [e6Run] e6Req .tested :=
    admits_of (e := e6Run) (by simp) rfl rfl (by decide +kernel)
  refine ⟨up_holds 0 999, h1, admitsW2o_of_admits (by decide) h1, not_admits_of_each ?_,
    admitsW2o_of (e := e6Run) (by simp) rfl rfl (by decide +kernel)
      (noImpliedRefutation_of (by decide +kernel)) (by decide +kernel)⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact .inl (by decide +kernel)

/-- A true tested record of `within 1500` over `[1000, 3000]`. -/
private def kref3E : Evidence half natI := run (ct "cap" capImpl (.within 1500) 1000 3000)
private def kref3Req : EvidenceContract half natI :=
  ct "cap" capImpl (.within 1500) 1000 3000

/-- A genuine refutation of `within 2` at 2000 blocks the true `within 1500` over
`[1000, 3000]` in the current rule, which reads every record of the family, and not in the
alternative rule: `within 1500` does not imply `within 2`. -/
private theorem kref3 : kref3Req.Holds ∧ ¬ krefR.contract.Holds ∧
    ¬ Admits [kref3E, krefR] kref3Req .tested ∧ AdmitsW2o [kref3E, krefR] kref3Req .tested := by
  refine ⟨cap_far_holds, krefR_genuine, not_admits_of_each ?_,
    admitsW2o_of (e := kref3E) (by simp) rfl rfl (by decide +kernel)
      (noImpliedRefutation_of (by decide +kernel)) (by decide +kernel)⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact .inl (by decide +kernel)

/-- A true tested record over `[0, 999]`. -/
private def kconvE : Evidence half natI := run (ct "cap" capImpl (.within 2) 0 999)
/-- A genuine refutation under the shifted reading, over coordinates `[0, 1999]`. -/
private def kconvR : Evidence half natI :=
  run (ct "cap" capImpl (.within 2) 0 1999 (coords := shifted) (cn := "shifted")) .refuted
private def kconvReq : EvidenceContract half natI := ct "cap" capImpl (.within 2) 0 999

/-- A genuine refutation under another reading of the inputs, filed under the same id, blocks
the true ask in the current rule, and not in the alternative rule, which compares the
readings. -/
private theorem kconv : kconvReq.Holds ∧ ¬ kconvR.contract.Holds ∧
    ¬ Admits [kconvE, kconvR] kconvReq .tested ∧
    AdmitsW2o [kconvE, kconvR] kconvReq .tested := by
  refine ⟨cap_low_holds rfl (by decide),
    fun h => absurd (h.2 1000 ⟨⟨by decide, by decide⟩, trivial⟩)
      (show ¬ (capImpl 1000 ≤ half 1000 + 2 ∧ half 1000 ≤ capImpl 1000 + 2) by decide),
    not_admits_of_each ?_,
    admitsW2o_of (e := kconvE) (by simp) rfl rfl (by decide +kernel) ?_ (by decide +kernel)⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact .inl (by decide +kernel)
  · intro d hd hst hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact absurd hst (by decide +kernel)
    · exact shifted_ne_plain hi.coords

/-! ### Changing the list of records

Each control is decided from the fixtures, not from the theorems on changing the list. -/

/-- Order and copies: the estimate first, and the tested record twice, answer as in `e6`. -/
private theorem korder : e6Req.Holds ∧ ¬ Admits [e6Est, e6Run] e6Req .tested ∧
    AdmitsW2o [e6Est, e6Run] e6Req .tested ∧ Admits [e6Run, e6Run] e6Req .tested ∧
    AdmitsW2o [e6Run, e6Run] e6Req .tested ∧ ¬ Admits [e6Run, e6Est, e6Run] e6Req .tested := by
  refine ⟨up_holds 0 999, not_admits_of_each ?_,
    admitsW2o_of (e := e6Run) (by simp) rfl rfl (by decide +kernel)
      (noImpliedRefutation_of (by decide +kernel)) (by decide +kernel),
    admits_of (e := e6Run) (by simp) rfl rfl (by decide +kernel),
    admitsW2o_of (e := e6Run) (by simp) rfl rfl (by decide +kernel)
      (noImpliedRefutation_of (by decide +kernel)) (by decide +kernel), not_admits_of_each ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact .inl (by decide +kernel)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact .inl (by decide +kernel)

/-- Removing the only witness: both rules admit `e6Run` alone and refuse the empty list. -/
private theorem konly : e6Req.Holds ∧ Admits [e6Run] e6Req .tested ∧
    AdmitsW2o [e6Run] e6Req .tested ∧ ¬ Admits [] e6Req .tested ∧
    ¬ AdmitsW2o [] e6Req .tested :=
  ⟨e6.1, e6.2.1, e6.2.2.1, fun ⟨_, he, _⟩ => (nomatch he),
    fun ⟨_, hw, _⟩ => (nomatch hw.1)⟩

/-- A true tested record of `within 1` over the wider `[0, 1999]`. -/
private def kwitP : Evidence half natI := run (ct "up" upImpl (.within 1) 0 1999)

/-- A witness can remain and the current rule refuse. Beside `kwitP` both rules admit; removing
`kwitP` leaves the witness `e6Run`, which the estimate over its range defeats in the current
rule. The alternative rule admits both lists. The ask is true. -/
private theorem kwit : e6Req.Holds ∧ Admits [kwitP, e6Run, e6Est] e6Req .tested ∧
    AdmitsW2o [kwitP, e6Run, e6Est] e6Req .tested ∧
    Witness [e6Run, e6Est] e6Req .tested e6Run ∧ ¬ Admits [e6Run, e6Est] e6Req .tested ∧
    AdmitsW2o [e6Run, e6Est] e6Req .tested := by
  have h : Admits [kwitP, e6Run, e6Est] e6Req .tested :=
    admits_of (e := kwitP) (by simp) rfl rfl (by decide +kernel)
  refine ⟨up_holds 0 999, h, admitsW2o_of (e := kwitP) (by simp) rfl rfl (by decide +kernel)
      (noImpliedRefutation_of (by decide +kernel)) (by decide +kernel),
    ⟨by simp, ⟨rfl, rfl, by decide +kernel⟩,
      (Requirement.supports_iff _ _).1 (by decide +kernel),
      (goodB_iff _ _ _).1 (by decide +kernel)⟩, not_admits_of_each ?_,
    admitsW2o_of (e := e6Run) (by simp) rfl rfl (by decide +kernel)
      (noImpliedRefutation_of (by decide +kernel)) (by decide +kernel)⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact .inl (by decide +kernel)

/-- Removing a refutation: without the genuine refutation `nrefoR` both rules admit the true
ask; with it both refuse (`nrefo`). -/
private theorem kremref : nrefoReq.Holds ∧ ¬ AdmitsW2o [nrefoE, nrefoR] nrefoReq .tested ∧
    ¬ Admits [nrefoE, nrefoR] nrefoReq .tested ∧ Admits [nrefoE] nrefoReq .tested ∧
    AdmitsW2o [nrefoE] nrefoReq .tested :=
  ⟨nrefo.1, nrefo.2.2.1, nrefo.2.2.2,
    admits_of (e := nrefoE) (by simp) rfl rfl (by decide +kernel),
    admitsW2o_of (e := nrefoE) (by simp) rfl rfl (by decide +kernel)
      (noImpliedRefutation_of (by decide +kernel)) (by decide +kernel)⟩

/-- A tested record over the empty interval `[5, 3]`: its contract is well-formed (one name, one
interval, one coordinate), its range is not. -/
private def kill : Evidence half natI := run (ct "cap" capImpl (.within 2) 5 3)

/-- Removing a record over an ill-formed range: with `kill` both rules refuse the true ask,
without it both admit. -/
private theorem kremill : nrefoReq.Holds ∧ ¬ AdmitsW2o [nrefoE, kill] nrefoReq .tested ∧
    ¬ Admits [nrefoE, kill] nrefoReq .tested ∧ Admits [nrefoE] nrefoReq .tested ∧
    AdmitsW2o [nrefoE] nrefoReq .tested := by
  have h : ¬ AdmitsW2o [nrefoE, kill] nrefoReq .tested :=
    not_admitsW2o_of_illFormed_record (d := kill) (by simp) rfl rfl (by decide +kernel)
  exact ⟨nrefo.1, h, fun h' => h (admitsW2o_of_admits (by decide) h'), kremref.2.2.2.1,
    kremref.2.2.2.2⟩

/-- A genuine refutation of `exact` over `[0, 1999]`: `capImpl` is 0 at 1000. -/
private def krefX : Evidence half natI := run (ct "cap" capImpl .exact 0 1999) .refuted

/-- At the required status `refuted`, an added refutation turns a refusal into an admission in
both rules: the refuted record of the stronger `exact` serves the true ask `within 2` and is its
own witness, since every status reaches `refuted`, and `within 2` does not imply `exact`. -/
private theorem kreflevel : nrefoReq.Holds ∧ ¬ krefX.contract.Holds ∧
    ¬ Admits [] nrefoReq .refuted ∧ ¬ AdmitsW2o [] nrefoReq .refuted ∧
    Admits [krefX] nrefoReq .refuted ∧ AdmitsW2o [krefX] nrefoReq .refuted :=
  ⟨nrefo.1, fun h => absurd (h.2 1000 ⟨⟨by decide, by decide⟩, trivial⟩)
      (show ¬ capImpl 1000 = half 1000 by decide),
    fun ⟨_, he, _⟩ => (nomatch he), fun ⟨_, hw, _⟩ => (nomatch hw.1),
    admits_of (e := krefX) (by simp) rfl rfl (by decide +kernel),
    admitsW2o_of (e := krefX) (by simp) rfl rfl (by decide +kernel)
      (noImpliedRefutation_of (by decide +kernel)) (by decide +kernel)⟩

private theorem up_ne_cap : upImpl ≠ capImpl := fun h => absurd (congrFun h 1) (by decide)

/-- A genuine refutation of `exact` for `upImpl` over `[0, 999]` under the subject `cap`, so
filed under the id of `nrefoReq`: `upImpl 1 = 1`, the model's value is 0. -/
private def kcollB : Evidence half natI := run (ct "cap" upImpl .exact 0 999) .refuted

/-- An estimate of `within 2` for `upImpl` over `[0, 999]` under the subject `cap`. -/
private def kcollC : Evidence half natI := run (ct "cap" upImpl (.within 2) 0 999) .unknown

/-- A refuted collision: `kcollB` has the id of the true ask and another implementation. The
fast path keeps it, the current rule refuses, and the alternative rule admits. -/
private theorem kcoll : nrefoReq.Holds ∧ ¬ kcollB.contract.Holds ∧
    kcollB.contract.claimId = nrefoReq.claimId ∧ kcollB ∈ hit [nrefoE, kcollB] nrefoReq ∧
    ¬ Admits [nrefoE, kcollB] nrefoReq .tested ∧
    AdmitsW2o [nrefoE, kcollB] nrefoReq .tested := by
  refine ⟨nrefo.1, fun h => absurd (h.2 1 ⟨⟨by decide, by decide⟩, trivial⟩)
      (show ¬ upImpl 1 = half 1 by decide), rfl, mem_hit.2 ⟨by simp, rfl⟩,
    not_admits_of_each ?_,
    admitsW2o_of (e := nrefoE) (by simp) rfl rfl (by decide +kernel) ?_ (by decide +kernel)⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact .inl (by decide +kernel)
  · intro d hd hst hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact absurd hst (by decide +kernel)
    · exact up_ne_cap hi.impl

/-- A weaker collision: the estimate `kcollC`, of another implementation under the id of the
true ask and over its range, turns an admission of the current rule into a refusal; the
alternative rule still admits. -/
private theorem kcoll2 : nrefoReq.Holds ∧ Admits [nrefoE] nrefoReq .tested ∧
    ¬ Admits [kcollC, nrefoE] nrefoReq .tested ∧
    AdmitsW2o [kcollC, nrefoE] nrefoReq .tested := by
  refine ⟨nrefo.1, kremref.2.2.2.1, not_admits_of_each ?_,
    admitsW2o_of (e := nrefoE) (by simp) rfl rfl (by decide +kernel)
      (noImpliedRefutation_of (by decide +kernel)) (by decide +kernel)⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact .inl (by decide +kernel)

/-! ### Refutations that the alternative rule does not count

Each ask below is false, the tested record of it beside the refutation is false too (as an
issuer can write it), and the refutation is genuine and fails at an input of the asked range.
The alternative rule admits each; the current rule refuses A1 to A3 and admits A1b and A5; the
fail-closed rule refuses every one. -/

private theorem not_within2_at_3000 : ¬ (Accuracy.within 2).Holds (half 3000) (capImpl 3000) :=
  show ¬ (capImpl 3000 ≤ half 3000 + 2 ∧ half 3000 ≤ capImpl 3000 + 2) by decide

/-- A1: a genuine refutation at the input 2000, under the shifted reading (coordinate 2001). -/
private def kA1R : Evidence half natI :=
  run (ct "cap" capImpl (.within 2) 2001 2001 (coords := shifted) (cn := "shifted")) .refuted

/-- A1: beside the false `krefE`, the refutation under another reading does not block the
alternative rule, which compares the readings as functions; it blocks the current rule and the
fail-closed rule. The ask is false. -/
private theorem kA1 : ¬ krefReq.Holds ∧ ¬ kA1R.contract.Holds ∧
    ¬ Admits [krefE, kA1R] krefReq .tested ∧ AdmitsW2o [krefE, kA1R] krefReq .tested ∧
    ¬ AdmitsW2oSafe [krefE, kA1R] krefReq .tested := by
  refine ⟨kref.1, fun h => not_within2_at_2000 (h.2 2000 ⟨⟨by decide, by decide⟩, trivial⟩),
    not_admits_of_collision_refuted (d := kA1R) (by decide) (by simp) rfl rfl rfl
      (by decide +kernel),
    admitsW2o_of (e := krefE) (by simp) rfl rfl (by decide +kernel) ?_ (by decide +kernel),
    not_admitsW2oSafe_of_refuted (d := kA1R) (by simp) rfl
      (fun h => shifted_ne_plain h.coords)⟩
  intro d hd hst hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact absurd hst (by decide +kernel)
  · exact shifted_ne_plain hi.coords

/-- A1, the classification: for every implementation, the ask's contract implies the refuted
one (the shifted coordinate 2001 is the input 2000), and the alternative rule's test of
implication fails on its `coords` row alone. -/
private theorem kA1_implied (f : Nat → Nat) : ((ct "cap" f (.within 2) 1000 3000).Holds →
      (ct "cap" f (.within 2) 2001 2001 (coords := shifted) (cn := "shifted")).Holds) ∧
    ¬ ImpliedOverlap krefReq kA1R :=
  ⟨fun h => ⟨rfl, fun (x : Nat) hx => by
    have h1 : (2001 : Int) ≤ (x : Int) + 1 := hx.1.1
    have h2 : (x : Int) + 1 ≤ 2001 := hx.1.2
    exact h.2 x ⟨⟨by show (1000 : Int) ≤ x; omega, by show (x : Int) ≤ 3000; omega⟩, trivial⟩⟩,
    fun hi => shifted_ne_plain hi.coords⟩

/-- A1b: a genuine refutation at the input 3000, under the shifted reading: its coordinate 3001
is outside the asked coordinates `[1000, 3000]` although its input is inside. -/
private def kA1bR : Evidence half natI :=
  run (ct "cap" capImpl (.within 2) 3001 3001 (coords := shifted) (cn := "shifted")) .refuted

/-- A1b: the current rule compares the coordinates of two readings as if they were one, finds
them disjoint and admits the false ask; so does the alternative rule; the fail-closed rule
refuses. -/
private theorem kA1b : ¬ krefReq.Holds ∧ ¬ kA1bR.contract.Holds ∧
    Admits [krefE, kA1bR] krefReq .tested ∧ AdmitsW2o [krefE, kA1bR] krefReq .tested ∧
    ¬ AdmitsW2oSafe [krefE, kA1bR] krefReq .tested := by
  have h : Admits [krefE, kA1bR] krefReq .tested :=
    admits_of (e := krefE) (by simp) rfl rfl (by decide +kernel)
  exact ⟨kref.1, fun h => not_within2_at_3000 (h.2 3000 ⟨⟨by decide, by decide⟩, trivial⟩), h,
    admitsW2o_of_admits (by decide) h,
    not_admitsW2oSafe_of_refuted (d := kA1bR) (by simp) rfl
      (fun h => shifted_ne_plain h.coords)⟩

/-- Another build of `capImpl`: equal to it below 5000, repaired from 5000 on. -/
private def capB : Nat → Nat := fun n => if n < 5000 then capImpl n else n / 2

private theorem capB_ne_cap : capB ≠ capImpl := fun h => absurd (congrFun h 5000) (by decide)

/-- A2, the classification: on every range below 5000 a contract of `capB` holds exactly when the
same contract of `capImpl` does, while the two are different functions (`capB_ne_cap`). -/
private theorem capB_iff {acc : Accuracy} {lo hi : Int} (h : hi ≤ 4999) :
    (ct "cap" capB acc lo hi).Holds ↔ (ct "cap" capImpl acc lo hi).Holds := by
  have agree : ∀ x : Nat, Within [⟨lo, hi⟩] (plain x) → capB x = capImpl x := fun x hx => by
    have : (x : Int) ≤ hi := hx.1.2
    have hlt : x < 5000 := by omega
    simp [capB, hlt]
  refine ⟨fun hh => ⟨hh.1, fun x hx => ?_⟩, fun hh => ⟨hh.1, fun x hx => ?_⟩⟩
  · show acc.Holds (half x) (capImpl x)
    rw [← agree x hx]
    exact hh.2 x hx
  · show acc.Holds (half x) (capB x)
    rw [agree x hx]
    exact hh.2 x hx

/-- A2: a genuine refutation of the ask's contract for the other build `capB`. -/
private def kA2R : Evidence half natI := run (ct "cap" capB (.within 2) 1000 3000) .refuted

/-- A2: the alternative rule compares the implementations as functions and drops the refutation
of the other build; the current rule and the fail-closed rule refuse. The ask is false. -/
private theorem kA2 : ¬ krefReq.Holds ∧ ¬ kA2R.contract.Holds ∧
    ¬ Admits [krefE, kA2R] krefReq .tested ∧ AdmitsW2o [krefE, kA2R] krefReq .tested ∧
    ¬ AdmitsW2oSafe [krefE, kA2R] krefReq .tested := by
  refine ⟨kref.1, fun h => kref.1 ((capB_iff (by decide)).1 h),
    not_admits_of_collision_refuted (d := kA2R) (by decide) (by simp) rfl rfl rfl
      (by decide +kernel),
    admitsW2o_of (e := krefE) (by simp) rfl rfl (by decide +kernel) ?_ (by decide +kernel),
    not_admitsW2oSafe_of_refuted (d := kA2R) (by simp) rfl
      (fun h => absurd h.far (by decide +kernel))⟩
  intro d hd hst hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact absurd hst (by decide +kernel)
  · exact capB_ne_cap hi.impl

/-- A3: the ask `within 500` over `[1000, 3000]`, false (error 1000 at 2000). -/
private def kA3Req : EvidenceContract half natI := ct "cap" capImpl (.within 500) 1000 3000
/-- A false tested record of it. -/
private def kA3E : Evidence half natI := run kA3Req

/-- A3: the genuine refutation `krefR` of `within 2` at 2000 does not block the alternative rule,
since `within 500` does not imply `within 2`; the current rule and the fail-closed rule refuse.
The ask is false. -/
private theorem kA3 : ¬ kA3Req.Holds ∧ ¬ krefR.contract.Holds ∧
    ¬ Admits [kA3E, krefR] kA3Req .tested ∧ AdmitsW2o [kA3E, krefR] kA3Req .tested ∧
    ¬ AdmitsW2oSafe [kA3E, krefR] kA3Req .tested :=
  ⟨fun h => absurd (h.2 2000 ⟨⟨by decide, by decide⟩, trivial⟩)
      (show ¬ (capImpl 2000 ≤ half 2000 + 500 ∧ half 2000 ≤ capImpl 2000 + 500) by decide),
    krefR_genuine,
    not_admits_of_collision_refuted (d := krefR) (by decide) (by simp) rfl rfl rfl
      (by decide +kernel),
    admitsW2o_of (e := kA3E) (by simp) rfl rfl (by decide +kernel)
      (noImpliedRefutation_of (by decide +kernel)) (by decide +kernel),
    not_admitsW2oSafe_of_refuted (d := krefR) (by simp) rfl
      (fun h => absurd h.far (by decide +kernel))⟩

/-- A3, the classification: the ask does not imply the refuted contract for every
implementation, since some implementation (not `capImpl`) is within 500 on `[1000, 3000]` and not
within 2 at 2000. A refutation of `within 2` records that the error exceeds 2 somewhere, not how
far. -/
private theorem kA3_not_implied : ∃ f : Nat → Nat, (ct "cap" f (.within 500) 1000 3000).Holds ∧
    ¬ (ct "cap" f (.within 2) 2000 2000).Holds :=
  ⟨fun n => n / 2 + 3, ⟨rfl, fun (x : Nat) _ => by
      show x / 2 + 3 ≤ half x + 500 ∧ half x ≤ x / 2 + 3 + 500
      simp only [half]
      omega⟩,
    fun h => absurd (h.2 2000 ⟨⟨by decide, by decide⟩, trivial⟩)
      (show ¬ (2000 / 2 + 3 ≤ half 2000 + 2 ∧ half 2000 ≤ 2000 / 2 + 3 + 2) by decide)⟩

/-- A5: a genuine refutation at 2000 written on the parameter name `y`, so filed under another
id than the ask's. -/
private def kA5R : Evidence half natI :=
  run ⟨"cap", capImpl, plain, "plain", modelError, .within 2, ["y"], [⟨2000, 2000⟩], []⟩ .refuted
    (hwf := ⟨rfl, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun _ => rfl⟩)

/-- A5: under another id the refutation is read by neither the current nor the alternative rule,
and both admit the false ask; the fail-closed rule reads every refuted record and refuses. The
records filed under the ask's id leave it out, so the fail-closed rule admits there: the fast
path is not exact for it. -/
private theorem kA5 : ¬ krefReq.Holds ∧ ¬ kA5R.contract.Holds ∧
    Admits [krefE, kA5R] krefReq .tested ∧ AdmitsW2o [krefE, kA5R] krefReq .tested ∧
    ¬ AdmitsW2oSafe [krefE, kA5R] krefReq .tested ∧
    AdmitsW2oSafe (hit [krefE, kA5R] krefReq) krefReq .tested := by
  have h : Admits [krefE, kA5R] krefReq .tested :=
    admits_of (e := krefE) (by simp) rfl rfl (by decide +kernel)
  refine ⟨kref.1, fun h => not_within2_at_2000 (h.2 2000 ⟨⟨by decide, by decide⟩, trivial⟩), h,
    admitsW2o_of_admits (by decide) h,
    not_admitsW2oSafe_of_refuted (d := kA5R) (by simp) rfl
      (fun h => absurd h.params (by decide)),
    admitsW2oSafe_of (e := krefE) (mem_hit.2 ⟨by simp, rfl⟩) rfl rfl (by decide +kernel) ?_
      (by decide +kernel)⟩
  intro d hd hst
  obtain ⟨hd, hid⟩ := mem_hit.1 hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact absurd hst (by decide +kernel)
  · exact absurd hid (by decide +kernel)

/-! ### What the fail-closed rule keeps and what it costs -/

/-- The fail-closed rule keeps the admissions of the alternative rule that rest on dropping the
weakest-record test (`kf1`, `e6`), and the true asks beside no refutation or a refutation over a
disjoint range under the same reading (`kfar`). Every ask here is true. -/
private theorem kSafeKeep : AdmitsW2oSafe [kf1E, kf1D] kf1Req .proven ∧
    AdmitsW2oSafe [e6Run, e6Est] e6Req .tested ∧
    AdmitsW2oSafe [nrefoE, krefR] nrefoReq .tested ∧ AdmitsW2oSafe [nrefoE] nrefoReq .tested :=
  ⟨admitsW2oSafe_of (e := kf1E) (by simp) rfl rfl (by decide +kernel)
      (noRelevantRefutation_of_none (by decide +kernel)) (by decide +kernel),
    admitsW2oSafe_of (e := e6Run) (by simp) rfl rfl (by decide +kernel)
      (noRelevantRefutation_of_none (by decide +kernel)) (by decide +kernel),
    admitsW2oSafe_of (e := nrefoE) (by simp) rfl rfl (by decide +kernel)
      (fun d hd hst => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact absurd hst (by decide +kernel)
        · exact ⟨rfl, rfl, by decide +kernel, by decide +kernel⟩) (by decide +kernel),
    admitsW2oSafe_of (e := nrefoE) (by simp) rfl rfl (by decide +kernel)
      (noRelevantRefutation_of_none (by decide +kernel)) (by decide +kernel)⟩

/-- **The cost of failing closed.** The fail-closed rule refuses true asks that the alternative
rule admits beside a refutation it cannot set aside: of a stronger accuracy over an overlapping
range (`kref3`), under another reading (`kconv`), of another implementation (`kcoll`); and a
true ask that the current rule admits beside a refutation under another id. -/
private theorem kSafeCost : kref3Req.Holds ∧ AdmitsW2o [kref3E, krefR] kref3Req .tested ∧
    ¬ AdmitsW2oSafe [kref3E, krefR] kref3Req .tested ∧
    kconvReq.Holds ∧ AdmitsW2o [kconvE, kconvR] kconvReq .tested ∧
    ¬ AdmitsW2oSafe [kconvE, kconvR] kconvReq .tested ∧
    nrefoReq.Holds ∧ AdmitsW2o [nrefoE, kcollB] nrefoReq .tested ∧
    ¬ AdmitsW2oSafe [nrefoE, kcollB] nrefoReq .tested ∧
    Admits [nrefoE, kA5R] nrefoReq .tested ∧ ¬ AdmitsW2oSafe [nrefoE, kA5R] nrefoReq .tested :=
  ⟨kref3.1, kref3.2.2.2,
    not_admitsW2oSafe_of_refuted (d := krefR) (by simp) rfl
      (fun h => absurd h.far (by decide +kernel)),
    kconv.1, kconv.2.2.2,
    not_admitsW2oSafe_of_refuted (d := kconvR) (by simp) rfl
      (fun h => shifted_ne_plain h.coords),
    nrefo.1, kcoll.2.2.2.2.2,
    not_admitsW2oSafe_of_refuted (d := kcollB) (by simp) rfl
      (fun h => absurd h.far (by decide +kernel)),
    admits_of (e := nrefoE) (by simp) rfl rfl (by decide +kernel),
    not_admitsW2oSafe_of_refuted (d := kA5R) (by simp) rfl
      (fun h => absurd h.params (by decide))⟩

/-- A genuine refutation of an unrelated family: another subject and implementation, the
parameter name `z`, `exact` at 5 (`upImpl 5 = 3`, the model's value is 2). -/
private def kUnrel : Evidence half natI :=
  run ⟨"up", upImpl, plain, "plain", modelError, .exact, ["z"], [⟨5, 5⟩], []⟩ .refuted
    (hwf := ⟨rfl, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun _ => rfl⟩)

/-- **One unrelated refutation at hand blocks the fail-closed rule.** Beside `kUnrel`, the true
ask `nrefoReq` is admitted by the current and the alternative rule and refused by the
fail-closed rule, which sets aside only refutations under the ask's reading and parameter names
over a disjoint range: unless the caller narrows the records at hand to the ask's family, one
unrelated refutation refuses every ask whose reading or parameter names differ from its own. -/
private theorem kSafeUnrelated : nrefoReq.Holds ∧ ¬ kUnrel.contract.Holds ∧
    Admits [nrefoE, kUnrel] nrefoReq .tested ∧ AdmitsW2o [nrefoE, kUnrel] nrefoReq .tested ∧
    ¬ AdmitsW2oSafe [nrefoE, kUnrel] nrefoReq .tested := by
  have h : Admits [nrefoE, kUnrel] nrefoReq .tested :=
    admits_of (e := nrefoE) (by simp) rfl rfl (by decide +kernel)
  exact ⟨nrefo.1, fun h => absurd (h.2 5 ⟨⟨by decide, by decide⟩, trivial⟩)
      (show ¬ upImpl 5 = half 5 by decide), h, admitsW2o_of_admits (by decide) h,
    not_admitsW2oSafe_of_refuted (d := kUnrel) (by simp) rfl
      (fun h => absurd h.params (by decide))⟩

/-- A refuted record with a reversed range `3500..500`, filed under another subject, beside the
false ask `krefReq` and its wrong tested record `krefE`. -/
private def kRevR : Evidence half natI :=
  run (ct "cap-other" capImpl (.within 2) 3500 500) .refuted

/-- **A reversed range is never set aside, under any id.** The false ask `krefReq` beside
`krefE` and a refuted record over the reversed range `3500..500` under another subject is
refused by the fail-closed rule: the record's range is not well-formed, so it blocks, as the
same record does under the ask's id through `RangesWellFormed`. Without the `wf` field of
`SetAside`, `farFrom` finds a reversed interval disjoint from the ask's and the false ask is
admitted. -/
private theorem kSafeReversed : ¬ krefReq.Holds ∧
    ¬ AdmitsW2oSafe [krefE, kRevR] krefReq .tested :=
  ⟨kref.1, not_admitsW2oSafe_of_refuted (d := kRevR) (by simp) rfl
    (fun h => absurd h.wf (by decide +kernel))⟩

/-- A genuine refutation under the shifted reading over coordinates `[1001, 1999]`, the inputs
`[1000, 1998]`, filed under the id of `nrefoReq`: `capImpl` is 0 at 1000. -/
private def kReadR : Evidence half natI :=
  run (ct "cap" capImpl (.within 2) 1001 1999 (coords := shifted) (cn := "shifted")) .refuted

/-- **An extra refusal under the ask's id.** The refutation `kReadR` has no input in the range of
the true ask `nrefoReq`; the current rule compares its coordinates with the ask's as if the
readings were one, finds them disjoint and admits; the fail-closed rule, which sets aside only
refutations under the ask's reading and parameter names, refuses. This is the price of catching
the miss of `kA1b`. -/
private theorem kSafeReading : nrefoReq.Holds ∧ ¬ kReadR.contract.Holds ∧
    kReadR.contract.claimId = nrefoReq.claimId ∧
    (∀ x, Within kReadR.contract.range (kReadR.contract.coords x) →
      ¬ Within nrefoReq.range (nrefoReq.coords x)) ∧
    Admits [nrefoE, kReadR] nrefoReq .tested ∧
    ¬ AdmitsW2oSafe [nrefoE, kReadR] nrefoReq .tested :=
  ⟨nrefo.1, fun h => absurd (h.2 1000 ⟨⟨by decide, by decide⟩, trivial⟩)
      (show ¬ (capImpl 1000 ≤ half 1000 + 2 ∧ half 1000 ≤ capImpl 1000 + 2) by decide),
    rfl,
    fun (x : Nat) hx hy => by
      have h1 : (1001 : Int) ≤ (x : Int) + 1 := hx.1.1
      have h2 : (x : Int) ≤ 999 := hy.1.2
      omega,
    admits_of (e := nrefoE) (by simp) rfl rfl (by decide +kernel),
    not_admitsW2oSafe_of_refuted (d := kReadR) (by simp) rfl
      (fun h => shifted_ne_plain h.coords)⟩

end Controls

open Controls in
/-- **The current rule does not have the property of adding valid evidence**: for some model
and interface, adding a record that is not refuted, over a well-formed range, turns an
admission into a refusal (an estimate added beside a tested record, in the controls). -/
theorem not_mono_admits :
    ¬ ∀ {α : Type} (m : α → Nat) (I : Interface α) (evs evs' : List (Evidence m I))
      (r : EvidenceContract m I) (s : Status) (d : Evidence m I), evs'.Perm (d :: evs) →
      d.claim.status ≠ .refuted → Domain.wellFormedOpt d.claim.domain = true →
      Admits evs r s → Admits evs' r s :=
  fun h => e6.2.2.2.1 (h half natI [e6Run] [e6Run, e6Est] e6Req .tested e6Est
    (List.perm_append_singleton e6Est [e6Run]) (by decide +kernel) (by decide +kernel) e6.2.1)

open Controls in
/-- **A remaining witness does not keep an admission of the current rule**: for some model and
interface, removing a record leaves a witness and turns an admission into a refusal (the
remaining witness is defeated by an estimate over its range). For the alternative rule a
remaining witness is enough (`admitsW2o_sub_iff`). -/
theorem not_witness_keeps_admits :
    ¬ ∀ {α : Type} (m : α → Nat) (I : Interface α) (evs evs' : List (Evidence m I))
      (r : EvidenceContract m I) (s : Status), (∀ x ∈ evs', x ∈ evs) →
      (∃ e, Witness evs' r s e) → Admits evs r s → Admits evs' r s :=
  fun h => kwit.2.2.2.2.1 (h half natI [kwitP, e6Run, e6Est] [e6Run, e6Est] e6Req .tested
    (fun _ hx => List.mem_cons_of_mem _ hx) ⟨e6Run, kwit.2.2.2.1⟩ kwit.2.1)

open Controls in
/-- **At the required status `refuted`, an added refutation can turn a refusal of the alternative
rule into an admission**, for some model and interface. -/
theorem not_refuted_add_safe_admitsW2o :
    ¬ ∀ {α : Type} (m : α → Nat) (I : Interface α) (evs evs' : List (Evidence m I))
      (r : EvidenceContract m I) (d : Evidence m I), evs'.Perm (d :: evs) →
      d.claim.status = .refuted → ¬ AdmitsW2o evs r .refuted → ¬ AdmitsW2o evs' r .refuted :=
  fun h => h half natI [] [krefX] nrefoReq krefX (List.Perm.refl _) rfl kreflevel.2.2.2.1
    kreflevel.2.2.2.2.2

open Controls in
/-- **The same for the current rule.** -/
theorem not_refuted_add_safe_admits :
    ¬ ∀ {α : Type} (m : α → Nat) (I : Interface α) (evs evs' : List (Evidence m I))
      (r : EvidenceContract m I) (d : Evidence m I), evs'.Perm (d :: evs) →
      d.claim.status = .refuted → ¬ Admits evs r .refuted → ¬ Admits evs' r .refuted :=
  fun h => h half natI [] [krefX] nrefoReq krefX (List.Perm.refl _) rfl kreflevel.2.2.1
    kreflevel.2.2.2.2.1

open Controls in
/-- **A collision is not inert for the current rule**: for some model and interface, adding a
record that is not refuted, over a well-formed range, with the id of the ask and another
implementation, turns an admission into a refusal. For the alternative rule it never does
(`admitsW2o_of_add_other_impl`). -/
theorem not_collision_inert_admits :
    ¬ ∀ {α : Type} (m : α → Nat) (I : Interface α) (evs : List (Evidence m I))
      (r : EvidenceContract m I) (s : Status) (d : Evidence m I),
      d.contract.claimId = r.claimId → d.contract.impl ≠ r.impl →
      d.claim.status ≠ .refuted → Domain.wellFormedOpt d.claim.domain = true →
      Admits evs r s → Admits (d :: evs) r s :=
  fun h => kcoll2.2.2.1 (h half natI [nrefoE] nrefoReq .tested kcollC rfl up_ne_cap
    (by decide +kernel) (by decide +kernel) kcoll2.2.1)

open Controls in
/-- **The alternative rule misses a refutation under another reading of the inputs** (A1): for
some model and interface, it admits a false ask beside a genuine refutation filed under the
ask's id (same subject, error definition and parameter names), of the same implementation and
accuracy, that differs from the ask only in its reading of the inputs and has an input in the
asked range. -/
theorem admitsW2o_misses_refutation_reading :
    ¬ ∀ {α : Type} (m : α → Nat) (I : Interface α) (evs : List (Evidence m I))
      (r : EvidenceContract m I) (d : Evidence m I), ¬ r.Holds → d ∈ evs →
      d.claim.status = .refuted → ¬ d.contract.Holds → d.contract.subject = r.subject →
      d.contract.errorDef = r.errorDef → d.contract.params = r.params →
      d.contract.impl = r.impl → d.contract.coords ≠ r.coords →
      d.contract.accuracy = r.accuracy →
      (∃ x, Within d.contract.range (d.contract.coords x) ∧ Within r.range (r.coords x)) →
      ¬ AdmitsW2o evs r .tested :=
  fun h => h half natI [krefE, kA1R] krefReq kA1R kA1.1 (by simp) rfl kA1.2.1 rfl rfl rfl rfl
    shifted_ne_plain rfl
    ⟨2000, ⟨⟨by decide, by decide⟩, trivial⟩, ⟨⟨by decide, by decide⟩, trivial⟩⟩ kA1.2.2.2.1

open Controls in
/-- **The alternative rule misses a refutation of another build** (A2): for some model and
interface, it admits a false ask beside a genuine refutation filed under the ask's id (same
subject, error definition and parameter names), under the same reading, range and accuracy, of
another implementation whose results equal the ask's on the whole asked range. -/
theorem admitsW2o_misses_refutation_build :
    ¬ ∀ {α : Type} (m : α → Nat) (I : Interface α) (evs : List (Evidence m I))
      (r : EvidenceContract m I) (d : Evidence m I), ¬ r.Holds → d ∈ evs →
      d.claim.status = .refuted → ¬ d.contract.Holds → d.contract.subject = r.subject →
      d.contract.errorDef = r.errorDef → d.contract.params = r.params →
      d.contract.coords = r.coords → d.contract.impl ≠ r.impl →
      d.contract.range = r.range → d.contract.accuracy = r.accuracy →
      (∀ x, Within r.range (r.coords x) → I.readOut (d.contract.impl x) = I.readOut (r.impl x)) →
      ¬ AdmitsW2o evs r .tested :=
  fun h => h half natI [krefE, kA2R] krefReq kA2R kA2.1 (by simp) rfl kA2.2.1 rfl rfl rfl rfl
    capB_ne_cap rfl rfl
    (fun (x : Nat) hx => by
      have : (x : Int) ≤ 3000 := hx.1.2
      have hlt : x < 5000 := by omega
      show capB x = capImpl x
      simp [capB, hlt]) kA2.2.2.2.1

open Controls in
/-- **The alternative rule misses a refutation of a stronger accuracy** (A3): for some model and
interface, it admits a false ask beside a genuine refutation filed under the ask's id (same
subject, error definition and parameter names), of the same implementation under the same
reading, that differs from the ask in its accuracy, at an input of the asked range where the ask
fails too. -/
theorem admitsW2o_misses_refutation_accuracy :
    ¬ ∀ {α : Type} (m : α → Nat) (I : Interface α) (evs : List (Evidence m I))
      (r : EvidenceContract m I) (d : Evidence m I), ¬ r.Holds → d ∈ evs →
      d.claim.status = .refuted → ¬ d.contract.Holds → d.contract.subject = r.subject →
      d.contract.errorDef = r.errorDef → d.contract.params = r.params →
      d.contract.impl = r.impl → d.contract.coords = r.coords →
      d.contract.accuracy ≠ r.accuracy →
      (∃ x, Within d.contract.range (d.contract.coords x) ∧ Within r.range (r.coords x) ∧
        ¬ r.accuracy.Holds (m (I.readIn x)) (I.readOut (r.impl x))) →
      ¬ AdmitsW2o evs r .tested :=
  fun h => h half natI [kA3E, krefR] kA3Req krefR kA3.1 (by simp) rfl kA3.2.1 rfl rfl rfl rfl
    rfl (by decide)
    ⟨2000, ⟨⟨by decide, by decide⟩, trivial⟩, ⟨⟨by decide, by decide⟩, trivial⟩,
      show ¬ (capImpl 2000 ≤ half 2000 + 500 ∧ half 2000 ≤ capImpl 2000 + 500) by decide⟩
    kA3.2.2.2.1

open Controls in
/-- **The current rule misses a refutation under another reading too** (A1b): for some model and
interface, it admits a false ask beside a genuine refutation filed under the ask's id (same
subject, error definition and parameter names), of the same implementation and accuracy, that
differs from the ask only in its reading of the inputs and has an input in the asked range,
because it compares the coordinates of two readings as if they were one. The fail-closed rule
refuses it (`not_admitsW2oSafe_of_refuted`). -/
theorem admits_misses_refutation_reading :
    ¬ ∀ {α : Type} (m : α → Nat) (I : Interface α) (evs : List (Evidence m I))
      (r : EvidenceContract m I) (d : Evidence m I), ¬ r.Holds → d ∈ evs →
      d.claim.status = .refuted → ¬ d.contract.Holds → d.contract.subject = r.subject →
      d.contract.errorDef = r.errorDef → d.contract.params = r.params →
      d.contract.impl = r.impl → d.contract.coords ≠ r.coords →
      d.contract.accuracy = r.accuracy →
      (∃ x, Within d.contract.range (d.contract.coords x) ∧ Within r.range (r.coords x)) →
      ¬ Admits evs r .tested :=
  fun h => h half natI [krefE, kA1bR] krefReq kA1bR kA1b.1 (by simp) rfl kA1b.2.1 rfl rfl rfl
    rfl shifted_ne_plain rfl
    ⟨3000, ⟨⟨by decide, by decide⟩, trivial⟩, ⟨⟨by decide, by decide⟩, trivial⟩⟩ kA1b.2.2.1

open Controls in
/-- **The fast path is not exact for the fail-closed rule**: for some model and interface, the
records filed under the ask's id are admitted and the whole list, with a refutation under another
id, is not. -/
theorem not_admitsW2oSafe_hit_iff :
    ¬ ∀ {α : Type} (m : α → Nat) (I : Interface α) (evs : List (Evidence m I))
      (r : EvidenceContract m I) (s : Status),
      AdmitsW2oSafe (hit evs r) r s ↔ AdmitsW2oSafe evs r s :=
  fun h => kA5.2.2.2.2.1 ((h half natI [krefE, kA5R] krefReq .tested).1 kA5.2.2.2.2.2)

open Controls in
/-- **The fail-closed rule refuses some true asks that the alternative rule admits**: for some
model and interface (a refutation of a stronger accuracy over an overlapping range, `kref3`). -/
theorem not_admitsW2oSafe_of_admitsW2o_true :
    ¬ ∀ {α : Type} (m : α → Nat) (I : Interface α) (evs : List (Evidence m I))
      (r : EvidenceContract m I), r.Holds → AdmitsW2o evs r .tested →
      AdmitsW2oSafe evs r .tested :=
  fun h => kSafeCost.2.2.1 (h half natI [kref3E, krefR] kref3Req kSafeCost.1 kSafeCost.2.1)

end EvidenceContract

end Evident.Verification
