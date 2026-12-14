import Governance.Evaluate

/-!
# What the evaluation means, and that the checker computes it

`Governance.Evaluate` computes an assessment with Boolean functions. This module states, as
propositions and without reference to that computation, what it is for evidence to be valid
support of a requirement, for a requirement to be satisfied, and for a result to be eligible
(`docs/placement-policy.md`, Assessment and Validity), and proves that the checker agrees.
-/

namespace Governance

open Evident.Verification.Assurance (Status)

namespace Spec

variable (q : Request)

/-- The evidence is about the requirement's claim. -/
def About (r : Requirement) (e : EvidenceRef) : Prop := e.claim = r.claim

/-- The evidence is bound to the request's result and revision, and was validated. -/
def Bound (e : EvidenceRef) : Prop :=
  e.subject = q.result ∧ e.revision = q.revision ∧ e.validation = .validated

/-- The evidence is valid for the requirement: about it, bound, and on the request's scope. -/
def Valid (r : Requirement) (e : EvidenceRef) : Prop :=
  About r e ∧ Bound q e ∧ e.scope = q.scope

def ValidSupport (r : Requirement) (e : EvidenceRef) : Prop :=
  Valid q r e ∧ e.direction = .supports

def ValidOpposition (r : Requirement) (e : EvidenceRef) : Prop :=
  Valid q r e ∧ e.direction = .opposes

/-- The evidence meets the requirement: an accepted class, and a status at least one of the
statuses that meet it. -/
def Meets (r : Requirement) (e : EvidenceRef) : Prop :=
  e.evidenceClass ∈ r.accepts ∧ ∃ m ∈ r.meetsWith, m ≤ e.status

/-- No evidence about the requirement is bound to another result or revision, unverified or
invalid. -/
def Fresh (r : Requirement) : Prop := ∀ e ∈ q.evidence, About r e → Bound q e

/-- A requirement is satisfied when its evidence is fresh, some valid evidence supports it
and meets it, and no valid evidence opposes it. -/
def Satisfied (r : Requirement) : Prop :=
  Fresh q r ∧ (∃ e ∈ q.evidence, ValidSupport q r e ∧ Meets r e) ∧
    ¬ ∃ e ∈ q.evidence, ValidOpposition q r e

/-- The destination of the request has exactly one policy, `d`. -/
def Selects (P : Policy) (d : DestinationPolicy) : Prop :=
  P.destinations.filter (fun d => decide (d.destination = q.destination)) = [d]

/-- A request is well posed under a policy: the policy is well formed, the destination has
exactly one policy, evidence identifiers are unique and every claim is one the policy
knows. -/
def WellPosed (P : Policy) : Prop :=
  P.wellFormed = true ∧ (∃ d, Selects q P d) ∧ (q.evidence.map (·.id)).Nodup ∧
    ∀ e ∈ q.evidence, ∃ d ∈ P.destinations, ∃ r ∈ d.requirements, r.claim = e.claim

/-- A result is eligible for the destination: the request is well posed and every mandatory
requirement of the destination is satisfied. -/
def Eligible (P : Policy) : Prop :=
  WellPosed q P ∧ ∃ d, Selects q P d ∧ ∀ r ∈ d.requirements, Satisfied q r

end Spec

open Spec

namespace Request

variable {q : Request} {r : Requirement} {e : EvidenceRef}

/-! ## The Boolean functions and the propositions agree -/

theorem about_iff : about r e = true ↔ About r e := by simp [about, About]

theorem bound_iff : q.bound e = true ↔ Bound q e := by
  simp [bound, Bound, Bool.and_eq_true, and_assoc]

theorem valid_iff : q.valid r e = true ↔ Valid q r e := by
  simp only [valid, Valid, Bool.and_eq_true, about_iff, bound_iff, beq_iff_eq, and_assoc]

theorem supports_iff : q.supports r e = true ↔ ValidSupport q r e := by
  simp only [supports, ValidSupport, Bool.and_eq_true, valid_iff, beq_iff_eq]

theorem opposes_iff : q.opposes r e = true ↔ ValidOpposition q r e := by
  simp only [opposes, ValidOpposition, Bool.and_eq_true, valid_iff, beq_iff_eq]

theorem stale_iff : q.stale r e = true ↔ About r e ∧ ¬ Bound q e := by
  simp only [stale, Bool.and_eq_true, about_iff, Bool.not_eq_true', ← bound_iff]
  cases q.bound e <;> simp

theorem meets_iff : r.meets e = true ↔ Meets r e := by
  simp only [Requirement.meets, Meets, Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem]
  rfl

theorem anyStale_iff : q.evidence.any (q.stale r) = true ↔ ¬ Fresh q r := by
  simp only [List.any_eq_true, stale_iff, Fresh]
  constructor
  · rintro ⟨e, he, ha, hb⟩ h; exact hb (h e he ha)
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h fun e he ha => Classical.byContradiction fun hb => hn ⟨e, he, ha, hb⟩

theorem anySupports_iff :
    q.evidence.any (q.supports r) = true ↔ ∃ e ∈ q.evidence, ValidSupport q r e := by
  simp only [List.any_eq_true, supports_iff]

theorem anyOpposes_iff :
    q.evidence.any (q.opposes r) = true ↔ ∃ e ∈ q.evidence, ValidOpposition q r e := by
  simp only [List.any_eq_true, opposes_iff]

theorem anyMeets_iff :
    q.evidence.any (fun e => q.supports r e && r.meets e) = true ↔
      ∃ e ∈ q.evidence, ValidSupport q r e ∧ Meets r e := by
  simp only [List.any_eq_true, Bool.and_eq_true, supports_iff, meets_iff]

/-- `judge` in terms of four Booleans: stale evidence, valid support, valid opposition, and
valid support that meets the requirement. -/
theorem judge_eq (q : Request) (r : Requirement) :
    q.judge r =
      if q.evidence.any (q.stale r) then some .invalidEvidence
      else if q.evidence.any (q.supports r) then
        if q.evidence.any (q.opposes r) then some .conflicting
        else if q.evidence.any (fun e => q.supports r e && r.meets e) then none
        else some .insufficient
      else if q.evidence.any (q.opposes r) then some .refuted
      else some .unknown := by
  unfold judge support
  cases q.evidence.any (q.stale r) <;> cases q.evidence.any (q.supports r) <;>
    cases q.evidence.any (q.opposes r) <;> simp [Support.state]

private theorem anyMeets_supports :
    q.evidence.any (fun e => q.supports r e && r.meets e) = true →
      q.evidence.any (q.supports r) = true := by
  simp only [List.any_eq_true, Bool.and_eq_true]
  rintro ⟨e, he, h, _⟩
  exact ⟨e, he, h⟩

/-- Rewrite `judge` into its four Booleans, each with what it means, and close the goal by
cases on them. -/
local macro "judge_cases" : tactic => `(tactic| (
  have hs := anyStale_iff (q := q) (r := r)
  have hp := anySupports_iff (q := q) (r := r)
  have hn := anyOpposes_iff (q := q) (r := r)
  have hm := anyMeets_iff (q := q) (r := r)
  have hmp := anyMeets_supports (q := q) (r := r)
  rw [judge_eq]
  revert hs hp hn hm hmp
  cases q.evidence.any (q.stale r) <;> cases q.evidence.any (q.supports r) <;>
    cases q.evidence.any (q.opposes r) <;>
    cases q.evidence.any (fun e => q.supports r e && r.meets e) <;>
    simp (config := { contextual := true }) [Satisfied]))

/-- **Soundness and completeness of a requirement.** The checker finds no gap exactly when
the requirement is satisfied. -/
theorem judge_none_iff : q.judge r = none ↔ Satisfied q r := by judge_cases

/-- A gap of reason `invalidEvidence` exactly when some evidence about the requirement is
stale: bound to another result or revision, unverified or invalid. -/
theorem judge_invalidEvidence_iff : q.judge r = some .invalidEvidence ↔ ¬ Fresh q r := by
  judge_cases

/-- A gap of reason `unknown` exactly when the evidence is fresh and none of it is valid
support or valid opposition. -/
theorem judge_unknown_iff :
    q.judge r = some .unknown ↔ Fresh q r ∧ (¬ ∃ e ∈ q.evidence, ValidSupport q r e) ∧
      ¬ ∃ e ∈ q.evidence, ValidOpposition q r e := by
  judge_cases

/-- A gap of reason `refuted` exactly when the evidence is fresh, valid opposition exists and
valid support does not. -/
theorem judge_refuted_iff :
    q.judge r = some .refuted ↔ Fresh q r ∧ (¬ ∃ e ∈ q.evidence, ValidSupport q r e) ∧
      ∃ e ∈ q.evidence, ValidOpposition q r e := by
  judge_cases

/-- A gap of reason `conflicting` exactly when the evidence is fresh and valid support and
valid opposition both exist. -/
theorem judge_conflicting_iff :
    q.judge r = some .conflicting ↔ Fresh q r ∧ (∃ e ∈ q.evidence, ValidSupport q r e) ∧
      ∃ e ∈ q.evidence, ValidOpposition q r e := by
  judge_cases

/-- A gap of reason `insufficient` exactly when the evidence is fresh, valid support exists,
no valid opposition does, and no valid support meets the requirement. -/
theorem judge_insufficient_iff :
    q.judge r = some .insufficient ↔ Fresh q r ∧ (∃ e ∈ q.evidence, ValidSupport q r e) ∧
      (¬ ∃ e ∈ q.evidence, ValidOpposition q r e) ∧
      ¬ ∃ e ∈ q.evidence, ValidSupport q r e ∧ Meets r e := by
  judge_cases

/-! ## The outcome -/

theorem nodup_iff {α} [BEq α] [LawfulBEq α] : ∀ {xs : List α}, nodup xs = true ↔ xs.Nodup
  | [] => by simp [nodup]
  | x :: xs => by
    simp only [nodup, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, ← nodup_iff (xs := xs)]
    cases h : xs.contains x <;> simp_all [List.contains_iff_mem]

theorem canon_eq_nil {xs : List String} : Canon.canon xs = [] ↔ xs = [] := by
  constructor
  · intro h
    cases xs with
    | nil => rfl
    | cons x xs =>
      have : x ∈ Canon.canon (x :: xs) := Canon.mem_canon.mpr (List.mem_cons_self ..)
      rw [h] at this; cases this
  · rintro rfl; rfl

theorem knownClaim_iff {P : Policy} :
    P.knownClaim e = true ↔ ∃ d ∈ P.destinations, ∃ r ∈ d.requirements, r.claim = e.claim := by
  simp [Policy.knownClaim]

theorem policiesFor_eq (q : Request) (P : Policy) :
    q.policiesFor P = P.destinations.filter (fun d => decide (d.destination = q.destination)) :=
  rfl

theorem requirementsIn_of_selects {P : Policy} {d : DestinationPolicy} (h : Selects q P d) :
    q.requirementsIn P = d.requirements := by
  unfold requirementsIn; rw [policiesFor_eq, h]

theorem selects_unique {P : Policy} {d d' : DestinationPolicy} (h : Selects q P d)
    (h' : Selects q P d') : d = d' := by
  unfold Selects at h h'; rw [h] at h'; injection h'

theorem structural_eq_nil_iff {P : Policy} : q.structural P = [] ↔ WellPosed q P := by
  have hsel : (∃ d, Selects q P d) ↔ ∃ d, q.policiesFor P = [d] := Iff.rfl
  unfold structural WellPosed
  rw [hsel]
  simp only [List.append_eq_nil_iff, canon_eq_nil, List.map_eq_nil_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true', Bool.not_eq_false, knownClaim_iff, nodup_iff]
  generalize q.policiesFor P = ps
  rcases ps with _ | ⟨d, _ | ⟨d', l⟩⟩ <;> cases P.wellFormed <;>
    by_cases hn : (q.evidence.map (·.id)).Nodup <;> simp [hn]

theorem gapsOf_eq_nil_iff {rs : List Requirement} :
    q.gapsOf rs = [] ↔ ∀ r ∈ rs, q.judge r = none := by
  simp [gapsOf]

theorem outcomeOf_eligible_iff {s : List String} {g : List Gap} :
    outcomeOf s g = .eligible ↔ s = [] ∧ g = [] := by
  unfold outcomeOf
  cases s <;> cases g <;> simp only [List.isEmpty_nil, List.isEmpty_cons, List.map_nil,
    List.map_cons, Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or, ite_true,
    reduceCtorEq, and_false, false_and, and_self, iff_true, iff_false, List.contains_nil,
    Bool.false_eq_true, ite_false, if_true]
  split <;> (try split) <;> (try split) <;> simp

/-- **Soundness and completeness.** The checker reports `eligible` exactly when the result is
eligible: the request is well posed and every mandatory requirement of the destination is
satisfied. -/
theorem outcome_eligible_iff {P : Policy} : q.outcome P = .eligible ↔ Eligible q P := by
  unfold outcome Eligible
  rw [outcomeOf_eligible_iff, structural_eq_nil_iff, gapsOf_eq_nil_iff]
  constructor
  · rintro ⟨hw, hg⟩
    obtain ⟨d, hd⟩ := hw.2.1
    refine ⟨hw, d, hd, fun r hr => judge_none_iff.mp (hg r ?_)⟩
    rw [requirementsIn_of_selects hd]; exact hr
  · rintro ⟨hw, d, hd, hs⟩
    refine ⟨hw, fun r hr => judge_none_iff.mpr (hs r ?_)⟩
    rw [requirementsIn_of_selects hd] at hr; exact hr

end Request

end Governance
