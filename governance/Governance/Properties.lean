import Governance.Spec

/-!
# Properties of the evaluation

The theorems that `docs/placement-policy.md` (Assessment) asks of the checker, beyond its
soundness and completeness (`Request.outcome_eligible_iff` in `Governance.Spec`):

* the outcome follows the precedence invalid, conflicting, refuted, insufficient, eligible,
  and the gaps are reported whatever the outcome (`outcomeOf_eq`, `mem_gapsOf`);
* every gap names exactly the requirement, the reason and the evidence that bear on it
  (`mem_gapsOf`, `mem_gapEvidence_invalid`, `mem_gapEvidence_valid`);
* no evidence for one requirement compensates for another (`not_eligible_of_unsatisfied`);
* a conflict is never resolved by the checker (`outcome_of_conflicting`);
* the assessment does not depend on the order of the evidence (`assess_reorder`), and the
  observations decide nothing (`outcome_observations`);
* requirements compose by conjunction (`gapsOf_append`), and no destination admits a result
  vacuously (`requirementsIn_ne_nil_of_eligible`);
* eligibility is bound to the revision, and an approval to everything it was given
  (`fresh_of_eligible`, `currentFor_iff`).
-/

namespace Governance

open Spec

namespace Request

variable {q : Request} {r : Requirement} {e : EvidenceRef} {P : Policy}

/-! ## Precedence -/

/-- Whether a gap of the reason is among the gaps. -/
theorem hasReason_iff {g : List Gap} {x : GapReason} :
    (g.map (·.reason)).contains x = true ↔ ∃ y ∈ g, y.reason = x := by
  simp [List.contains_iff_mem]

theorem outcomeOf_eq (s : List String) (g : List Gap) :
    outcomeOf s g =
      if s ≠ [] ∨ ∃ x ∈ g, x.reason = .invalidEvidence then .invalid
      else if ∃ x ∈ g, x.reason = .conflicting then .conflicting
      else if ∃ x ∈ g, x.reason = .refuted then .refuted
      else if g.isEmpty then .eligible
      else .insufficient := by
  unfold outcomeOf
  have hs : (!s.isEmpty) = true ↔ s ≠ [] := by cases s <;> simp
  have he : (!(g.map (·.reason)).isEmpty) = true ↔ ¬ g.isEmpty = true := by cases g <;> simp
  simp only [Bool.or_eq_true, hs, hasReason_iff, he]
  by_cases h : g.isEmpty = true <;> simp only [h, ite_true, ite_false, not_true, not_false_eq_true, Bool.false_eq_true]

theorem outcomeOf_invalid_iff {s : List String} {g : List Gap} :
    outcomeOf s g = .invalid ↔ s ≠ [] ∨ ∃ x ∈ g, x.reason = .invalidEvidence := by
  rw [outcomeOf_eq]
  by_cases h1 : s ≠ [] ∨ ∃ x ∈ g, x.reason = .invalidEvidence
  · rw [if_pos h1]; exact iff_of_true rfl h1
  · rw [if_neg h1]; refine iff_of_false ?_ h1
    split <;> (try split) <;> (try split) <;> decide

theorem outcomeOf_conflicting_iff {s : List String} {g : List Gap} :
    outcomeOf s g = .conflicting ↔
      ¬ (s ≠ [] ∨ ∃ x ∈ g, x.reason = .invalidEvidence) ∧ ∃ x ∈ g, x.reason = .conflicting := by
  rw [outcomeOf_eq]
  by_cases h1 : s ≠ [] ∨ ∃ x ∈ g, x.reason = .invalidEvidence
  · rw [if_pos h1]; exact iff_of_false (by decide) fun h => h.1 h1
  · rw [if_neg h1]
    by_cases h2 : ∃ x ∈ g, x.reason = .conflicting
    · rw [if_pos h2]; exact iff_of_true rfl ⟨h1, h2⟩
    · rw [if_neg h2]; refine iff_of_false ?_ fun h => h2 h.2
      split <;> (try split) <;> decide

theorem outcomeOf_refuted_iff {s : List String} {g : List Gap} :
    outcomeOf s g = .refuted ↔
      ¬ (s ≠ [] ∨ ∃ x ∈ g, x.reason = .invalidEvidence) ∧
        (¬ ∃ x ∈ g, x.reason = .conflicting) ∧ ∃ x ∈ g, x.reason = .refuted := by
  rw [outcomeOf_eq]
  by_cases h1 : s ≠ [] ∨ ∃ x ∈ g, x.reason = .invalidEvidence
  · rw [if_pos h1]; exact iff_of_false (by decide) fun h => h.1 h1
  · rw [if_neg h1]
    by_cases h2 : ∃ x ∈ g, x.reason = .conflicting
    · rw [if_pos h2]; exact iff_of_false (by decide) fun h => h.2.1 h2
    · rw [if_neg h2]
      by_cases h3 : ∃ x ∈ g, x.reason = .refuted
      · rw [if_pos h3]; exact iff_of_true rfl ⟨h1, h2, h3⟩
      · rw [if_neg h3]; refine iff_of_false ?_ fun h => h3 h.2.2
        split <;> decide

theorem outcomeOf_insufficient_iff {s : List String} {g : List Gap} :
    outcomeOf s g = .insufficient ↔
      ¬ (s ≠ [] ∨ ∃ x ∈ g, x.reason = .invalidEvidence) ∧
        (¬ ∃ x ∈ g, x.reason = .conflicting) ∧ (¬ ∃ x ∈ g, x.reason = .refuted) ∧ g ≠ [] := by
  rw [outcomeOf_eq]
  by_cases h1 : s ≠ [] ∨ ∃ x ∈ g, x.reason = .invalidEvidence
  · rw [if_pos h1]; exact iff_of_false (by decide) fun h => h.1 h1
  · rw [if_neg h1]
    by_cases h2 : ∃ x ∈ g, x.reason = .conflicting
    · rw [if_pos h2]; exact iff_of_false (by decide) fun h => h.2.1 h2
    · rw [if_neg h2]
      by_cases h3 : ∃ x ∈ g, x.reason = .refuted
      · rw [if_pos h3]; exact iff_of_false (by decide) fun h => h.2.2.1 h3
      · rw [if_neg h3]
        cases g with
        | nil => exact iff_of_false (by decide) fun h => h.2.2.2 rfl
        | cons x xs => exact iff_of_true rfl ⟨h1, h2, h3, List.cons_ne_nil x xs⟩

/-! ## Exact gaps -/

/-- **Gap exactness.** The gaps are exactly the requirements that the checker judges unmet,
each with its criterion, its reason and the evidence that bears on it. -/
theorem mem_gapsOf {rs : List Requirement} {x : Gap} :
    x ∈ q.gapsOf rs ↔
      ∃ r ∈ rs, ∃ g, q.judge r = some g ∧ x = ⟨r.criterion, g, q.gapEvidence r g⟩ := by
  simp only [gapsOf, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨r, hr, g, hg, rfl⟩; exact ⟨r, hr, g, hg, rfl⟩
  · rintro ⟨r, hr, g, hg, rfl⟩; exact ⟨r, hr, g, hg, rfl⟩

/-- The evidence of a gap of reason `invalidEvidence` is exactly the evidence about the
requirement that is not bound, sorted and without repetition. -/
theorem mem_gapEvidence_invalid {i : String} :
    i ∈ q.gapEvidence r .invalidEvidence ↔
      ∃ e ∈ q.evidence, About r e ∧ ¬ Bound q e ∧ e.id = i := by
  simp only [gapEvidence, Canon.mem_canon, List.mem_map, List.mem_filter, stale_iff]
  constructor
  · rintro ⟨e, ⟨he, ha, hb⟩, rfl⟩; exact ⟨e, he, ha, hb, rfl⟩
  · rintro ⟨e, he, ha, hb, rfl⟩; exact ⟨e, ⟨he, ha, hb⟩, rfl⟩

/-- The evidence of any other gap is exactly the valid evidence for the requirement, of both
directions, sorted and without repetition. -/
theorem mem_gapEvidence_valid {g : GapReason} (hg : g ≠ .invalidEvidence) {i : String} :
    i ∈ q.gapEvidence r g ↔ ∃ e ∈ q.evidence, Valid q r e ∧ e.id = i := by
  cases g <;> first
    | exact absurd rfl hg
    | (simp only [gapEvidence, Canon.mem_canon, List.mem_map, List.mem_filter, valid_iff]
       constructor
       · rintro ⟨e, ⟨he, hv⟩, rfl⟩; exact ⟨e, he, hv, rfl⟩
       · rintro ⟨e, he, hv, rfl⟩; exact ⟨e, ⟨he, hv⟩, rfl⟩)

/-! ## Non-compensation and conflict safety -/

/-- **Non-compensation.** A result whose destination has an unsatisfied requirement is not
eligible, whatever the evidence for the other requirements. -/
theorem not_eligible_of_unsatisfied (hr : r ∈ q.requirementsIn P) (hs : ¬ Satisfied q r) :
    q.outcome P ≠ .eligible := by
  intro he
  obtain ⟨_, d, hd, hall⟩ := outcome_eligible_iff.mp he
  rw [requirementsIn_of_selects hd] at hr
  exact hs (hall r hr)

/-- A requirement of the destination judged unmet for some reason appears among the gaps of
the assessment with that reason. -/
theorem gap_of_judge {g : GapReason} (hr : r ∈ q.requirementsIn P) (hg : q.judge r = some g) :
    ∃ x ∈ (q.assess P).gaps, x.criterion = r.criterion ∧ x.reason = g :=
  ⟨_, mem_gapsOf.mpr ⟨r, hr, g, hg, rfl⟩, rfl, rfl⟩

/-- **Conflict safety.** A requirement with valid support and valid opposition makes the
outcome conflicting, or invalid when the input is also invalid; the checker never resolves a
conflict into eligibility, a refutation or insufficiency. -/
theorem outcome_of_conflicting (hr : r ∈ q.requirementsIn P)
    (hc : q.judge r = some .conflicting) :
    q.outcome P = .invalid ∨ q.outcome P = .conflicting := by
  obtain ⟨x, hx, _, hxr⟩ := gap_of_judge hr hc
  by_cases hi : q.outcome P = .invalid
  · exact .inl hi
  · refine .inr (outcomeOf_conflicting_iff.mpr ⟨fun h => hi (outcomeOf_invalid_iff.mpr h), x, hx, hxr⟩)

/-- Evidence about a requirement that is not bound to the result and revision makes the
outcome invalid. -/
theorem outcome_of_stale (hr : r ∈ q.requirementsIn P) (hs : ¬ Fresh q r) :
    q.outcome P = .invalid := by
  obtain ⟨x, hx, _, hxr⟩ := gap_of_judge hr (judge_invalidEvidence_iff.mpr hs)
  exact outcomeOf_invalid_iff.mpr (.inr ⟨x, hx, hxr⟩)

/-! ## Evidence order -/

/-- Two requests that differ at most in the order of their evidence. -/
structure Reordered (q q' : Request) : Prop where
  result : q.result = q'.result
  revision : q.revision = q'.revision
  destination : q.destination = q'.destination
  scope : q.scope = q'.scope
  snapshot : q.evidenceSnapshot = q'.evidenceSnapshot
  observations : q.observations = q'.observations
  perm : q.evidence.Perm q'.evidence

theorem any_perm {α} {l l' : List α} (h : l.Perm l') (p : α → Bool) : l.any p = l'.any p :=
  Bool.eq_iff_iff.mpr <| by simp only [List.any_eq_true, h.mem_iff]

theorem canon_perm {l l' : List String} (h : l.Perm l') : Canon.canon l = Canon.canon l' :=
  Canon.canon_eq_of_mem_iff fun _ => h.mem_iff

/-- **Evidence-order independence.** The assessment does not depend on the order in which
the evidence is given. -/
theorem assess_reorder {q q' : Request} (h : Reordered q q') (P : Policy) :
    q.assess P = q'.assess P := by
  obtain ⟨res, rev, dst, sc, snap, ev, obs⟩ := q
  obtain ⟨res', rev', dst', sc', snap', ev', obs'⟩ := q'
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, hp⟩ := h
  simp only at h₁ h₂ h₃ h₄ h₅ h₆ hp
  subst h₁ h₂ h₃ h₄ h₅ h₆
  have hjudge : ∀ r, (Request.mk res rev dst sc snap ev obs).judge r =
      (Request.mk res rev dst sc snap ev' obs).judge r := by
    intro r; simp only [judge, support, any_perm hp]; rfl
  have hev : ∀ r g, (Request.mk res rev dst sc snap ev obs).gapEvidence r g =
      (Request.mk res rev dst sc snap ev' obs).gapEvidence r g := by
    intro r g; cases g <;> exact canon_perm ((hp.filter _).map _)
  have hgaps : ∀ rs, (Request.mk res rev dst sc snap ev obs).gapsOf rs =
      (Request.mk res rev dst sc snap ev' obs).gapsOf rs := by
    intro rs; simp only [gapsOf, hjudge, hev]
  have hstr : (Request.mk res rev dst sc snap ev obs).structural P =
      (Request.mk res rev dst sc snap ev' obs).structural P := by
    have hn : nodup (ev.map (·.id)) = nodup (ev'.map (·.id)) :=
      Bool.eq_iff_iff.mpr <| by rw [nodup_iff, nodup_iff]; exact (hp.map _).nodup_iff
    simp only [structural, hn, canon_perm ((hp.filter _).map _)]
    rfl
  simp only [assess, outcome, hgaps, hstr]
  rfl

/-- The observations decide nothing: they are carried into the report only. -/
theorem outcome_observations (o : List String) :
    ({ q with observations := o } : Request).outcome P = q.outcome P := rfl

theorem gaps_observations (o : List String) :
    ({ q with observations := o } : Request).gapsOf (q.requirementsIn P) =
      q.gapsOf (q.requirementsIn P) := rfl

/-! ## Composition -/

/-- Requirements compose by conjunction: the gaps of two lists of requirements are the gaps
of each. -/
theorem gapsOf_append (rs₁ rs₂ : List Requirement) :
    q.gapsOf (rs₁ ++ rs₂) = q.gapsOf rs₁ ++ q.gapsOf rs₂ := by
  simp [gapsOf]

theorem gapsOf_append_eq_nil {rs₁ rs₂ : List Requirement} :
    q.gapsOf (rs₁ ++ rs₂) = [] ↔ q.gapsOf rs₁ = [] ∧ q.gapsOf rs₂ = [] := by
  rw [gapsOf_append, List.append_eq_nil_iff]

/-- In a well-formed policy every destination has a mandatory requirement. -/
theorem requirements_ne_nil {d : DestinationPolicy} (hw : P.wellFormed = true)
    (hd : d ∈ P.destinations) : d.requirements ≠ [] := by
  unfold Policy.wellFormed at hw
  simp only [Bool.and_eq_true, List.all_eq_true] at hw
  have := (hw.2 d hd).1.1.1.1
  simpa using this

/-- **No vacuous admission.** An eligible result was assessed against a nonempty list of
requirements, all of which it satisfies. -/
theorem requirementsIn_ne_nil_of_eligible (he : q.outcome P = .eligible) :
    q.requirementsIn P ≠ [] ∧ ∀ r ∈ q.requirementsIn P, Satisfied q r := by
  obtain ⟨hw, d, hd, hall⟩ := outcome_eligible_iff.mp he
  have hmem : d ∈ P.destinations := by
    have : d ∈ P.destinations.filter (fun d => decide (d.destination = q.destination)) := by
      rw [hd]; exact List.mem_singleton_self d
    exact (List.mem_filter.mp this).1
  rw [requirementsIn_of_selects hd]
  exact ⟨requirements_ne_nil hw.1 hmem, hall⟩

/-! ## Binding -/

/-- **Version binding.** An eligible result has no evidence about any of its requirements
that is bound to another result or revision, unverified or invalid, and every requirement is
met by evidence bound to this result and revision. -/
theorem fresh_of_eligible (he : q.outcome P = .eligible) (hr : r ∈ q.requirementsIn P) :
    Fresh q r ∧ ∃ e ∈ q.evidence, ValidSupport q r e ∧ Meets r e ∧ e.subject = q.result ∧
      e.revision = q.revision := by
  obtain ⟨hf, ⟨e, he', hs, hm⟩, _⟩ := (requirementsIn_ne_nil_of_eligible he).2 r hr
  exact ⟨hf, e, he', hs, hm, hs.1.2.1.1, hs.1.2.1.2.1⟩

/-- An approval is current exactly when the assessment is eligible and the record approves
it, bound to the same result, revision, destination, policy version and digest and evidence
snapshot, by an authorized actor. -/
theorem currentFor_iff {rec : AdmissionRecord} {a : Assessment} {auth : String → Bool} :
    rec.currentFor a auth = true ↔
      a.outcome = .eligible ∧ rec.decision = .approve ∧ rec.result = a.result ∧
        rec.revision = a.revision ∧ rec.destination = a.destination ∧
        rec.policyVersion = a.policy.version ∧ rec.policyDigest = a.policy.digest ∧ rec.evidenceSnapshot = a.evidenceSnapshot ∧
        auth rec.actor = true := by
  simp [AdmissionRecord.currentFor, and_assoc]

/-- An approval of another revision is stale. -/
theorem not_currentFor_of_revision {rec : AdmissionRecord} {a : Assessment}
    {auth : String → Bool} (h : rec.revision ≠ a.revision) : rec.currentFor a auth = false := by
  cases hc : rec.currentFor a auth
  · rfl
  · exact absurd (currentFor_iff.mp hc).2.2.2.1 h

/-- An approval under another policy, of another version or digest, is stale. -/
theorem not_currentFor_of_policy {rec : AdmissionRecord} {a : Assessment}
    {auth : String → Bool}
    (h : rec.policyVersion ≠ a.policy.version ∨ rec.policyDigest ≠ a.policy.digest) :
    rec.currentFor a auth = false := by
  cases hc : rec.currentFor a auth
  · rfl
  · have hp := (currentFor_iff.mp hc).2.2.2.2.2
    rcases h with h | h
    · exact absurd hp.1 h
    · exact absurd hp.2.1 h

/-- An approval of an assessment that is not eligible is never current. -/
theorem not_currentFor_of_not_eligible {rec : AdmissionRecord} {a : Assessment}
    {auth : String → Bool} (h : a.outcome ≠ .eligible) : rec.currentFor a auth = false := by
  cases hc : rec.currentFor a auth
  · rfl
  · exact absurd (currentFor_iff.mp hc).1 h

end Request

end Governance
