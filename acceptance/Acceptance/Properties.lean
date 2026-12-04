import Acceptance.Evaluate
import Acceptance.Spec

/-!
# What the decision means

The theorems of this module relate the evaluator (`Acceptance.evaluate`) to the
specification (`Acceptance.Spec`):

- soundness and completeness: `evaluate_eligible_iff`, the decision is eligible exactly when
  `Spec.Eligible` holds (class N or R, every applicable requirement met, revision binding);
- fail-closed: `not_eligible_of_not_met`, `not_eligible_of_status`, `not_eligible_of_count`,
  `not_eligible_of_class_unreadable`, `not_eligible_of_unknown_requirement`,
  `not_eligible_of_unknown_signal_name`, `applies_of_not_absent`;
- non-vacuity: `checked_of_eligible`;
- non-compensation: `not_eligible_setFact`, `not_eligible_of_class`;
- revision binding: `evaluate_names`, `currentFor_iff`, `not_currentFor_of_head_ne`,
  `not_currentFor_of_base_ne`, `not_currentFor_of_digest_ne`, `bound_of_eligible`;
- applicability from the class and the signals only: `applies_congr`, `applies_setFact`;
- every requirement is reported: `results_requirements`, `reported_of_not_met`.
-/

namespace Acceptance

open Spec

/-! ## Enumerations -/

theorem Req.mem_all (r : Req) : r ∈ Req.all := by cases r <;> simp [Req.all]

theorem Signal.exists_iff {p : Signal → Prop} :
    (∃ s, p s) ↔ p .proof ∨ p .codegen ∨ p .assurance ∨ p .performance ∨ p .hardware ∨
      p .testedClaim ∨ p .unitTheorems := by
  constructor
  · rintro ⟨s, h⟩; cases s <;> simp_all
  · rintro (h | h | h | h | h | h | h) <;> exact ⟨_, h⟩

theorem Req.exists_iff {p : Req → Prop} :
    (∃ r, p r) ↔ ∃ r ∈ Req.all, p r :=
  ⟨fun ⟨r, h⟩ => ⟨r, Req.mem_all r, h⟩, fun ⟨r, _, h⟩ => ⟨r, h⟩⟩

theorem Signal.id_inj {s t : Signal} (h : s.id = t.id) : s = t := by
  cases s <;> cases t <;> simp_all [Signal.id]

theorem Req.id_inj {r t : Req} (h : r.id = t.id) : r = t := by
  cases r <;> cases t <;> simp_all [Req.id]

theorem Cls.ofString?_eq_some {s : String} {c : Cls} : Cls.ofString? s = some c ↔ s = c.id := by
  unfold Cls.ofString?
  split <;> cases c <;> simp_all [Cls.id]

theorem Cls.ofString?_isSome {s : String} :
    (Cls.ofString? s).isSome ↔ s = "N" ∨ s = "R" ∨ s = "S" ∨ s = "X" := by
  unfold Cls.ofString?
  split <;> simp_all

/-! ## Reading the input -/

namespace Input

variable (i : Input)

theorem clsOf_eq {c : Cls} (hc : c ≠ .X) : i.clsOf = c ↔ i.cls = c.id := by
  unfold clsOf
  cases h : Cls.ofString? i.cls with
  | none =>
    simp only [Option.getD_none]
    constructor
    · intro e; exact absurd e.symm hc
    · intro e; rw [← Cls.ofString?_eq_some] at e; simp_all
  | some d =>
    simp only [Option.getD_some]
    rw [Cls.ofString?_eq_some] at h
    constructor
    · intro e; subst e; exact h
    · intro e; rw [h] at e; cases c <;> cases d <;> simp_all [Cls.id]

theorem clsOf_N : i.clsOf = .N ↔ i.cls = "N" := clsOf_eq i (by decide)
theorem clsOf_R : i.clsOf = .R ↔ i.cls = "R" := clsOf_eq i (by decide)

theorem fires_iff (s : Signal) : i.fires s = true ↔ ¬ Absent i s := by
  unfold fires signalOf Absent
  cases h : i.signals.filter (·.signal == s.id) with
  | nil => simp
  | cons x t =>
    cases t with
    | nil =>
      by_cases hp : x.value = "present"
      · simp [hp]
      · by_cases ha : x.value = "absent" <;> simp [hp, ha]
    | cons y u => simp

theorem factOf_met_iff (r : Req) : i.factOf r = .met ↔ Met i r := by
  unfold factOf Met
  by_cases hr : r = .cls
  · subst hr
    simp only [if_true, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    rw [← clsOf_N, ← clsOf_R]
    cases i.clsOf <;> simp
  · simp only [hr, if_false, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    unfold factsFor
    cases h : i.facts.filter (·.requirement == r.id) with
    | nil => simp
    | cons f t =>
      cases t with
      | nil =>
        by_cases hm : f.status = "met"
        · simp [hm]
        · by_cases hu : f.status = "unmet"
          · simp [hm, hu]
          · by_cases hk : f.status = "unknown" <;> simp [hm, hu, hk]
      | cons g u => simp

theorem applies_iff (r : Req) : applies i.clsOf i.fires r = true ↔ Applies i r := by
  unfold Applies
  by_cases hN : i.cls = "N"
  · have hc : i.clsOf = .N := (clsOf_N i).2 hN
    have hR : i.cls ≠ "R" := by rw [hN]; decide
    simp only [hc, hN, hR, true_and, false_and, or_false, ne_eq, not_true_eq_false, applies]
    rw [Signal.exists_iff]
    cases r <;> simp [appliesN, everyN, adds, fires_iff, or_assoc]
  · by_cases hR : i.cls = "R"
    · have hc : i.clsOf = .R := (clsOf_R i).2 hR
      simp only [hc, hR, hN, true_and, false_and, false_or, or_false, ne_eq,
        not_true_eq_false, not_false_eq_true, applies]
      cases r <;> simp [appliesR, everyR, fires_iff]
    · have h1 : i.clsOf ≠ .N := fun e => hN ((clsOf_N i).1 e)
      have h2 : i.clsOf ≠ .R := fun e => hR ((clsOf_R i).1 e)
      simp only [hN, hR, false_and, false_or, ne_eq, not_false_eq_true, and_self, iff_true]
      unfold applies
      split <;> simp_all

theorem results_all_iff :
    i.results.all (·.2.ok) = true ↔ ∀ r, Applies i r → Met i r := by
  unfold results
  simp only [List.all_map, List.all_eq_true, Function.comp]
  constructor
  · intro h r ha
    have := h r (Req.mem_all r)
    rw [(applies_iff i r).2 ha] at this
    rw [← factOf_met_iff]
    revert this
    cases i.factOf r <;> simp [Fact.toOutcome, Outcome.ok]
  · intro h r _
    by_cases ha : applies i.clsOf i.fires r = true
    · rw [if_pos ha]
      have := (factOf_met_iff i r).2 (h r ((applies_iff i r).1 ha))
      rw [this]; rfl
    · rw [if_neg ha]; rfl

theorem isCommit_iff (s : String) : isCommit s = true ↔ Commit s := by
  simp [isCommit, Commit, isHexLower, List.all_eq_true]

theorem suppliable_iff (name : String) : suppliable name = true ↔ ∃ r : Req, r ≠ .cls ∧ r.id = name := by
  unfold suppliable
  simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  exact ⟨fun ⟨r, _, h⟩ => ⟨r, h⟩, fun ⟨r, h⟩ => ⟨r, Req.mem_all r, h⟩⟩

theorem knownSignal_iff (name : String) : knownSignal name = true ↔ ∃ s : Signal, s.id = name := by
  unfold knownSignal
  simp only [List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨s, _, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨s, by cases s <;> simp [Signal.all], h⟩⟩

theorem ite_nil_iff {p : Prop} [Decidable p] {a : String} :
    (if p then ([] : List String) else [a]) = [] ↔ p := by
  split <;> simp_all

theorem structural_nil_iff :
    i.structural = [] ↔
      i.schema = factsSchema ∧ i.policyVersion = Acceptance.policyVersion ∧
      i.policyDigest = Acceptance.policyDigest ∧ Commit i.base ∧ Commit i.head ∧
      (i.cls = "N" ∨ i.cls = "R" ∨ i.cls = "S" ∨ i.cls = "X") ∧
      (∀ f ∈ i.facts, ∃ r : Req, r ≠ .cls ∧ r.id = f.requirement) ∧
      (∀ x ∈ i.signals, ∃ s : Signal, s.id = x.signal) := by
  unfold structural
  simp only [List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff, ite_nil_iff,
    beq_iff_eq, Bool.not_eq_true', Bool.not_eq_false, Cls.ofString?_isSome, isCommit_iff]
  simp only [Bool.not_eq_eq_eq_not, Bool.not_false, suppliable_iff, knownSignal_iff, and_assoc]

end Input

/-! ## Soundness and completeness -/

/-- (a) The decision is eligible exactly when the specification says so: a well-formed input of
class N or R whose every applicable requirement is met and whose revision binding holds. -/
theorem evaluate_eligible_iff (i : Input) : (evaluate i).eligible = true ↔ Eligible i := by
  simp only [evaluate, Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true, beq_iff_eq,
    Input.clsOf_N, Input.clsOf_R, Input.structural_nil_iff, Input.results_all_iff, Eligible,
    WellFormed, Bound]
  constructor
  · rintro ⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hc⟩, ha⟩
    have hrev : Applies i .revision := by
      unfold Applies; rcases hc with hc | hc <;> simp [hc, everyN, everyR]
    exact ⟨⟨h1, h2, h6, h7, h8⟩, hc, ha, h4, h5, h3, ha _ hrev⟩
  · rintro ⟨⟨h1, h2, h6, h7, h8⟩, hc, ha, h4, h5, h3, _⟩
    exact ⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hc⟩, ha⟩

/-! ## Fail-closed -/

/-- (b) An applicable requirement that is not met (unmet, unknown, missing, repeated, or with a
malformed status) makes the decision not eligible. -/
theorem not_eligible_of_not_met {i : Input} {r : Req} (ha : Applies i r) (hm : ¬ Met i r) :
    (evaluate i).eligible = false := by
  cases h : (evaluate i).eligible
  · rfl
  · exact absurd ((evaluate_eligible_iff i).1 h).2.2.1 (fun hall => hm (hall r ha))

/-- (b) If no supplied fact about an applicable requirement has the status `met` (whatever else
it says: `unmet`, `unknown`, another string, or no fact at all), the change is not eligible. -/
theorem not_eligible_of_status {i : Input} {r : Req} (hr : r ≠ .cls) (ha : Applies i r)
    (hs : ∀ f ∈ i.facts, f.requirement = r.id → f.status ≠ "met") :
    (evaluate i).eligible = false := by
  apply not_eligible_of_not_met ha
  rintro (⟨e, _⟩ | ⟨_, f, hf, hst⟩)
  · exact hr e
  · have hmem : f ∈ i.facts.filter (·.requirement == r.id) := by rw [hf]; simp
    simp only [List.mem_filter, beq_iff_eq] at hmem
    exact hs f hmem.1 hmem.2 hst

/-- (b) A missing or repeated fact about an applicable requirement makes the change not
eligible, whatever its status. -/
theorem not_eligible_of_count {i : Input} {r : Req} (ha : Applies i r)
    (hc : (i.facts.filter (·.requirement == r.id)).length ≠ 1) (hr : r ≠ .cls) :
    (evaluate i).eligible = false := by
  apply not_eligible_of_not_met ha
  rintro (⟨e, _⟩ | ⟨_, f, hf, _⟩)
  · exact hr e
  · rw [hf] at hc; exact hc rfl

/-- (b) A class string that names no class is never eligible. -/
theorem not_eligible_of_class_unreadable {i : Input} (h : Cls.ofString? i.cls = none) :
    (evaluate i).eligible = false := by
  cases he : (evaluate i).eligible
  · rfl
  · have := ((evaluate_eligible_iff i).1 he).1.2.2.1
    rw [← Cls.ofString?_isSome, h] at this
    simp at this

/-- (b) A fact that names no requirement that is supplied (a misspelt name, or A-class, which is
the class and not a fact) makes the input malformed and the change not eligible. -/
theorem not_eligible_of_unknown_requirement {i : Input} {f : RawFact} (hf : f ∈ i.facts)
    (hn : ∀ r : Req, r ≠ .cls → r.id ≠ f.requirement) : (evaluate i).eligible = false := by
  cases he : (evaluate i).eligible
  · rfl
  · obtain ⟨r, hr, e⟩ := ((evaluate_eligible_iff i).1 he).1.2.2.2.1 f hf
    exact absurd e (hn r hr)

/-- (b) A signal that names no signal makes the input malformed and the change not eligible. -/
theorem not_eligible_of_unknown_signal_name {i : Input} {x : RawSignal} (hx : x ∈ i.signals)
    (hn : ∀ s : Signal, s.id ≠ x.signal) : (evaluate i).eligible = false := by
  cases he : (evaluate i).eligible
  · rfl
  · obtain ⟨s, e⟩ := ((evaluate_eligible_iff i).1 he).1.2.2.2.2 x hx
    exact absurd e (hn s)

/-- (b) For class N, a signal that is not supplied once as `absent` (present, missing, repeated
or malformed) makes every requirement it adds apply: an unknown kind applies. -/
theorem applies_of_not_absent {i : Input} {s : Signal} {r : Req} (hN : i.cls = "N")
    (hs : ¬ Absent i s) (hr : r ∈ adds s) : Applies i r :=
  .inl ⟨hN, .inr ⟨s, hs, hr⟩⟩

/-! ## Non-vacuity -/

theorem everyR_sub {r : Req} (h : r ∈ everyR) : r ∈ everyN := by
  simp only [everyR, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [everyN]

/-- (c) An eligible decision is of class N or R (never X or S), and requirements were checked:
A-class, A-revision and A-checks are reported as met. -/
theorem checked_of_eligible {i : Input} (h : (evaluate i).eligible = true) :
    i.clsOf ≠ .X ∧ i.clsOf ≠ .S ∧ (evaluate i).cls ≠ .X ∧
      (.cls, .met) ∈ (evaluate i).results ∧ (.revision, .met) ∈ (evaluate i).results ∧
      (.checks, .met) ∈ (evaluate i).results := by
  have hs := (evaluate_eligible_iff i).1 h
  obtain ⟨_, hc, hall, _⟩ := hs
  have hcls : i.clsOf = .N ∨ i.clsOf = .R := by
    rcases hc with hc | hc
    · exact .inl ((Input.clsOf_N i).2 hc)
    · exact .inr ((Input.clsOf_R i).2 hc)
  have app : ∀ r ∈ everyR, Applies i r := by
    intro r hr
    rcases hc with hc | hc
    · exact .inl ⟨hc, .inl (everyR_sub hr)⟩
    · exact .inr (.inl ⟨hc, .inl hr⟩)
  have mem : ∀ r ∈ everyR, (r, Outcome.met) ∈ (evaluate i).results := by
    intro r hr
    have ha := (Input.applies_iff i r).2 (app r hr)
    have hm := (Input.factOf_met_iff i r).2 (hall r (app r hr))
    simp only [evaluate, Input.results, List.mem_map]
    exact ⟨r, Req.mem_all r, by rw [if_pos ha, hm]; rfl⟩
  refine ⟨?_, ?_, ?_, mem _ (by simp [everyR]), mem _ (by simp [everyR]),
    mem _ (by simp [everyR])⟩ <;> rcases hcls with e | e <;> simp [evaluate, e]

/-! ## Non-compensation -/

/-- The input with the facts about one requirement replaced by a single fact. -/
def Input.setFact (i : Input) (r : Req) (status reason : String) : Input :=
  { i with facts := i.facts.filter (·.requirement != r.id) ++ [⟨r.id, status, reason⟩] }

/-- (f) Applicability depends on the class and the signals only. The input has no field for
an author's label, so no label can enter it; what the signals are read from is the
collector's. -/
theorem applies_congr {i j : Input} (hc : i.cls = j.cls) (hs : i.signals = j.signals) (r : Req) :
    Applies i r ↔ Applies j r := by
  unfold Applies Absent; rw [hc, hs]

theorem applies_setFact (i : Input) (r t : Req) (st why : String) :
    Applies (i.setFact r st why) t ↔ Applies i t :=
  applies_congr rfl rfl t

/-- (d) Non-compensation: changing the fact of any applicable requirement other than A-class to
anything but `met` makes the decision not eligible, whatever every other fact says. -/
theorem not_eligible_setFact {i : Input} {r : Req} (hr : r ≠ .cls) (ha : Applies i r)
    {st : String} (hs : st ≠ "met") (why : String) :
    (evaluate (i.setFact r st why)).eligible = false := by
  apply not_eligible_of_status hr ((applies_setFact i r r st why).2 ha)
  intro f hf e
  simp only [Input.setFact, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq,
    List.mem_singleton] at hf
  rcases hf with ⟨_, h⟩ | h
  · exact absurd e h
  · subst h; exact hs

/-- (d) A-class is not compensated either: a class other than N and R is never eligible. -/
theorem not_eligible_of_class {i : Input} (h : i.cls ≠ "N" ∧ i.cls ≠ "R") :
    (evaluate i).eligible = false := by
  cases he : (evaluate i).eligible
  · rfl
  · rcases ((evaluate_eligible_iff i).1 he).2.1 with e | e
    · exact absurd e h.1
    · exact absurd e h.2

/-! ## Revision binding -/

/-- (e) The decision names the base, the head, the policy version and the policy digest that it
was computed for. -/
theorem evaluate_names (i : Input) :
    (evaluate i).base = i.base ∧ (evaluate i).head = i.head ∧
      (evaluate i).policyDigest = i.policyDigest ∧
      (evaluate i).policyVersion = i.policyVersion :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- (e) An eligible decision is for full commit names, under this evaluator's policy version
and digest, with A-revision met. -/
theorem bound_of_eligible {i : Input} (h : (evaluate i).eligible = true) :
    Commit (evaluate i).base ∧ Commit (evaluate i).head ∧
      (evaluate i).policyDigest = Acceptance.policyDigest ∧
      (evaluate i).policyVersion = Acceptance.policyVersion ∧ Met i .revision := by
  obtain ⟨⟨_, hv, _⟩, _, _, hb, hh, hd, hm⟩ := (evaluate_eligible_iff i).1 h
  exact ⟨hb, hh, hd, hv, hm⟩

/-- (e) A decision is current for a base, a head and a policy digest exactly when it is
eligible and was computed for those three. -/
theorem currentFor_iff (i : Input) (b h g : String) :
    (evaluate i).currentFor b h g = true ↔
      Eligible i ∧ i.base = b ∧ i.head = h ∧ i.policyDigest = g := by
  simp only [Decision.currentFor, Bool.and_eq_true, beq_iff_eq, evaluate_eligible_iff,
    and_assoc]
  rfl

/-- (e) A decision for one head is not a decision for another. -/
theorem not_currentFor_of_head_ne (i : Input) {b h g : String} (hne : h ≠ i.head) :
    (evaluate i).currentFor b h g = false := by
  cases e : (evaluate i).currentFor b h g
  · rfl
  · exact absurd ((currentFor_iff i b h g).1 e).2.2.1.symm hne

/-- (e) A decision for one base is not a decision for another (a stale base). -/
theorem not_currentFor_of_base_ne (i : Input) {b h g : String} (hne : b ≠ i.base) :
    (evaluate i).currentFor b h g = false := by
  cases e : (evaluate i).currentFor b h g
  · rfl
  · exact absurd ((currentFor_iff i b h g).1 e).2.1.symm hne

/-- (e) A decision under one policy digest is not a decision under another. -/
theorem not_currentFor_of_digest_ne (i : Input) {b h g : String} (hne : g ≠ i.policyDigest) :
    (evaluate i).currentFor b h g = false := by
  cases e : (evaluate i).currentFor b h g
  · rfl
  · exact absurd ((currentFor_iff i b h g).1 e).2.2.2.symm hne

/-! ## Every requirement is reported -/

/-- Every requirement of the policy is reported, once, in its order, whatever the input: the
evaluation has no early exit. -/
theorem results_requirements (i : Input) : (evaluate i).results.map (·.1) = Req.all := by
  simp [evaluate, Input.results, List.map_map, Function.comp_def]

/-- An applicable requirement that is not met is reported with an outcome that is neither met
nor not applicable: no gap is hidden by another. -/
theorem reported_of_not_met {i : Input} {r : Req} (ha : Applies i r) (hm : ¬ Met i r) :
    ∃ o, (r, o) ∈ (evaluate i).results ∧ o.ok = false := by
  refine ⟨(i.factOf r).toOutcome, ?_, ?_⟩
  · simp only [evaluate, Input.results, List.mem_map]
    exact ⟨r, Req.mem_all r, by rw [if_pos ((Input.applies_iff i r).2 ha)]⟩
  · have : i.factOf r ≠ .met := fun e => hm ((Input.factOf_met_iff i r).1 e)
    revert this; cases i.factOf r <;> simp [Fact.toOutcome, Outcome.ok]

/-! ## Non-vacuity: an eligible document exists -/

/-- A concrete facts document of class N: every requirement that a collector supplies is met
and every kind is absent, for made-up commits and the policy digest compiled in. -/
def witness : Input where
  schema := factsSchema
  policyVersion := policyVersion
  policyDigest := policyDigest
  base := "0123456789abcdef0123456789abcdef01234567"
  head := "89abcdef0123456789abcdef0123456789abcdef"
  cls := "N"
  signals := Signal.all.map fun s => ⟨s.id, "absent", "witness"⟩
  facts := (Req.all.filter (· != .cls)).map fun r => ⟨r.id, "met", "witness"⟩

/-- The decision is eligible for `witness`, so `Eligible` is satisfiable and the theorems of
the form "not eligible unless ..." are not vacuous. -/
theorem evaluate_witness_eligible : (evaluate witness).eligible = true := by decide

end Acceptance
