import Evidentc.Realization.Select

/-!
# Every check on every candidate, beside the record of the selection

`selectWith` (`Evidentc.Realization.Select`) records, for an excluded candidate, the reasons
of the first step that excludes it, and not those of later steps. This module computes, for
every candidate, the status of every check that can be evaluated on it, and returns it beside
the record. It does not select: the decision is `selectWith`'s, and is not computed again.

* `Selection.CheckItem`, what is checked: that the candidate lists each metric once
  (`distinctValues`), a hard constraint of the quality requirement (`bound b`), a requirement
  of the assurance profile as it is asked of the candidate (`requirement r`, with `r` after
  `Selection.retarget`), and the verdict of `Assurance.check` on the whole profile
  (`assurance`);
* `Selection.CheckStatus`, the outcome of one check, one of exactly five:
  1. `conforms`;
  2. `nonconforming reasons`, the check is decided against the candidate;
  3. `undecidable reasons`, the information or the evidence to decide it is lacking;
  4. `blocked prerequisite`, the check is not evaluated because the check `prerequisite`
     failed;
  5. `notApplicable`.
  The reasons are `Selection.Exclusion`s, the type of the record's reasons;
* `Selection.Check`, an item with its status; `Selection.Diagnosis`, the name of a candidate
  with its checks;
* `Selection.Candidate.checks p q c`, the checks of one candidate, `diagnose p q ks`, the
  diagnostics of every candidate, and `selectWithDiagnostics p q ks`, the pair of the record
  and the diagnostics.

## The statuses, check by check

* `distinctValues`: `conforms` when no metric is listed twice, otherwise `nonconforming` with
  the reasons `ambiguousValue m` of step 0 (`ambiguities`).
* `bound b`, for each hard constraint in the order of the requirement: `blocked
  distinctValues` when the candidate lists the metric of `b` twice, since its value would
  depend on the order of the entries; otherwise `undecidable [missing m]` when it has no value
  for the metric, `conforms` when its value is within the bound, and `nonconforming
  [violates b v]` otherwise. A bound on a metric that is listed once is evaluated also when
  another metric is listed twice: it does not depend on that one.
* `requirement r`, for each requirement of the profile in its order, as it is asked of the
  candidate: `conforms` exactly when `Assurance.Requirement.holds` (the requirement is
  satisfied by the candidate's claims, `Assurance.Requirement.Satisfied`);
  `nonconforming [unmetAssurance [r]]` when it is not and a claim of the candidate refutes it
  (`Assurance.Requirement.refutes`: read by `r`, refuted, over a range not provably elsewhere)
  and `r` does not ask for `refuted`; `undecidable [unmetAssurance [r]]` in every other
  unmet case. That covers no claim about the subject, a claim below the level asked, a claim
  that carries an assumption, a claim over a range that does not cover the asked one, two
  claims over one range that disagree, and a range that is not well-formed: in each of them
  the evidence does not decide that the candidate does not have the property, only that it is
  not shown at the level asked.
* `assurance`: `notApplicable` for the empty profile, which asks nothing; otherwise
  `conforms` when `Assurance.check` gives `met`, and for `unmet failing`, `nonconforming
  [unmetAssurance failing]` when one of the failing requirements is refuted as above, and
  `undecidable [unmetAssurance failing]` otherwise. This item carries the reason of step 2 of
  the record; the items `requirement r` say the same requirement by requirement.

Every item is evaluated on every candidate, whatever the earlier items gave: the only
dependency between items is that of a bound on `distinctValues`, and it is the only source of
`blocked`. Nothing is evaluated on the objectives: a missing value for an objective is not a
reason to exclude, and is stated by the decision `undetermined` of the record.

## What is proved

* **The diagnostics do not change the decision.** `selectWithDiagnostics_fst`: the record is
  `selectWith p q ks`, for all inputs. The diagnostics are a separate function
  (`diagnose`), which `selectWith` does not call.
* **Consistency with the exclusions.** `Selection.Candidate.flagged_iff`: some check of a
  candidate is `nonconforming` or `undecidable` exactly when `exclusions q (c.facts p) ≠ []`,
  that is, when the candidate has a reason to exclude it. For distinct names and subjects,
  `selectWithDiagnostics_excluded_iff`: a candidate is listed in the record's exclusions
  exactly when one of its checks is flagged. `Selection.Candidate.exclusion_matched`: each
  reason of the record has a check of the matching item with the matching status
  (`Selection.Matches`: `ambiguousValue` with `distinctValues` `nonconforming`, `violates b v`
  with `bound b` `nonconforming`, `missing m` with a `bound` on `m` `undecidable`, and
  `unmetAssurance f` with `assurance` `nonconforming` or `undecidable`), and
  `Selection.Candidate.requirement_flagged_of_unmet` gives, for each requirement of `f`, the
  check `requirement r` flagged.
* **A failed prerequisite gives `blocked`.** `boundStatus_of_ambiguous`: a bound on a metric
  listed twice is `blocked distinctValues`, never `conforms` nor `nonconforming`;
  `Selection.Candidate.blocked_prerequisite`: every `blocked` check names an item of the same
  candidate that is flagged.
* **Nothing unevaluated conforms.** `boundStatus_conforms` (a value is present and within the
  bound), `requirementStatus_conforms_iff` (the requirement is satisfied),
  `assuranceStatus_conforms` (the profile is not empty and the verdict is `met`); and a
  `nonconforming` status needs a value outside the bound, a repeated metric or an applicable
  refutation (`valuesStatus_flagged`, `boundStatus_nonconforming`,
  `requirementStatus_nonconforming`).
* **Order.** The checks of a candidate are a function of the candidate, the profile and the
  requirement only (`Selection.Candidate.checks`, by its type), so they do not depend on the
  other candidates or on their order: `mem_diagnose` states that each entry is
  `⟨c.name, c.checks p q⟩` for a candidate of the list, and `diagnose_perm` that a permutation
  of the candidates permutes the diagnostics. The checks do not depend on the order of the
  claims of a candidate either (`Selection.Candidate.checks_claims_perm`).
* **Cost.** Each candidate has exactly `q.hard.length + p.length + 2` checks
  (`Selection.Candidate.checks_length`), and the diagnostics have one entry for each candidate
  (`diagnose_length`), so `ks.length * (q.hard.length + p.length + 2)` checks in all
  (`diagnose_count`). Each requirement check calls `Assurance.Requirement.holds` once, and
  the `assurance` item calls `Assurance.check` once more on the whole profile.

**What depends on order.** The list of diagnostics is in the order in which the candidates
are given, unlike the record, whose lists are in the order of the names: reordering the
candidates reorders the diagnostics (`diagnose_perm`) and changes no entry. Within one
candidate, the checks are in the order of the requirement's hard constraints and of the
profile's requirements, which are inputs, not the order of the candidates.

**Determinism.** Every function here is a total pure function of its arguments, with no state
and no effect: the same inputs give the same diagnostics. This is by construction, and is not
a separate theorem.

## What is not covered

* The conditions on the whole list of candidates, distinct names and distinct subjects, are
  not checks of a candidate: they depend on the other candidates. When they fail, the record's
  decision is `duplicateNames` or `duplicateSubjects`, the record excludes no candidate, and
  the diagnostics still state every check of every candidate. The equivalence with the
  record's exclusions is therefore stated for distinct names and subjects only; the
  equivalence with `exclusions` (`flagged_iff`) holds for every input.
* The line between `nonconforming` and `undecidable` for an assurance requirement is the
  one above (an applicable refutation, or not). It is a definition of this module, not a
  theorem of the assurance model, and no finer cause of an `undecidable` requirement (which
  of the cases listed) is recorded.
* `notApplicable` is given only to the item `assurance` under the empty profile.
* No relaxation of the requirement and no alternative candidate is proposed.
-/

namespace Evidentc.Realization

open Evident.Computation Evident.Verification
open Evident.Computation.Quality (Metric Bound)

namespace Selection

/-- What one check is about. -/
inductive CheckItem where
  /-- The candidate lists each metric once. -/
  | distinctValues
  /-- The hard constraint `b` of the quality requirement. -/
  | bound (b : Bound)
  /-- The requirement `r` of the assurance profile, as it is asked of the candidate. -/
  | requirement (r : Assurance.Requirement)
  /-- The verdict of `Assurance.check` on the whole profile, as it is asked of the
  candidate. -/
  | assurance
  deriving DecidableEq, Repr

/-- The outcome of one check: exactly one of five. -/
inductive CheckStatus where
  /-- The check is evaluated and passes. -/
  | conforms
  /-- The check is evaluated and decided against the candidate. -/
  | nonconforming (reasons : List Exclusion)
  /-- The check cannot be decided for lack of information or evidence. -/
  | undecidable (reasons : List Exclusion)
  /-- The check is not evaluated because the check `prerequisite` failed. -/
  | blocked (prerequisite : CheckItem)
  /-- The check does not apply. -/
  | notApplicable
  deriving DecidableEq, Repr

/-- The statuses that give a reason to exclude: `nonconforming` and `undecidable`. -/
def CheckStatus.flagged : CheckStatus → Bool
  | .nonconforming _ => true
  | .undecidable _ => true
  | _ => false

/-- One check: what is checked, and its status. -/
structure Check where
  item : CheckItem
  status : CheckStatus
  deriving DecidableEq, Repr

/-- The checks of one candidate, with its name. -/
structure Diagnosis where
  name : String
  checks : List Check
  deriving DecidableEq, Repr

/-- The reason `e` of the record and the check `k` say the same thing. -/
def Matches (e : Exclusion) (k : Check) : Prop :=
  match e with
  | .ambiguousValue _ =>
    k.item = .distinctValues ∧ ∃ rs, k.status = .nonconforming rs ∧ e ∈ rs
  | .violates b _ => k.item = .bound b ∧ k.status = .nonconforming [e]
  | .missing m => ∃ b : Bound, b.metric = m ∧ k.item = .bound b ∧ k.status = .undecidable [e]
  | .unmetAssurance _ =>
    k.item = .assurance ∧ (k.status = .nonconforming [e] ∨ k.status = .undecidable [e])

end Selection

open Selection (Facts Candidate Exclusion Record CheckItem CheckStatus Check Diagnosis)

/-- The status of `distinctValues`. -/
def valuesStatus (f : Facts) : CheckStatus :=
  match ambiguities f with
  | [] => .conforms
  | reasons => .nonconforming reasons

/-- The status of the hard constraint `b`. -/
def boundStatus (f : Facts) (b : Bound) : CheckStatus :=
  if (f.values.map (·.1)).count b.metric > 1 then .blocked .distinctValues
  else
    match f.value? b.metric with
    | none => .undecidable [.missing b.metric]
    | some v => if b.admits v then .conforms else .nonconforming [.violates b v]

/-- A claim of `claims` refutes `r` (`Assurance.Requirement.refutes`), and `r` does not ask for
`refuted`. -/
def refutedFor (claims : List Assurance.Claim) (r : Assurance.Requirement) : Bool :=
  r.required != .refuted && claims.any r.refutes

/-- The status of the requirement `r`, as it is asked, on the claims `claims`. -/
def requirementStatus (claims : List Assurance.Claim) (r : Assurance.Requirement) :
    CheckStatus :=
  if Assurance.Requirement.holds claims r then .conforms
  else if refutedFor claims r then .nonconforming [.unmetAssurance [r]]
  else .undecidable [.unmetAssurance [r]]

/-- The status of the item `assurance`: the verdict of `Assurance.check` on the profile `p` as
it is asked of the candidate. -/
def assuranceStatus (p : Assurance.Profile) (c : Candidate) : CheckStatus :=
  if p.isEmpty then .notApplicable
  else
    match Assurance.check c.claims (c.profile p) with
    | .met => .conforms
    | .unmet failing =>
      if failing.any (refutedFor c.claims) then .nonconforming [.unmetAssurance failing]
      else .undecidable [.unmetAssurance failing]

/-- **The checks of one candidate** under the profile `p` and the requirement `q`:
`distinctValues`, each hard constraint, each requirement of the profile as it is asked of the
candidate, and `assurance`. -/
def Selection.Candidate.checks (p : Assurance.Profile) (q : Quality.Requirement)
    (c : Candidate) : List Check :=
  ⟨.distinctValues, valuesStatus (c.facts p)⟩ ::
    ((q.hard.map fun b => ⟨.bound b, boundStatus (c.facts p) b⟩) ++
      ((c.profile p).map fun r => ⟨.requirement r, requirementStatus c.claims r⟩) ++
      [⟨.assurance, assuranceStatus p c⟩])

/-- **The diagnostics**: the checks of every candidate, in the order the candidates are
given. -/
def diagnose (p : Assurance.Profile) (q : Quality.Requirement) (ks : List Candidate) :
    List Diagnosis :=
  ks.map fun c => ⟨c.name, c.checks p q⟩

/-- **The selection with its diagnostics**: the record of `selectWith`, and the diagnostics,
computed apart. -/
def selectWithDiagnostics (p : Assurance.Profile) (q : Quality.Requirement)
    (ks : List Candidate) : Record × List Diagnosis :=
  (selectWith p q ks, diagnose p q ks)

/-! ## Theorems -/

variable {p : Assurance.Profile} {q : Quality.Requirement} {ks ks' : List Candidate}

/-- **The diagnostics do not change the decision.** The record is that of `selectWith`. -/
theorem selectWithDiagnostics_fst (p : Assurance.Profile) (q : Quality.Requirement)
    (ks : List Candidate) : (selectWithDiagnostics p q ks).1 = selectWith p q ks := rfl

/-- The diagnostics are those of `diagnose`. -/
theorem selectWithDiagnostics_snd (p : Assurance.Profile) (q : Quality.Requirement)
    (ks : List Candidate) : (selectWithDiagnostics p q ks).2 = diagnose p q ks := rfl

/-! ### The statuses one by one -/

/-- An element listed twice is in `repeated`. -/
private theorem repeated_ne_nil {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α}
    (h : l.count a > 1) : repeated l ≠ [] := by
  have ha : a ∈ l := List.count_pos_iff.1 (by omega)
  have hf : a ∈ l.filter fun x => l.count x > 1 := List.mem_filter.2 ⟨ha, by simpa using h⟩
  intro hr
  unfold repeated at hr
  have := List.mem_eraseDups.2 hf
  rw [hr] at this
  cases this

/-- A metric listed twice makes the candidate ambiguous. -/
theorem ambiguities_ne_nil_of_count {f : Facts} {m : Metric}
    (h : (f.values.map (·.1)).count m > 1) : ambiguities f ≠ [] := by
  unfold ambiguities
  intro he
  exact repeated_ne_nil h (List.map_eq_nil_iff.1 he)

theorem valuesStatus_flagged {f : Facts} :
    (valuesStatus f).flagged = true ↔ ambiguities f ≠ [] := by
  unfold valuesStatus
  cases h : ambiguities f <;> simp [CheckStatus.flagged]

/-- **A failed prerequisite gives `blocked`.** A bound on a metric that the candidate lists
twice is not evaluated: it is neither `conforms` nor `nonconforming`. -/
theorem boundStatus_of_ambiguous {f : Facts} {b : Bound}
    (h : (f.values.map (·.1)).count b.metric > 1) :
    boundStatus f b = .blocked .distinctValues := by
  simp only [boundStatus, h, ↓reduceIte]

/-- A bound is `conforms` only when the value is present and within the bound. -/
theorem boundStatus_conforms {f : Facts} {b : Bound} (h : boundStatus f b = .conforms) :
    f.Meets b := by
  unfold boundStatus at h
  split at h
  · cases h
  · cases hv : f.value? b.metric with
    | none => simp [hv] at h
    | some v =>
      simp only [hv] at h
      split at h
      · exact ⟨v, hv, ‹_›⟩
      · cases h

/-- A bound is `nonconforming` only with a value that is present and outside the bound. -/
theorem boundStatus_nonconforming {f : Facts} {b : Bound} {rs : List Exclusion}
    (h : boundStatus f b = .nonconforming rs) :
    ∃ v, f.value? b.metric = some v ∧ b.admits v = false ∧ rs = [.violates b v] := by
  unfold boundStatus at h
  split at h
  · cases h
  · cases hv : f.value? b.metric with
    | none => simp [hv] at h
    | some v =>
      simp only [hv] at h
      split at h
      · cases h
      · cases h
        exact ⟨v, rfl, Bool.eq_false_iff.2 ‹_›, rfl⟩

/-- For a metric listed at most once, a bound is flagged exactly when the candidate does not
meet it. -/
theorem boundStatus_flagged {f : Facts} {b : Bound}
    (hc : ¬ (f.values.map (·.1)).count b.metric > 1) :
    (boundStatus f b).flagged = true ↔ ¬ f.Meets b := by
  unfold boundStatus Facts.Meets
  simp only [hc, ↓reduceIte]
  cases hv : f.value? b.metric with
  | none => simp [CheckStatus.flagged]
  | some v => by_cases ha : b.admits v <;> simp [ha, CheckStatus.flagged]

/-- A requirement is `conforms` exactly when the claims satisfy it. -/
theorem requirementStatus_conforms_iff {claims : List Assurance.Claim}
    {r : Assurance.Requirement} :
    requirementStatus claims r = .conforms ↔ r.Satisfied claims := by
  rw [← Assurance.Requirement.holds_iff]
  unfold requirementStatus
  cases Assurance.Requirement.holds claims r <;> cases refutedFor claims r <;> simp

/-- A requirement is `nonconforming` only when it is not satisfied and a claim refutes it. -/
theorem requirementStatus_nonconforming {claims : List Assurance.Claim}
    {r : Assurance.Requirement} {rs : List Exclusion}
    (h : requirementStatus claims r = .nonconforming rs) :
    ¬ r.Satisfied claims ∧ r.required ≠ .refuted ∧ ∃ k ∈ claims, r.Refutes k := by
  unfold requirementStatus at h
  split at h
  · cases h
  · next hh =>
    split at h
    · next hr =>
      simp only [refutedFor, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true] at hr
      obtain ⟨hne, k, hk, hkr⟩ := hr
      exact ⟨fun hs => hh ((Assurance.Requirement.holds_iff _ _).2 hs), hne, k, hk,
        (Assurance.Requirement.refutes_iff r k).1 hkr⟩
    · cases h

theorem requirementStatus_flagged {claims : List Assurance.Claim} {r : Assurance.Requirement} :
    (requirementStatus claims r).flagged = true ↔ ¬ r.Satisfied claims := by
  rw [← Assurance.Requirement.holds_iff]
  unfold requirementStatus
  cases Assurance.Requirement.holds claims r <;> cases refutedFor claims r <;>
    simp [CheckStatus.flagged]

/-- The empty profile is met by every list of claims. -/
private theorem check_nil (claims : List Assurance.Claim) : Assurance.check claims [] = .met :=
  Assurance.check_met_iff.2 fun _ h => by cases h

/-- `assurance` is `conforms` only when the profile is not empty and its verdict is `met`. -/
theorem assuranceStatus_conforms {c : Candidate} (h : assuranceStatus p c = .conforms) :
    p ≠ [] ∧ Assurance.check c.claims (c.profile p) = .met := by
  unfold assuranceStatus at h
  split at h
  · cases h
  · next hp =>
    refine ⟨fun he => hp (by simp [he]), ?_⟩
    split at h
    · assumption
    · split at h <;> cases h

theorem assuranceStatus_flagged {c : Candidate} :
    (assuranceStatus p c).flagged = true ↔ Assurance.check c.claims (c.profile p) ≠ .met := by
  unfold assuranceStatus
  split
  · next hp =>
    have : p = [] := by simpa using hp
    subst this
    simp [CheckStatus.flagged, Candidate.profile, check_nil]
  · split
    · next hm => simp [CheckStatus.flagged, hm]
    · next hm => split <;> simp [CheckStatus.flagged, hm]

/-! ### The checks and the reasons to exclude -/

/-- No reason to exclude exactly when no step gives one. -/
theorem exclusions_eq_nil_iff {f : Facts} :
    exclusions q f = [] ↔
      ambiguities f = [] ∧ hardExclusions q f = [] ∧ f.assurance = .met := by
  cases ha : ambiguities f <;> cases hh : hardExclusions q f <;>
    simp [exclusions, ha, hh, assuranceExclusions_eq_nil_iff]

/-- Step 1 gives no reason exactly when the candidate meets every hard constraint. -/
theorem hardExclusions_eq_nil_iff {f : Facts} :
    hardExclusions q f = [] ↔ ∀ b ∈ q.hard, f.Meets b := by
  unfold hardExclusions
  rw [List.filterMap_eq_nil_iff]
  refine forall_congr' fun b => forall_congr' fun _ => ?_
  unfold Facts.Meets
  cases hv : f.value? b.metric with
  | none => simp
  | some v => by_cases ha : b.admits v <;> simp [ha]

/-- The members of the checks of a candidate. -/
theorem Selection.Candidate.mem_checks {c : Candidate} {k : Check} :
    k ∈ c.checks p q ↔
      k = ⟨.distinctValues, valuesStatus (c.facts p)⟩ ∨
      (∃ b ∈ q.hard, k = ⟨.bound b, boundStatus (c.facts p) b⟩) ∨
      (∃ r ∈ c.profile p, k = ⟨.requirement r, requirementStatus c.claims r⟩) ∨
      k = ⟨.assurance, assuranceStatus p c⟩ := by
  simp only [Selection.Candidate.checks, List.mem_cons, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false]
  constructor
  · rintro (h | (⟨b, hb, rfl⟩ | ⟨r, hr, rfl⟩) | h)
    · exact .inl h
    · exact .inr (.inl ⟨b, hb, rfl⟩)
    · exact .inr (.inr (.inl ⟨r, hr, rfl⟩))
    · exact .inr (.inr (.inr h))
  · rintro (h | ⟨b, hb, rfl⟩ | ⟨r, hr, rfl⟩ | h)
    · exact .inl h
    · exact .inr (.inl (.inl ⟨b, hb, rfl⟩))
    · exact .inr (.inl (.inr ⟨r, hr, rfl⟩))
    · exact .inr (.inr h)

/-- A requirement asked of the candidate that its claims do not satisfy makes the verdict
`unmet`. -/
private theorem check_ne_met_of_mem {c : Candidate} {r : Assurance.Requirement}
    (hr : r ∈ c.profile p) (hs : ¬ r.Satisfied c.claims) :
    Assurance.check c.claims (c.profile p) ≠ .met :=
  fun hm => hs (Assurance.check_met_iff.1 hm r hr)

/-- **Consistency with the exclusions.** Some check of a candidate is `nonconforming` or
`undecidable` exactly when the candidate has a reason to exclude it. -/
theorem Selection.Candidate.flagged_iff {c : Candidate} :
    (∃ k ∈ c.checks p q, k.status.flagged = true) ↔ exclusions q (c.facts p) ≠ [] := by
  rw [Ne, exclusions_eq_nil_iff, hardExclusions_eq_nil_iff]
  constructor
  · rintro ⟨k, hk, hf⟩ ⟨ha, hh, hm⟩
    rcases Selection.Candidate.mem_checks.1 hk with rfl | ⟨b, hb, rfl⟩ | ⟨r, hr, rfl⟩ | rfl
    · exact valuesStatus_flagged.1 hf ha
    · by_cases hc : ((c.facts p).values.map (·.1)).count b.metric > 1
      · rw [boundStatus_of_ambiguous hc] at hf
        cases hf
      · exact (boundStatus_flagged hc).1 hf (hh b hb)
    · exact check_ne_met_of_mem hr (requirementStatus_flagged.1 hf) hm
    · exact assuranceStatus_flagged.1 hf hm
  · intro h
    by_cases ha : ambiguities (c.facts p) = []
    · by_cases hh : ∀ b ∈ q.hard, (c.facts p).Meets b
      · have hm : Assurance.check c.claims (c.profile p) ≠ .met := fun hm => h ⟨ha, hh, hm⟩
        exact ⟨_, Selection.Candidate.mem_checks.2 (.inr (.inr (.inr rfl))),
          assuranceStatus_flagged.2 hm⟩
      · obtain ⟨b, hbx⟩ := Classical.not_forall.1 hh
        obtain ⟨hb, hnm⟩ := Classical.not_imp.1 hbx
        have hc : ¬ ((c.facts p).values.map (·.1)).count b.metric > 1 :=
          fun hc => ambiguities_ne_nil_of_count hc ha
        exact ⟨_, Selection.Candidate.mem_checks.2 (.inr (.inl ⟨b, hb, rfl⟩)),
          (boundStatus_flagged hc).2 hnm⟩
    · exact ⟨_, Selection.Candidate.mem_checks.2 (.inl rfl), valuesStatus_flagged.2 ha⟩

/-- **Consistency with the record.** For distinct names and subjects, a candidate is listed
in the exclusions of the record exactly when one of its checks is `nonconforming` or
`undecidable`. -/
theorem selectWithDiagnostics_excluded_iff (hn : (ks.map (·.name)).Nodup)
    (hs : (ks.map (·.subject)).Nodup) {c : Candidate} (hc : c ∈ ks) :
    (∃ rs, (c.name, rs) ∈ (selectWithDiagnostics p q ks).1.excluded) ↔
      ∃ k ∈ c.checks p q, k.status.flagged = true := by
  rw [Selection.Candidate.flagged_iff, selectWithDiagnostics_fst]
  constructor
  · rintro ⟨rs, h⟩
    obtain ⟨c', hc', he, hne⟩ := (selectWith_excluded hn hs).1 h
    have hname : c.name = c'.name := congrArg Prod.fst he
    rw [eq_of_map_nodup hn hc hc' hname]
    exact hne
  · intro h
    exact ⟨_, (selectWith_excluded hn hs).2 ⟨c, hc, rfl, h⟩⟩

/-- The reasons of the record, and the step that gives them. -/
private theorem mem_exclusions {f : Facts} {e : Exclusion} (h : e ∈ exclusions q f) :
    e ∈ ambiguities f ∨ (ambiguities f = [] ∧ e ∈ hardExclusions q f) ∨
      (ambiguities f = [] ∧ hardExclusions q f = [] ∧ e ∈ assuranceExclusions f) := by
  cases ha : ambiguities f with
  | cons a as => simp only [exclusions, ha] at h; exact .inl (ha ▸ h)
  | nil =>
    cases hh : hardExclusions q f with
    | cons x xs => simp only [exclusions, ha, hh] at h; exact .inr (.inl ⟨rfl, hh ▸ h⟩)
    | nil => simp only [exclusions, ha, hh] at h; exact .inr (.inr ⟨rfl, rfl, h⟩)

/-- **Each reason of the record has its check.** Every reason to exclude a candidate is stated
by a check of the candidate, of the matching item and with the matching status
(`Selection.Matches`). -/
theorem Selection.Candidate.exclusion_matched {c : Candidate} {e : Exclusion}
    (he : e ∈ exclusions q (c.facts p)) : ∃ k ∈ c.checks p q, Selection.Matches e k := by
  rcases mem_exclusions he with h | ⟨ha, h⟩ | ⟨ha, hh, h⟩
  · have hne : ambiguities (c.facts p) ≠ [] := List.ne_nil_of_mem h
    refine ⟨_, Selection.Candidate.mem_checks.2 (.inl rfl), ?_⟩
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 (show e ∈ ambiguities (c.facts p) from h)
    refine ⟨rfl, ambiguities (c.facts p), ?_, h⟩
    unfold valuesStatus
    split
    · contradiction
    · rfl
  · unfold hardExclusions at h
    obtain ⟨b, hb, hx⟩ := List.mem_filterMap.1 h
    have hc : ¬ ((c.facts p).values.map (·.1)).count b.metric > 1 :=
      fun hc => ambiguities_ne_nil_of_count hc ha
    refine ⟨_, Selection.Candidate.mem_checks.2 (.inr (.inl ⟨b, hb, rfl⟩)), ?_⟩
    unfold boundStatus
    simp only [hc, ↓reduceIte]
    cases hv : (c.facts p).value? b.metric with
    | none =>
      simp only [hv, Option.some.injEq] at hx
      subst hx
      exact ⟨b, rfl, rfl, rfl⟩
    | some v =>
      simp only [hv] at hx
      split at hx
      · cases hx
      · next hadm =>
        cases hx
        simp [Selection.Matches, hadm]
  · unfold assuranceExclusions at h
    split at h
    · cases h
    · next failing hm =>
      rw [List.mem_singleton] at h
      subst h
      refine ⟨_, Selection.Candidate.mem_checks.2 (.inr (.inr (.inr rfl))), rfl, ?_⟩
      have hm : Assurance.check c.claims (c.profile p) = .unmet failing := hm
      have hp : p.isEmpty = false := by
        cases p with
        | nil => simp [Candidate.profile, check_nil] at hm
        | cons _ _ => rfl
      simp only [assuranceStatus, hp, hm, Bool.false_eq_true, ↓reduceIte]
      split
      · exact .inl rfl
      · exact .inr rfl

/-- **Each failing requirement has its check.** When the verdict is `unmet failing`, every
requirement of `failing` has its check `requirement r`, `nonconforming` or `undecidable`. -/
theorem Selection.Candidate.requirement_flagged_of_unmet {c : Candidate}
    {failing : List Assurance.Requirement}
    (hm : Assurance.check c.claims (c.profile p) = .unmet failing) :
    ∀ r ∈ failing, ∃ k ∈ c.checks p q,
      k.item = .requirement r ∧ k.status.flagged = true := by
  intro r hr
  obtain ⟨hrp, hs⟩ := (Assurance.check_unmet_mem hm r).1 hr
  exact ⟨_, Selection.Candidate.mem_checks.2 (.inr (.inr (.inl ⟨r, hrp, rfl⟩))), rfl,
    requirementStatus_flagged.2 hs⟩

/-- **Every `blocked` check names a failed check.** A check is `blocked` only by an item of the
same candidate that is `nonconforming` or `undecidable`. -/
theorem Selection.Candidate.blocked_prerequisite {c : Candidate} {k : Check} {pre : CheckItem}
    (hk : k ∈ c.checks p q) (hb : k.status = .blocked pre) :
    ∃ k' ∈ c.checks p q, k'.item = pre ∧ k'.status.flagged = true := by
  rcases Selection.Candidate.mem_checks.1 hk with rfl | ⟨b, _, rfl⟩ | ⟨r, _, rfl⟩ | rfl
  · simp only [valuesStatus] at hb
    split at hb <;> cases hb
  · simp only [boundStatus] at hb
    split at hb
    · next hc =>
      cases hb
      exact ⟨_, Selection.Candidate.mem_checks.2 (.inl rfl), rfl,
        valuesStatus_flagged.2 (ambiguities_ne_nil_of_count hc)⟩
    · split at hb
      · cases hb
      · split at hb <;> cases hb
  · simp only [requirementStatus] at hb
    split at hb
    · cases hb
    · split at hb <;> cases hb
  · simp only [assuranceStatus] at hb
    split at hb
    · cases hb
    · split at hb
      · cases hb
      · split at hb <;> cases hb

/-! ### Order and cost -/

/-- **The entries of the diagnostics.** Each is the name and the checks of a candidate of the
list, and the checks are a function of that candidate, the profile and the requirement
only. -/
theorem mem_diagnose {d : Diagnosis} :
    d ∈ diagnose p q ks ↔ ∃ c ∈ ks, d = ⟨c.name, c.checks p q⟩ := by
  simp only [diagnose, List.mem_map]
  exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩

/-- **The order of the candidates reorders the diagnostics, and changes no entry.** -/
theorem diagnose_perm (hp : ks.Perm ks') : (diagnose p q ks).Perm (diagnose p q ks') :=
  hp.map _

/-- The status of a requirement does not depend on the order of the claims. -/
private theorem requirementStatus_perm {claims claims' : List Assurance.Claim}
    (hp : claims.Perm claims') (r : Assurance.Requirement) :
    requirementStatus claims r = requirementStatus claims' r := by
  have hh : Assurance.Requirement.holds claims r = Assurance.Requirement.holds claims' r :=
    Bool.eq_iff_iff.2 (by
      rw [Assurance.Requirement.holds_iff, Assurance.Requirement.holds_iff]
      exact Assurance.Requirement.satisfied_perm hp)
  have hr : refutedFor claims r = refutedFor claims' r := by
    unfold refutedFor
    rw [hp.any_eq]
  unfold requirementStatus
  rw [hh, hr]

/-- **The order of a candidate's claims does not matter.** Two candidates with one name,
one subject, the same values and claims that are a permutation of each other have the same
checks. -/
theorem Selection.Candidate.checks_claims_perm {c c' : Candidate} (hn : c.name = c'.name)
    (hs : c.subject = c'.subject) (hv : c.values = c'.values) (hc : c.claims.Perm c'.claims) :
    c.checks p q = c'.checks p q := by
  have hf : c.facts p = c'.facts p := Candidate.facts_claims_perm hn hs hv hc
  have hprof : c.profile p = c'.profile p := by
    unfold Candidate.profile
    rw [hs]
  have hreq : ∀ r, requirementStatus c.claims r = requirementStatus c'.claims r :=
    requirementStatus_perm hc
  have hrf : refutedFor c.claims = refutedFor c'.claims := by
    funext r
    unfold refutedFor
    rw [hc.any_eq]
  have ha : assuranceStatus p c = assuranceStatus p c' := by
    unfold assuranceStatus
    rw [hprof, Assurance.check_perm hc, hrf]
  unfold Selection.Candidate.checks
  rw [hf, hprof, ha]
  simp only [hreq]

/-- **The number of checks of a candidate.** One for `distinctValues`, one for each hard
constraint, one for each requirement of the profile, and one for `assurance`. -/
theorem Selection.Candidate.checks_length (c : Candidate) :
    (c.checks p q).length = q.hard.length + p.length + 2 := by
  simp [Selection.Candidate.checks, Candidate.profile]
  omega

/-- One entry for each candidate. -/
theorem diagnose_length : (diagnose p q ks).length = ks.length := by
  simp [diagnose]

/-- **The number of checks in all.** -/
theorem diagnose_count :
    ((diagnose p q ks).map (·.checks.length)).sum =
      ks.length * (q.hard.length + p.length + 2) := by
  induction ks with
  | nil => simp [diagnose]
  | cons c ks ih =>
    simp only [diagnose, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [Selection.Candidate.checks_length, ih, Nat.succ_mul]
    omega

/-! ## Examples

The fixtures are those of `Evidentc.Realization.Example`. Each of the five statuses occurs. -/

namespace Example

open Evidentc.Realization.Example

/-- The checks of the candidate named `name`, under `realizesProven` and `exactOnly` (an error
of at most `0`). -/
def checksOf (ks : List Candidate) (name : String) : List Check :=
  ((diagnose realizesProven exactOnly ks).find? (·.name == name)).elim [] (·.checks)

def bound0 : Bound := { metric := maxError, limit := 0 }

-- 1. Every check conforms for `direct`.
#guard checksOf [direct] "direct" ==
  [⟨.distinctValues, .conforms⟩, ⟨.bound bound0, .conforms⟩,
    ⟨.requirement (asked "direct"), .conforms⟩, ⟨.assurance, .conforms⟩]

-- 2. `fixed` has an error of 2: the bound does not conform. The record states that reason
-- only; the diagnostics also state that its evidence conforms.
#guard checksOf [fixed] "fixed" ==
  [⟨.distinctValues, .conforms⟩, ⟨.bound bound0, .nonconforming [.violates bound0 2]⟩,
    ⟨.requirement (asked "fixed"), .conforms⟩, ⟨.assurance, .conforms⟩]

/-- `direct` with no claim and no value for the error. -/
def bare : Candidate := { direct with values := [(divisions, 1)], claims := [] }

-- 3. No value for the bounded metric, and no claim: undecidable, not nonconforming. The record
-- states only the first reason, `missing`.
#guard checksOf [bare] "direct" ==
  [⟨.distinctValues, .conforms⟩, ⟨.bound bound0, .undecidable [.missing maxError]⟩,
    ⟨.requirement (asked "direct"), .undecidable [.unmetAssurance [asked "direct"]]⟩,
    ⟨.assurance, .undecidable [.unmetAssurance [asked "direct"]]⟩]
#guard (selectWith realizesProven exactOnly [bare]).excluded ==
  [("direct", [.missing maxError])]

-- A tested claim where proven is required is undecidable as well: the evidence does not
-- show the property at the level asked, and does not refute it.
#guard checksOf [splitTested] "split" ==
  [⟨.distinctValues, .conforms⟩, ⟨.bound bound0, .conforms⟩,
    ⟨.requirement (asked "split"), .undecidable [.unmetAssurance [asked "split"]]⟩,
    ⟨.assurance, .undecidable [.unmetAssurance [asked "split"]]⟩]

/-- `split` with a refuted claim about its own subject. -/
def splitRefuted : Candidate :=
  { split with claims := [{ provenAbout (code "split") "realizes" with status := .refuted }] }

-- 2. An applicable refutation: the requirement and the verdict do not conform.
#guard checksOf [splitRefuted] "split" ==
  [⟨.distinctValues, .conforms⟩, ⟨.bound bound0, .conforms⟩,
    ⟨.requirement (asked "split"), .nonconforming [.unmetAssurance [asked "split"]]⟩,
    ⟨.assurance, .nonconforming [.unmetAssurance [asked "split"]]⟩]

-- 4. Two values for the error: the bound on it is not evaluated (`blocked`), since the result
-- would depend on the order of the entries; the evidence is still evaluated. The record
-- states only `ambiguousValue`.
#guard checksOf [{ twoErrors 0 9 with claims := [] }] "direct" ==
  [⟨.distinctValues, .nonconforming [.ambiguousValue maxError]⟩,
    ⟨.bound bound0, .blocked .distinctValues⟩,
    ⟨.requirement (asked "direct"), .undecidable [.unmetAssurance [asked "direct"]]⟩,
    ⟨.assurance, .undecidable [.unmetAssurance [asked "direct"]]⟩]
#guard (selectWith realizesProven exactOnly [{ twoErrors 0 9 with claims := [] }]).excluded ==
  [("direct", [.ambiguousValue maxError])]

-- A bound on a metric listed once is evaluated also when another metric is listed twice.
#guard (Selection.Candidate.checks realizesProven
    { exactOnly with hard := [{ metric := divisions, limit := 0 }] }
    { direct with values := [(maxError, 0), (maxError, 1), (divisions, 1)] }) ==
  [⟨.distinctValues, .nonconforming [.ambiguousValue maxError]⟩,
    ⟨.bound { metric := divisions, limit := 0 },
      .nonconforming [.violates { metric := divisions, limit := 0 } 1]⟩,
    ⟨.requirement (asked "direct"), .conforms⟩, ⟨.assurance, .conforms⟩]

-- 5. The empty profile asks nothing: `assurance` does not apply, and is not recorded as
-- conforming.
#guard Selection.Candidate.checks [] exactOnly bare ==
  [⟨.distinctValues, .conforms⟩, ⟨.bound bound0, .undecidable [.missing maxError]⟩,
    ⟨.assurance, .notApplicable⟩]

-- The combined entry: the record is that of `selectWith`, and the diagnostics are in the
-- order the candidates are given.
#guard (selectWithDiagnostics realizesProven exactOnly [split, fixed, direct]).1 ==
  selectWith realizesProven exactOnly [split, fixed, direct]
#guard ((selectWithDiagnostics realizesProven exactOnly [split, fixed, direct]).2.map
    (·.name)) == ["split", "fixed", "direct"]
#guard ((selectWithDiagnostics realizesProven exactOnly [split, fixed, direct]).2.map
    (·.checks.length)) == [4, 4, 4]

-- The kernel checks one status by evaluation as well.
example : boundStatus (fixed.facts realizesProven) bound0 =
    .nonconforming [.violates bound0 2] := by decide +kernel

end Example

end Evidentc.Realization
