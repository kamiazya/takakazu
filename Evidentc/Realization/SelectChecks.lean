import Evidentc.Realization.Select

/-!
# Every check on every candidate, beside the record of the selection

`selectWith` (`Evidentc.Realization.Select`) records, for an excluded candidate, the reasons
of the first step that excludes it, and not those of later steps. This module computes, for
every candidate, the status of every check on it, and returns it beside the record. It does
not select: the decision is `selectWith`'s, and is not computed again.

* `Selection.CheckItem`, what is checked: two conditions on the list, that no other candidate
  has the candidate's name (`distinctNames`) or its subject (`distinctSubjects`); that the
  candidate lists each metric once (`distinctValues`); a hard constraint of the quality
  requirement (`bound b`); a requirement asked of the candidate (`requirement r`): each of its
  own requirements (`Candidate.own`) as written, then each requirement of the assurance
  profile after `Selection.retarget`, the requirements of `Candidate.profile` that the
  selection reads; and the verdict of `Assurance.check` on all of them (`assurance`);
* `Selection.CheckStatus`, the outcome of one check, one of exactly five:
  1. `conforms`;
  2. `nonconforming reasons`, the check is decided against the candidate;
  3. `undecidable reasons`, the information or the evidence to decide it is lacking;
  4. `blocked prerequisite`, the check is not evaluated because the check `prerequisite`
     failed;
  5. `notApplicable`.
  The reasons are `Selection.Exclusion`s, the type of the record's reasons; the conditions on
  the list carry none, since the record states the repetition by its decision;
* `Selection.Check`, an item with its status; `Selection.Diagnosis`, the name of a candidate
  with its checks;
* `Selection.Candidate.checks p q c`, the checks of one candidate on its own;
  `entryChecks names subjects p q c`, its checks in a list, with the two conditions on the
  list first and the others gated by them (`gate`); `diagnose p q ks`, the diagnostics of every
  candidate; and `selectWithDiagnostics p q ks`, the pair of the record and the diagnostics.

## The statuses, check by check

* `distinctNames`: `nonconforming []` when another candidate of the list has the name, else
  `conforms`. When it fails, every other item of the candidate except `distinctSubjects` is
  `blocked distinctNames`: a name would not say which candidate is meant, and `selectWith`
  evaluates nothing (`Select.lean`, decision `duplicateNames`).
* `distinctSubjects`: `nonconforming []` when another candidate has the subject, else
  `conforms`. When it fails, the items about the evidence (`requirement r`, `assurance`) are
  `blocked distinctSubjects`: one claim about that subject would count for each of them, and
  `selectWith` evaluates nothing (decision `duplicateSubjects`). The values and the bounds do
  not read the subject, and are still evaluated.
* `distinctValues`: `conforms` when no metric is listed twice, otherwise `nonconforming` with
  the reasons `ambiguousValue m` of step 0 (`ambiguities`).
* `bound b`, for each hard constraint in the order of the requirement: `blocked
  distinctValues` when the candidate lists the metric of `b` twice, since its value would
  depend on the order of the entries; otherwise `undecidable [missing m]` when it has no value
  for the metric, `conforms` when its value is within the bound, and `nonconforming
  [violates b v]` otherwise. A bound on a metric that is listed once is evaluated also when
  another metric is listed twice: it does not depend on that one.
* `requirement r`, for each requirement asked of the candidate (`Candidate.profile`: its own
  requirements, then those of the profile, in their order): `conforms` exactly when
  `Assurance.Requirement.holds` (the requirement is satisfied by the candidate's claims,
  `Assurance.Requirement.Satisfied`);
  `nonconforming [unmetAssurance [r]]` when it is not, `r` does not ask for `refuted`, and a
  claim of the candidate decides against it (`decidesAgainst`, `refutedFor_iff`): the claim
  refutes `r` (`Assurance.Requirement.refutes`), carries no assumption, the asked range and the
  claim's range are well-formed, and the claim's range is inside the asked one by the test
  `Domain.sub` (or neither states a range); `undecidable [unmetAssurance [r]]` in every other
  unmet case. That covers no claim about the subject, a claim below the level asked, a claim
  that carries an assumption (also a refuted one), a refutation over a range that is not
  inside the asked one or not well-formed, a claim over a range that does not cover the asked
  one, and two claims over one range that disagree: in each of them the evidence at hand does
  not decide that the candidate lacks the property.
* `assurance`: `notApplicable` when the candidate is asked nothing (no own requirement and the
  empty profile); otherwise
  `conforms` when `Assurance.check` gives `met`, and for `unmet failing`, `nonconforming
  [unmetAssurance failing]` when a claim decides against one of the failing requirements, as
  above, and `undecidable [unmetAssurance failing]` otherwise. This item carries the reason of
  step 2 of the record; the items `requirement r` say the same requirement by requirement.

Apart from the gates of the conditions on the list, every item is evaluated on every
candidate, whatever the earlier items gave; within a candidate, the only dependency is that of
a bound on `distinctValues`. A candidate whose name and subject are unique is evaluated also
when another candidate's name or subject is repeated, although `selectWith` then evaluates no
candidate. Nothing is evaluated on the objectives: a missing value for an objective is not a
reason to exclude, and is stated by the decision `undetermined` of the record.

## What is proved

By construction, not substantive: `selectWithDiagnostics_fst` (the record is
`selectWith p q ks`, for all inputs: the diagnostics are a separate function, `diagnose`,
which `selectWith` does not call, so they do not change the decision) and
`selectWithDiagnostics_snd`. `diagnose_perm` is substantive: it rests on the counts of names
and subjects being unchanged by a permutation.

The substantive links between the diagnostics and the decision:

* `Selection.Candidate.flagged_iff`: some check of a candidate on its own is `nonconforming`
  or `undecidable` exactly when `exclusions q (c.facts p) ≠ []`, for every input;
* `selectWithDiagnostics_excluded_iff`: for distinct names and subjects, a candidate is listed
  in the record's exclusions exactly when one of its checks in the diagnostics is flagged
  (there `entryChecks_of_unique`: the conditions on the list conform and gate nothing);
* `Selection.Candidate.exclusion_matched`: each reason of the record has a check of the
  matching item with the matching status (`Selection.Matches`), and
  `Selection.Candidate.requirement_flagged_of_unmet` gives, for each requirement that the
  verdict lists as failing, its check `requirement r` flagged;
* `selectWithDiagnostics_duplicateNames`, `selectWithDiagnostics_duplicateSubjects`: when the
  record refuses for a repeated name or subject, some candidate's condition is
  `nonconforming` in the diagnostics (and, for a subject, its evidence is `blocked`).

Also proved:

* **A failed prerequisite gives `blocked`.** `boundStatus_of_ambiguous`,
  `entryChecks_of_name_repeated`, `entryChecks_of_subject_repeated`; every `blocked` check
  names an item of the same candidate that is flagged (`Selection.Candidate.blocked_prerequisite`,
  `entryChecks_blocked_prerequisite`), and in the checks of a candidate on its own `blocked`
  is only by `distinctValues` (`Selection.Candidate.blocked_eq`).
* **What each status needs.** `conforms`: `boundStatus_conforms` (a value present and within
  the bound), `requirementStatus_conforms_iff` (the requirement is satisfied),
  `assuranceStatus_conforms` (the candidate is asked something and the verdict is `met`).
  `nonconforming`: `valuesStatus_flagged` (a repeated metric), `boundStatus_nonconforming` (a
  value outside the bound), `requirementStatus_nonconforming` and
  `assuranceStatus_nonconforming` (a claim that decides against a failing requirement,
  `refutedFor_iff`). `undecidable` for a bound: `boundStatus_undecidable` (no value).
  `notApplicable`: only for `assurance` under the empty profile
  (`Selection.Candidate.notApplicable_only`, `entryChecks_notApplicable_only`), and only for a
  candidate without own requirements.
* **Own requirements.** An own requirement that the claims do not satisfy has its check
  `requirement r` flagged, and `assurance` flagged, under every profile, the empty one included
  (`Selection.Candidate.own_flagged`).
* **Order.** `mem_diagnose`: each entry is `⟨c.name, entryChecks (ks.map (·.name))
  (ks.map (·.subject)) p q c⟩` for a candidate `c` of the list. The checks of a candidate read
  the other candidates only through how often its name and its subject occur among them, so
  they do not depend on the order of the candidates (`diagnose_perm`). They do not depend on
  the order of a candidate's claims, when its own requirements are kept
  (`Selection.Candidate.checks_claims_perm`).
* **Number of checks.** `Selection.Candidate.checks_length`
  (`q.hard.length + c.own.length + p.length + 2`), `entryChecks_length` (`+ 4`),
  `diagnose_length`, and `diagnose_count`: the sum of the candidates' own requirements and
  `ks.length * (q.hard.length + p.length + 4)` checks in all; `diagnose_count_of_own_nil`
  without own requirements.

**What depends on order.** The list of diagnostics is in the order in which the candidates
are given, unlike the record, whose lists are in the order of the names: reordering the
candidates reorders the diagnostics (`diagnose_perm`) and changes no entry. Within one
candidate, the checks are in the order of the requirement's hard constraints and of the
profile's requirements, which are inputs, not the order of the candidates.

**Determinism.** Every function here is a total pure function of its arguments, with no state
and no effect: the same inputs give the same diagnostics. This is by construction, and is not
a separate theorem.

**Cost.** Beyond the count above, the work is not minimal, and no theorem bounds it: the
conditions on the list count each name and subject in the list (quadratic in the number of
candidates); `requirementStatus` calls `Assurance.Requirement.holds`, and `refutedFor`
rescans the claims, for each requirement; `assuranceStatus` calls `Assurance.check` once more
and rescans the claims for each failing requirement; `c.facts p`, and with it the verdict, may
be computed more than once per candidate, and is computed again beside the one `selectWith`
computes. No path that generates code calls `selectWithDiagnostics` or `diagnose` today (it
is called only by the examples of this module), so the extra cost at generation is zero.

## What is not covered

* The line between `nonconforming` and `undecidable` for an assurance requirement is the one
  above (a claim that decides against it, or not). It is a definition of this module, not a
  theorem of the assurance model, and no finer cause of an `undecidable` requirement (which
  of the cases listed) is recorded. "Inside the asked range" is the test `Domain.sub`, which is
  sufficient and not complete.
* The conditions on the list carry no `Exclusion`, and the record lists no exclusion when it
  refuses for a repeated name or subject; the equivalence with the record's exclusions is
  therefore stated for distinct names and subjects only. The equivalence with `exclusions`
  (`flagged_iff`) is about the checks of a candidate on its own, for every input.
* No relaxation of the requirement and no alternative candidate is proposed.
* The diagnostics are those of `selectWith`. There are none for `selectWithAllowing`, whose
  record states its refusals itself (`Selection.AllowingRecord.refusals`).

## With the own requirements of a candidate

A candidate may ask requirements of its own evidence (`Candidate.own`), which `selectWith`
checks before the profile (`Candidate.profile`). The checks read the same requirements, so
an own requirement that is not met is reported as the record reports it. Relative to the
version written before candidates had own requirements: `assurance` is `notApplicable` when
the candidate is asked nothing, not whenever the profile is empty;
`assuranceStatus_conforms` and `assuranceStatus_nonconforming` state that the candidate is
asked something (`c.profile p ≠ []`) in place of `p ≠ []`, which no longer holds for a
candidate with own requirements under the empty profile; `Selection.Candidate.checks_claims_perm`
also asks that the own requirements are kept, as `Candidate.facts_claims_perm` does; and
the counts of checks add the own requirements. For a candidate without own requirements every
status and count is as before.
-/

namespace Evidentc.Realization

open Evident.Computation Evident.Verification
open Evident.Computation.Quality (Metric Bound)

namespace Selection

/-- What one check is about. -/
inductive CheckItem where
  /-- No other candidate of the list has the candidate's name. A condition on the list. -/
  | distinctNames
  /-- No other candidate of the list has the candidate's subject. A condition on the list. -/
  | distinctSubjects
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

/-- The items about the evidence: a requirement of the profile, and the verdict on it. -/
def CheckItem.isEvidence : CheckItem → Bool
  | .requirement _ => true
  | .assurance => true
  | _ => false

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

/-- The range of the claim `k` is inside the range that `r` asks for, by the test `Domain.sub`,
or neither states a range. -/
def insideAsked (r : Assurance.Requirement) (k : Assurance.Claim) : Bool :=
  match r.domain, k.domain with
  | none, none => true
  | some D, some E => E.sub D
  | _, _ => false

/-- The claim `k` decides against `r`: it refutes `r` (`Assurance.Requirement.refutes`), carries
no assumption, both ranges are well-formed, and its range is inside the asked one
(`insideAsked`). -/
def decidesAgainst (r : Assurance.Requirement) (k : Assurance.Claim) : Bool :=
  r.refutes k && k.carried.isEmpty && Assurance.Domain.wellFormedOpt r.domain &&
    Assurance.Domain.wellFormedOpt k.domain && insideAsked r k

/-- A claim of `claims` decides against `r` (`decidesAgainst`), and `r` does not ask for
`refuted`. -/
def refutedFor (claims : List Assurance.Claim) (r : Assurance.Requirement) : Bool :=
  r.required != .refuted && claims.any (decidesAgainst r)

/-- The status of the requirement `r`, as it is asked, on the claims `claims`. -/
def requirementStatus (claims : List Assurance.Claim) (r : Assurance.Requirement) :
    CheckStatus :=
  if Assurance.Requirement.holds claims r then .conforms
  else if refutedFor claims r then .nonconforming [.unmetAssurance [r]]
  else .undecidable [.unmetAssurance [r]]

/-- The status of the item `assurance`: the verdict of `Assurance.check` on the profile `p` as
it is asked of the candidate (`Candidate.profile`, its own requirements included). It does not
apply when the candidate is asked nothing: no own requirement and the empty profile. -/
def assuranceStatus (p : Assurance.Profile) (c : Candidate) : CheckStatus :=
  if (c.profile p).isEmpty then .notApplicable
  else
    match Assurance.check c.claims (c.profile p) with
    | .met => .conforms
    | .unmet failing =>
      if failing.any (refutedFor c.claims) then .nonconforming [.unmetAssurance failing]
      else .undecidable [.unmetAssurance failing]

/-- **The checks of one candidate** under the profile `p` and the requirement `q`:
`distinctValues`, each hard constraint, each requirement asked of the candidate
(`Candidate.profile`: its own requirements, then those of the profile), and `assurance`. These
are the requirements whose verdict the selection reads (`Candidate.facts`). -/
def Selection.Candidate.checks (p : Assurance.Profile) (q : Quality.Requirement)
    (c : Candidate) : List Check :=
  ⟨.distinctValues, valuesStatus (c.facts p)⟩ ::
    ((q.hard.map fun b => ⟨.bound b, boundStatus (c.facts p) b⟩) ++
      ((c.profile p).map fun r => ⟨.requirement r, requirementStatus c.claims r⟩) ++
      [⟨.assurance, assuranceStatus p c⟩])

/-- A check of the candidate under the conditions on the list: every item is `blocked
distinctNames` when the name is repeated (`nameRepeated`), and the items about the evidence are
`blocked distinctSubjects` when the subject is repeated (`subjectRepeated`). -/
def gate (nameRepeated subjectRepeated : Bool) (k : Check) : Check :=
  if nameRepeated then ⟨k.item, .blocked .distinctNames⟩
  else if subjectRepeated && k.item.isEvidence then ⟨k.item, .blocked .distinctSubjects⟩
  else k

/-- The status of a condition on the list: `nonconforming` when the value is repeated. It
carries no `Exclusion`, since the record states the repetition by its decision. -/
def listStatus (repeatedHere : Bool) : CheckStatus :=
  if repeatedHere then .nonconforming [] else .conforms

/-- **The checks of the candidate `c` in a list** whose names are `names` and whose subjects
are `subjects`: `distinctNames`, `distinctSubjects`, then the checks of `c`, gated by them
(`gate`). -/
def entryChecks (names subjects : List String) (p : Assurance.Profile)
    (q : Quality.Requirement) (c : Candidate) : List Check :=
  ⟨.distinctNames, listStatus (decide (names.count c.name > 1))⟩ ::
    ⟨.distinctSubjects, listStatus (decide (subjects.count c.subject > 1))⟩ ::
    (c.checks p q).map
      (gate (decide (names.count c.name > 1)) (decide (subjects.count c.subject > 1)))

/-- **The diagnostics**: the checks of every candidate in the list, in the order the
candidates are given. -/
def diagnose (p : Assurance.Profile) (q : Quality.Requirement) (ks : List Candidate) :
    List Diagnosis :=
  ks.map fun c => ⟨c.name, entryChecks (ks.map (·.name)) (ks.map (·.subject)) p q c⟩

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

/-- A bound is `undecidable` only when the candidate has no value for its metric. -/
theorem boundStatus_undecidable {f : Facts} {b : Bound} {rs : List Exclusion}
    (h : boundStatus f b = .undecidable rs) :
    f.value? b.metric = none ∧ rs = [.missing b.metric] := by
  unfold boundStatus at h
  split at h
  · cases h
  · cases hv : f.value? b.metric with
    | none =>
      simp only [hv] at h
      cases h
      exact ⟨rfl, rfl⟩
    | some v =>
      simp only [hv] at h
      split at h <;> cases h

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

/-- What `refutedFor` asks: `r` does not ask for `refuted`, and a claim refutes `r`, carries no
assumption, is over a well-formed range inside the asked one, which is well-formed. -/
theorem refutedFor_iff {claims : List Assurance.Claim} {r : Assurance.Requirement} :
    refutedFor claims r = true ↔ r.required ≠ .refuted ∧ ∃ k ∈ claims, r.Refutes k ∧
      k.carried = [] ∧ Assurance.Domain.wellFormedOpt r.domain = true ∧
      Assurance.Domain.wellFormedOpt k.domain = true ∧ insideAsked r k = true := by
  simp only [refutedFor, decidesAgainst, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
    Assurance.Requirement.refutes_iff, List.isEmpty_iff, and_assoc]

/-- A requirement is `nonconforming` only when it is not satisfied and a claim decides against
it (`refutedFor_iff`). -/
theorem requirementStatus_nonconforming {claims : List Assurance.Claim}
    {r : Assurance.Requirement} {rs : List Exclusion}
    (h : requirementStatus claims r = .nonconforming rs) :
    ¬ r.Satisfied claims ∧ refutedFor claims r = true ∧ rs = [.unmetAssurance [r]] := by
  unfold requirementStatus at h
  split at h
  · cases h
  · next hh =>
    split at h
    · next hr =>
      cases h
      exact ⟨fun hs => hh ((Assurance.Requirement.holds_iff _ _).2 hs), hr, rfl⟩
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

/-- `assurance` is `conforms` only when the candidate is asked something (an own requirement
or a requirement of the profile) and the verdict is `met`. -/
theorem assuranceStatus_conforms {c : Candidate} (h : assuranceStatus p c = .conforms) :
    c.profile p ≠ [] ∧ Assurance.check c.claims (c.profile p) = .met := by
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
    have : c.profile p = [] := by simpa using hp
    simp [CheckStatus.flagged, this, check_nil]
  · split
    · next hm => simp [CheckStatus.flagged, hm]
    · next hm => split <;> simp [CheckStatus.flagged, hm]

/-- `assurance` is `nonconforming` only when the candidate is asked something, the verdict is
`unmet failing`, and a claim decides against one of the failing requirements
(`refutedFor_iff`). -/
theorem assuranceStatus_nonconforming {c : Candidate} {rs : List Exclusion}
    (h : assuranceStatus p c = .nonconforming rs) :
    c.profile p ≠ [] ∧ ∃ failing, Assurance.check c.claims (c.profile p) = .unmet failing ∧
      rs = [.unmetAssurance failing] ∧ ∃ r ∈ failing, refutedFor c.claims r = true := by
  unfold assuranceStatus at h
  split at h
  · cases h
  · next hp =>
    refine ⟨fun he => hp (by simp [he]), ?_⟩
    split at h
    · cases h
    · next failing hm =>
      split at h
      · next hr =>
        cases h
        exact ⟨failing, hm, rfl, List.any_eq_true.1 hr⟩
      · cases h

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
      have hp : (c.profile p).isEmpty = false := by
        cases hcp : c.profile p with
        | nil => rw [hcp, check_nil] at hm; cases hm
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

/-- **An own requirement that is not met is reported.** When a requirement among the
candidate's own (`Candidate.own`) is not satisfied by its claims, the diagnostics of the
candidate on its own have its check `requirement r` flagged, and `assurance` flagged, whatever
the profile is, the empty one included. -/
theorem Selection.Candidate.own_flagged {c : Candidate} {r : Assurance.Requirement}
    (hr : r ∈ c.own) (hs : ¬ r.Satisfied c.claims) :
    (∃ k ∈ c.checks p q, k.item = .requirement r ∧ k.status.flagged = true) ∧
      ∃ k ∈ c.checks p q, k.item = .assurance ∧ k.status.flagged = true := by
  have hrp : r ∈ c.profile p := by
    rw [Candidate.profile_eq]
    exact List.mem_append_left _ hr
  exact ⟨⟨_, Selection.Candidate.mem_checks.2 (.inr (.inr (.inl ⟨r, hrp, rfl⟩))), rfl,
      requirementStatus_flagged.2 hs⟩,
    ⟨_, Selection.Candidate.mem_checks.2 (.inr (.inr (.inr rfl))), rfl,
      assuranceStatus_flagged.2 (check_ne_met_of_mem hrp hs)⟩⟩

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

/-- In the checks of a candidate, `blocked` is only by `distinctValues`. -/
theorem Selection.Candidate.blocked_eq {c : Candidate} {k : Check} {pre : CheckItem}
    (hk : k ∈ c.checks p q) (hb : k.status = .blocked pre) : pre = .distinctValues := by
  rcases Selection.Candidate.mem_checks.1 hk with rfl | ⟨b, _, rfl⟩ | ⟨r, _, rfl⟩ | rfl
  · simp only [valuesStatus] at hb
    split at hb <;> cases hb
  · simp only [boundStatus] at hb
    split at hb
    · cases hb
      rfl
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

/-- **`notApplicable` only for `assurance` under the empty profile.** -/
theorem Selection.Candidate.notApplicable_only {c : Candidate} {k : Check}
    (hk : k ∈ c.checks p q) (hn : k.status = .notApplicable) :
    k.item = .assurance ∧ p = [] := by
  rcases Selection.Candidate.mem_checks.1 hk with rfl | ⟨b, _, rfl⟩ | ⟨r, _, rfl⟩ | rfl
  · simp only [valuesStatus] at hn
    split at hn <;> cases hn
  · simp only [boundStatus] at hn
    split at hn
    · cases hn
    · split at hn
      · cases hn
      · split at hn <;> cases hn
  · simp only [requirementStatus] at hn
    split at hn
    · cases hn
    · split at hn <;> cases hn
  · refine ⟨rfl, ?_⟩
    simp only [assuranceStatus] at hn
    split at hn
    · next hp =>
      have h : c.profile p = [] := by simpa using hp
      rw [Candidate.profile_eq, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
      exact h.2
    · split at hn
      · cases hn
      · split at hn <;> cases hn

/-! ### The conditions on the list -/

variable {names subjects : List String} {c : Candidate}

theorem gate_item (nr sr : Bool) (k : Check) : (gate nr sr k).item = k.item := by
  unfold gate
  split
  · rfl
  · split <;> rfl

/-- The members of the checks of a candidate in a list. -/
theorem mem_entryChecks {k : Check} :
    k ∈ entryChecks names subjects p q c ↔
      ⟨.distinctNames, listStatus (decide (names.count c.name > 1))⟩ = k ∨
      ⟨.distinctSubjects, listStatus (decide (subjects.count c.subject > 1))⟩ = k ∨
      ∃ k0 ∈ c.checks p q,
        gate (decide (names.count c.name > 1)) (decide (subjects.count c.subject > 1)) k0 = k := by
  simp only [entryChecks, List.mem_cons, List.mem_map, eq_comm]

/-- **Names and subjects that occur once leave the checks as they are.** -/
theorem entryChecks_of_unique (hn : ¬ names.count c.name > 1)
    (hs : ¬ subjects.count c.subject > 1) :
    entryChecks names subjects p q c =
      ⟨.distinctNames, .conforms⟩ :: ⟨.distinctSubjects, .conforms⟩ :: c.checks p q := by
  have hg : gate false false = id := by
    funext k
    simp [gate]
  simp only [entryChecks, listStatus, hn, hs, decide_false, Bool.false_eq_true, ↓reduceIte, hg,
    List.map_id]

/-- **A repeated name blocks every item.** `distinctNames` is `nonconforming`, and every item
but the two conditions on the list is `blocked distinctNames`. -/
theorem entryChecks_of_name_repeated (hn : names.count c.name > 1) :
    ⟨.distinctNames, .nonconforming []⟩ ∈ entryChecks names subjects p q c ∧
      ∀ k ∈ entryChecks names subjects p q c, k.item ≠ .distinctNames →
        k.item ≠ .distinctSubjects → k.status = .blocked .distinctNames := by
  refine ⟨mem_entryChecks.2 (.inl (by simp [listStatus, hn])), fun k hk h1 h2 => ?_⟩
  rcases mem_entryChecks.1 hk with rfl | rfl | ⟨k0, _, rfl⟩
  · exact absurd rfl h1
  · exact absurd rfl h2
  · simp [gate, hn]

/-- **A repeated subject blocks the evidence.** For a name that occurs once,
`distinctSubjects` is `nonconforming`, and every item about the evidence is `blocked
distinctSubjects`: a claim about that subject would count for each candidate that has it. -/
theorem entryChecks_of_subject_repeated (hn : ¬ names.count c.name > 1)
    (hs : subjects.count c.subject > 1) :
    ⟨.distinctSubjects, .nonconforming []⟩ ∈ entryChecks names subjects p q c ∧
      ∀ k ∈ entryChecks names subjects p q c, k.item.isEvidence = true →
        k.status = .blocked .distinctSubjects := by
  refine ⟨mem_entryChecks.2 (.inr (.inl (by simp [listStatus, hs]))), fun k hk he => ?_⟩
  rcases mem_entryChecks.1 hk with rfl | rfl | ⟨k0, _, rfl⟩
  · simp [CheckItem.isEvidence] at he
  · simp [CheckItem.isEvidence] at he
  · rw [gate_item] at he
    simp [gate, hn, hs, he]

/-- **Every `blocked` check names a failed check**, in the checks of a candidate in a list. -/
theorem entryChecks_blocked_prerequisite {k : Check} {pre : CheckItem}
    (hk : k ∈ entryChecks names subjects p q c) (hb : k.status = .blocked pre) :
    ∃ k' ∈ entryChecks names subjects p q c, k'.item = pre ∧ k'.status.flagged = true := by
  rcases mem_entryChecks.1 hk with rfl | rfl | ⟨k0, hk0, rfl⟩
  · simp only [listStatus] at hb
    split at hb <;> cases hb
  · simp only [listStatus] at hb
    split at hb <;> cases hb
  · unfold gate at hb
    split at hb
    · next hn =>
      cases hb
      exact ⟨_, mem_entryChecks.2 (.inl rfl), rfl,
        by simp [listStatus, hn, CheckStatus.flagged]⟩
    · next hn =>
      split at hb
      · next hs =>
        cases hb
        rw [Bool.and_eq_true] at hs
        exact ⟨_, mem_entryChecks.2 (.inr (.inl rfl)), rfl,
          by simp [listStatus, hs.1, CheckStatus.flagged]⟩
      · have hpre := Selection.Candidate.blocked_eq hk0 hb
        obtain ⟨k', hk', hi, hf⟩ := Selection.Candidate.blocked_prerequisite hk0 hb
        refine ⟨k', mem_entryChecks.2 (.inr (.inr ⟨k', hk', ?_⟩)), hi, hf⟩
        have he : k'.item.isEvidence = false := by rw [hi, hpre]; rfl
        simp [gate, hn, he]

/-- **`notApplicable` only for `assurance` under the empty profile**, in the checks of a
candidate in a list. -/
theorem entryChecks_notApplicable_only {k : Check}
    (hk : k ∈ entryChecks names subjects p q c) (hn : k.status = .notApplicable) :
    k.item = .assurance ∧ p = [] := by
  rcases mem_entryChecks.1 hk with rfl | rfl | ⟨k0, hk0, rfl⟩
  · simp only [listStatus] at hn
    split at hn <;> cases hn
  · simp only [listStatus] at hn
    split at hn <;> cases hn
  · unfold gate at hn ⊢
    split at hn
    · cases hn
    · split at hn
      · cases hn
      · next h1 h2 =>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        exact Selection.Candidate.notApplicable_only hk0 hn

/-- A list with a repetition has an element that occurs twice. -/
private theorem exists_count_of_not_nodup {l : List String} (h : ¬ l.Nodup) :
    ∃ a ∈ l, l.count a > 1 :=
  Classical.byContradiction fun hc => h (List.nodup_iff_count.2 fun a => by
    by_cases ha : a ∈ l
    · exact Nat.le_of_not_lt fun hl => hc ⟨a, ha, hl⟩
    · rw [List.count_eq_zero.2 ha]
      exact Nat.zero_le 1)

/-- When the record refuses for a repeated name, a candidate's `distinctNames` is
`nonconforming` in the diagnostics. -/
theorem selectWithDiagnostics_duplicateNames {ns : List String}
    (h : (selectWithDiagnostics p q ks).1.decision = .duplicateNames ns) :
    ∃ c ∈ ks, ⟨c.name, entryChecks (ks.map (·.name)) (ks.map (·.subject)) p q c⟩ ∈
        (selectWithDiagnostics p q ks).2 ∧
      (⟨.distinctNames, .nonconforming []⟩ : Check) ∈
        entryChecks (ks.map (·.name)) (ks.map (·.subject)) p q c := by
  obtain ⟨a, ha, hc⟩ := exists_count_of_not_nodup (selectWith_duplicateNames_iff.1 h).1
  obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 ha
  exact ⟨c, hcm, List.mem_map_of_mem hcm, (entryChecks_of_name_repeated hc).1⟩

/-- When the record refuses for a repeated subject, a candidate's `distinctSubjects` is
`nonconforming` in the diagnostics, and its items about the evidence are `blocked`. -/
theorem selectWithDiagnostics_duplicateSubjects {ss : List String}
    (h : (selectWithDiagnostics p q ks).1.decision = .duplicateSubjects ss) :
    ∃ c ∈ ks, ⟨c.name, entryChecks (ks.map (·.name)) (ks.map (·.subject)) p q c⟩ ∈
        (selectWithDiagnostics p q ks).2 ∧
      (⟨.distinctSubjects, .nonconforming []⟩ : Check) ∈
        entryChecks (ks.map (·.name)) (ks.map (·.subject)) p q c ∧
      ∀ k ∈ entryChecks (ks.map (·.name)) (ks.map (·.subject)) p q c,
        k.item.isEvidence = true → k.status = .blocked .distinctSubjects := by
  obtain ⟨hn, hs, -⟩ := selectWith_duplicateSubjects_iff.1 h
  obtain ⟨a, ha, hc⟩ := exists_count_of_not_nodup hs
  obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 ha
  have hn1 : ¬ (ks.map (·.name)).count c.name > 1 :=
    Nat.not_lt.2 (List.nodup_iff_count.1 hn c.name)
  exact ⟨c, hcm, List.mem_map_of_mem hcm, entryChecks_of_subject_repeated hn1 hc⟩

/-- **Consistency with the record.** For distinct names and subjects, a candidate is listed
in the exclusions of the record exactly when one of its checks in the diagnostics is
`nonconforming` or `undecidable`. -/
theorem selectWithDiagnostics_excluded_iff (hn : (ks.map (·.name)).Nodup)
    (hs : (ks.map (·.subject)).Nodup) {c : Candidate} (hc : c ∈ ks) :
    (∃ rs, (c.name, rs) ∈ (selectWithDiagnostics p q ks).1.excluded) ↔
      ∃ k ∈ entryChecks (ks.map (·.name)) (ks.map (·.subject)) p q c,
        k.status.flagged = true := by
  rw [entryChecks_of_unique (Nat.not_lt.2 (List.nodup_iff_count.1 hn c.name))
    (Nat.not_lt.2 (List.nodup_iff_count.1 hs c.subject))]
  have hpre : (∃ k ∈ (⟨.distinctNames, .conforms⟩ : Check) ::
      ⟨.distinctSubjects, .conforms⟩ :: c.checks p q, k.status.flagged = true) ↔
      ∃ k ∈ c.checks p q, k.status.flagged = true := by
    simp [CheckStatus.flagged]
  rw [hpre, Selection.Candidate.flagged_iff, selectWithDiagnostics_fst]
  constructor
  · rintro ⟨rs, h⟩
    obtain ⟨c', hc', he, hne⟩ := (selectWith_excluded hn hs).1 h
    have hname : c.name = c'.name := congrArg Prod.fst he
    rw [eq_of_map_nodup hn hc hc' hname]
    exact hne
  · intro h
    exact ⟨_, (selectWith_excluded hn hs).2 ⟨c, hc, rfl, h⟩⟩

/-! ### Order and cost -/

/-- **The entries of the diagnostics.** Each is the name and the checks of a candidate of the
list, and the checks are a function of that candidate, the profile, the requirement, and how
often its name and its subject occur in the list. -/
theorem mem_diagnose {d : Diagnosis} :
    d ∈ diagnose p q ks ↔
      ∃ c ∈ ks,
        d = ⟨c.name, entryChecks (ks.map (·.name)) (ks.map (·.subject)) p q c⟩ := by
  simp only [diagnose, List.mem_map]
  exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩

/-- **The order of the candidates reorders the diagnostics, and changes no entry.** The
conditions on the list read only how often a name or a subject occurs. -/
theorem diagnose_perm (hp : ks.Perm ks') : (diagnose p q ks).Perm (diagnose p q ks') := by
  have hf : (fun c : Candidate =>
      (⟨c.name, entryChecks (ks.map (·.name)) (ks.map (·.subject)) p q c⟩ : Diagnosis)) =
      fun c => ⟨c.name, entryChecks (ks'.map (·.name)) (ks'.map (·.subject)) p q c⟩ := by
    funext c
    simp only [entryChecks, (hp.map (·.name)).count_eq, (hp.map (·.subject)).count_eq]
  unfold diagnose
  rw [hf]
  exact hp.map _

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
one subject, the same values, the same own requirements and claims that are a permutation of
each other have the same checks. -/
theorem Selection.Candidate.checks_claims_perm {c c' : Candidate} (hn : c.name = c'.name)
    (hs : c.subject = c'.subject) (hv : c.values = c'.values) (ho : c.own = c'.own)
    (hc : c.claims.Perm c'.claims) :
    c.checks p q = c'.checks p q := by
  have hf : c.facts p = c'.facts p := Candidate.facts_claims_perm hn hs hv ho hc
  have hprof : c.profile p = c'.profile p := by
    rw [Candidate.profile_eq, Candidate.profile_eq, hs, ho]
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
constraint, one for each own requirement of the candidate and each requirement of the profile,
and one for `assurance`. -/
theorem Selection.Candidate.checks_length (c : Candidate) :
    (c.checks p q).length = q.hard.length + c.own.length + p.length + 2 := by
  simp [Selection.Candidate.checks, Candidate.profile_eq]
  omega

/-- The checks of a candidate in a list: two more, for the conditions on the list. -/
theorem entryChecks_length :
    (entryChecks names subjects p q c).length = q.hard.length + c.own.length + p.length + 4 := by
  simp only [entryChecks, List.length_cons, List.length_map, Selection.Candidate.checks_length]

/-- One entry for each candidate. -/
theorem diagnose_length : (diagnose p q ks).length = ks.length := by
  simp [diagnose]

/-- **The number of checks in all**: for each candidate, those of `entryChecks_length`. -/
theorem diagnose_count :
    ((diagnose p q ks).map (·.checks.length)).sum =
      (ks.map (·.own.length)).sum + ks.length * (q.hard.length + p.length + 4) := by
  have h : (diagnose p q ks).map (·.checks.length) =
      ks.map fun c => q.hard.length + c.own.length + p.length + 4 := by
    simp only [diagnose, List.map_map]
    exact List.map_congr_left fun _ _ => entryChecks_length
  rw [h]
  clear h
  induction ks with
  | nil => simp
  | cons c ks ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Without own requirements, `ks.length * (q.hard.length + p.length + 4)` checks in all. -/
theorem diagnose_count_of_own_nil (h : ∀ c ∈ ks, c.own = []) :
    ((diagnose p q ks).map (·.checks.length)).sum =
      ks.length * (q.hard.length + p.length + 4) := by
  rw [diagnose_count, List.map_congr_left (fun c hc => by rw [h c hc]; rfl : ∀ c ∈ ks,
    c.own.length = 0), List.map_const', List.sum_replicate_nat, Nat.mul_zero, Nat.zero_add]

/-! ## Examples

The fixtures are those of `Evidentc.Realization.Example`. Each of the five statuses occurs. -/

namespace Example

open Evidentc.Realization.Example

/-- The checks of the candidate named `name` in the list `ks`, under `realizesProven` and
`exactOnly` (an error of at most `0`). -/
private def checksOf (ks : List Candidate) (name : String) : List Check :=
  ((diagnose realizesProven exactOnly ks).find? (·.name == name)).elim [] (·.checks)

private def bound0 : Bound := { metric := maxError, limit := 0 }

/-- The two conditions on the list, met. -/
private def unique : List Check :=
  [⟨.distinctNames, .conforms⟩, ⟨.distinctSubjects, .conforms⟩]

-- 1. Every check conforms for `direct`.
#guard checksOf [direct] "direct" == unique ++
  [⟨.distinctValues, .conforms⟩, ⟨.bound bound0, .conforms⟩,
    ⟨.requirement (asked "direct"), .conforms⟩, ⟨.assurance, .conforms⟩]

-- 2. `fixed` has an error of 2: the bound does not conform. The record states that reason
-- only; the diagnostics also state that its evidence conforms.
#guard checksOf [fixed] "fixed" == unique ++
  [⟨.distinctValues, .conforms⟩, ⟨.bound bound0, .nonconforming [.violates bound0 2]⟩,
    ⟨.requirement (asked "fixed"), .conforms⟩, ⟨.assurance, .conforms⟩]

/-- `direct` with no claim and no value for the error. -/
private def bare : Candidate := { direct with values := [(divisions, 1)], claims := [] }

-- 3. No value for the bounded metric, and no claim: undecidable, not nonconforming. The record
-- states only the first reason, `missing`.
#guard checksOf [bare] "direct" == unique ++
  [⟨.distinctValues, .conforms⟩, ⟨.bound bound0, .undecidable [.missing maxError]⟩,
    ⟨.requirement (asked "direct"), .undecidable [.unmetAssurance [asked "direct"]]⟩,
    ⟨.assurance, .undecidable [.unmetAssurance [asked "direct"]]⟩]
#guard (selectWith realizesProven exactOnly [bare]).excluded ==
  [("direct", [.missing maxError])]

-- A tested claim where proven is required is undecidable as well: the evidence does not
-- show the property at the level asked, and does not refute it.
#guard checksOf [splitTested] "split" == unique ++
  [⟨.distinctValues, .conforms⟩, ⟨.bound bound0, .conforms⟩,
    ⟨.requirement (asked "split"), .undecidable [.unmetAssurance [asked "split"]]⟩,
    ⟨.assurance, .undecidable [.unmetAssurance [asked "split"]]⟩]

/-- `split` with a refuted claim about its own subject, with no assumption and no range. -/
private def splitRefuted : Candidate :=
  { split with claims := [{ provenAbout (code "split") "realizes" with status := .refuted }] }

-- 2. A refutation that decides: the requirement and the verdict do not conform.
#guard checksOf [splitRefuted] "split" == unique ++
  [⟨.distinctValues, .conforms⟩, ⟨.bound bound0, .conforms⟩,
    ⟨.requirement (asked "split"), .nonconforming [.unmetAssurance [asked "split"]]⟩,
    ⟨.assurance, .nonconforming [.unmetAssurance [asked "split"]]⟩]

/-- The same refuted claim, resting on an assumption. -/
private def splitRefutedAssuming : Candidate :=
  { split with claims := [{ provenAbout (code "split") "realizes" with
      status := .refuted, assumptions := ["no overflow"] }] }

-- A refutation that rests on an assumption does not decide: undecidable. The record excludes
-- the candidate all the same.
#guard checksOf [splitRefutedAssuming] "split" == unique ++
  [⟨.distinctValues, .conforms⟩, ⟨.bound bound0, .conforms⟩,
    ⟨.requirement (asked "split"), .undecidable [.unmetAssurance [asked "split"]]⟩,
    ⟨.assurance, .undecidable [.unmetAssurance [asked "split"]]⟩]
#guard (selectWith realizesProven exactOnly [splitRefutedAssuming]).decision == .refused

-- 4. Two values for the error: the bound on it is not evaluated (`blocked`), since the result
-- would depend on the order of the entries; the evidence is still evaluated. The record
-- states only `ambiguousValue`.
#guard checksOf [{ twoErrors 0 9 with claims := [] }] "direct" == unique ++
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

-- 4. Two candidates with one name: the record evaluates nothing, and in the diagnostics
-- every item of both is `blocked distinctNames`, none `conforms`.
#guard (selectWith realizesProven exactOnly [direct, { split with name := "direct" }]).decision ==
  .duplicateNames ["direct"]
#guard (diagnose realizesProven exactOnly [direct, { split with name := "direct" }]).map
    (·.checks) ==
  [[⟨.distinctNames, .nonconforming []⟩, ⟨.distinctSubjects, .conforms⟩,
      ⟨.distinctValues, .blocked .distinctNames⟩, ⟨.bound bound0, .blocked .distinctNames⟩,
      ⟨.requirement (asked "direct"), .blocked .distinctNames⟩,
      ⟨.assurance, .blocked .distinctNames⟩],
    [⟨.distinctNames, .nonconforming []⟩, ⟨.distinctSubjects, .conforms⟩,
      ⟨.distinctValues, .blocked .distinctNames⟩, ⟨.bound bound0, .blocked .distinctNames⟩,
      ⟨.requirement (asked "split"), .blocked .distinctNames⟩,
      ⟨.assurance, .blocked .distinctNames⟩]]

-- 4. Two candidates with one subject: the evidence is not evaluated (one claim would count for
-- both), and the values and the bounds are.
#guard (selectWith realizesProven exactOnly
    [{ direct with subject := code "split" }, split]).decision == .duplicateSubjects [code "split"]
#guard (diagnose realizesProven exactOnly [{ direct with subject := code "split" }, split]).map
    (·.checks) ==
  [[⟨.distinctNames, .conforms⟩, ⟨.distinctSubjects, .nonconforming []⟩,
      ⟨.distinctValues, .conforms⟩, ⟨.bound bound0, .conforms⟩,
      ⟨.requirement (asked "split"), .blocked .distinctSubjects⟩,
      ⟨.assurance, .blocked .distinctSubjects⟩],
    [⟨.distinctNames, .conforms⟩, ⟨.distinctSubjects, .nonconforming []⟩,
      ⟨.distinctValues, .conforms⟩, ⟨.bound bound0, .conforms⟩,
      ⟨.requirement (asked "split"), .blocked .distinctSubjects⟩,
      ⟨.assurance, .blocked .distinctSubjects⟩]]

-- 5. The empty profile asks nothing: `assurance` does not apply, and is not recorded as
-- conforming.
#guard Selection.Candidate.checks [] exactOnly bare ==
  [⟨.distinctValues, .conforms⟩, ⟨.bound bound0, .undecidable [.missing maxError]⟩,
    ⟨.assurance, .notApplicable⟩]

/-- `split` with no claim, asking of its own evidence the requirement on its own subject. -/
private def splitOwnUnmet : Candidate := { split with claims := [], own := [asked "split"] }

-- An own requirement is checked under the empty profile too: its check and `assurance` are
-- flagged, as the record excludes the candidate on it.
#guard Selection.Candidate.checks [] exactOnly splitOwnUnmet ==
  [⟨.distinctValues, .conforms⟩, ⟨.bound bound0, .conforms⟩,
    ⟨.requirement (asked "split"), .undecidable [.unmetAssurance [asked "split"]]⟩,
    ⟨.assurance, .undecidable [.unmetAssurance [asked "split"]]⟩]
#guard (selectWith [] exactOnly [splitOwnUnmet]).excluded ==
  [("split", [.unmetAssurance [asked "split"]])]

-- The combined entry: the record is that of `selectWith`, and the diagnostics are in the
-- order the candidates are given.
#guard (selectWithDiagnostics realizesProven exactOnly [split, fixed, direct]).1 ==
  selectWith realizesProven exactOnly [split, fixed, direct]
#guard ((selectWithDiagnostics realizesProven exactOnly [split, fixed, direct]).2.map
    (·.name)) == ["split", "fixed", "direct"]
#guard ((selectWithDiagnostics realizesProven exactOnly [split, fixed, direct]).2.map
    (·.checks.length)) == [6, 6, 6]

-- The kernel checks one status by evaluation as well.
example : boundStatus (fixed.facts realizesProven) bound0 =
    .nonconforming [.violates bound0 2] := by decide +kernel

end Example

end Evidentc.Realization
