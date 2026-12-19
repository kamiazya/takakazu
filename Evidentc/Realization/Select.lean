import Evident.Computation.Quality

/-!
# Selecting a candidate by a quality requirement

`select q cs` evaluates the quality requirement `q` on the candidates `cs` and returns the
record of the selection (`Evident.Computation.Record`). The order is fixed:

1. a candidate outside a hard constraint is excluded. A candidate without a value for a
   bounded metric is excluded as `missing`: an absent value never passes;
2. a remaining candidate whose claims do not meet the required guarantees is excluded. The
   verdict is that of `Evident.Verification.Assurance.check`, which is called and not
   redefined;
3. the candidates that are left, the survivors, are compared by the objectives in priority
   order: the first objective keeps the survivors with the best value, the next one compares
   only those, and so on until one is left;
4. when no candidate survives, the decision is `refused`, and the record keeps the reasons;
5. the record always holds every candidate that was considered and every reason.

The decision is `chosen` only when the comparison leaves exactly one survivor. Survivors that
are equal on every objective give `tie`. When an objective has to be consulted and a survivor
still compared has no value for it, the decision is `undetermined`: the absent value is not
read as the best or the worst. An objective that is not consulted, because one survivor was
already left, needs no value. Candidates are told apart by their names, so two candidates with
one name give `refused`, whatever their values; the names are in the record's `considered`.

The position of a candidate in `cs` and the spelling of its name never decide: they are not
compared anywhere. The lists in the record are in the order of `cs`.

Theorems: a chosen name is the name of a candidate of `cs` without any exclusion
(`select_chosen_mem`); that candidate meets every hard constraint and its claims meet the
required guarantees (`select_chosen_meets`); the decision is `refused` exactly when a name
occurs twice or no candidate survives (`select_refused_iff`); and the record lists every
candidate (`select_considered`) and exactly the candidates with a reason
(`select_excluded`). That a chosen candidate is optimal for the objectives is not proved here.

The examples at the end use two metrics. `maxError` is a proved bound of the error.
`divisions` is a static count of division and remainder operations in the implementation's
text: it is not a measurement of speed, and "speed first" below means "fewest divisions
first".
-/

namespace Evidentc.Realization

open Evident.Computation Evident.Verification

/-- Step 1: the reasons from the hard constraints, in their order. -/
def hardExclusions (q : QualityRequirement) (c : Facts) : List Exclusion :=
  q.hard.filterMap fun b =>
    match c.value? b.metric with
    | none => some (.missing b.metric)
    | some v => if b.admits v then none else some (.violates b v)

/-- Step 2: the reasons from the required guarantees, as `Assurance.check` reports them. -/
def guaranteeExclusions (q : QualityRequirement) (c : Facts) : List Exclusion :=
  match Assurance.check c.claims q.guarantees with
  | .met => []
  | .unmet failing => failing.map .unmetGuarantee

/-- The reasons to exclude a candidate: those of step 1, or else those of step 2. -/
def exclusions (q : QualityRequirement) (c : Facts) : List Exclusion :=
  match hardExclusions q c with
  | [] => guaranteeExclusions q c
  | reasons => reasons

/-- The candidates without a reason to exclude them. -/
def survivors (q : QualityRequirement) (cs : List Facts) : List Facts :=
  cs.filter fun c => (exclusions q c).isEmpty

/-- The best of the values for the metric (`0` for no value, which `compare` never asks for). -/
def best (m : Metric) (vs : List Nat) : Nat :=
  ((if m.lowerIsBetter then vs.min? else vs.max?)).getD 0

/-- Step 3 on two candidates or more: each objective keeps the candidates with its best value. -/
def compare : List Metric → List Facts → Decision
  | [], s => .tie (s.map (·.name))
  | m :: ms, s =>
    match s.mapM (·.value? m) with
    | none => .undetermined (s.map (·.name)) m
    | some vs =>
      match s.filter (fun c => c.value? m == some (best m vs)) with
      | [c] => .chosen c.name (some m)
      | s' => compare ms s'

/-- Steps 3 and 4 on the survivors. -/
def decide (objectives : List Metric) : List Facts → Decision
  | [] => .refused
  | [c] => .chosen c.name none
  | s => compare objectives s

/-- The selection. -/
def select (q : QualityRequirement) (cs : List Facts) : Record where
  considered := cs.map (·.name)
  excluded := (cs.map fun c => (c.name, exclusions q c)).filter fun e => !e.2.isEmpty
  decision := if (cs.map (·.name)).Nodup then decide q.objectives (survivors q cs) else .refused

/-! ## Theorems -/

theorem compare_chosen_mem :
    ∀ (ms : List Metric) (s : List Facts) {n : String} {d : Option Metric},
      compare ms s = .chosen n d → ∃ c ∈ s, c.name = n
  | [], _, _, _, h => by simp [compare] at h
  | m :: ms, s, n, d, h => by
    simp only [compare] at h
    split at h
    · cases h
    · split at h
      · next c hc =>
        cases h
        exact ⟨c, (List.mem_filter.1 (hc ▸ List.mem_singleton_self c)).1, rfl⟩
      · obtain ⟨c, hc, hn⟩ := compare_chosen_mem ms _ h
        exact ⟨c, (List.mem_filter.1 hc).1, hn⟩

theorem compare_ne_refused : ∀ (ms : List Metric) (s : List Facts), compare ms s ≠ .refused
  | [], _ => by simp [compare]
  | m :: ms, s => by
    simp only [compare]
    split
    · simp
    · split
      · simp
      · exact compare_ne_refused ms _

theorem decide_chosen_mem {ms : List Metric} {s : List Facts} {n : String} {d : Option Metric}
    (h : decide ms s = .chosen n d) : ∃ c ∈ s, c.name = n := by
  unfold decide at h
  split at h
  · cases h
  · next c => cases h; exact ⟨c, List.mem_singleton_self c, rfl⟩
  · exact compare_chosen_mem ms s h

theorem decide_refused_iff {ms : List Metric} {s : List Facts} :
    decide ms s = .refused ↔ s = [] := by
  unfold decide
  split
  · simp
  · simp
  · next h _ => simpa [compare_ne_refused] using h

/-- **No fallback.** A chosen name is the name of a candidate that was given, and that
candidate has no reason to be excluded. -/
theorem select_chosen_mem {q : QualityRequirement} {cs : List Facts} {n : String}
    {d : Option Metric} (h : (select q cs).decision = .chosen n d) :
    ∃ c ∈ cs, c.name = n ∧ exclusions q c = [] := by
  simp only [select] at h
  split at h
  · obtain ⟨c, hc, hn⟩ := decide_chosen_mem h
    obtain ⟨hmem, he⟩ := List.mem_filter.1 hc
    exact ⟨c, hmem, hn, List.isEmpty_iff.1 he⟩
  · cases h

/-- A candidate without a reason meets every hard constraint, with a value that is present,
and its claims meet the required guarantees. -/
theorem meets_of_exclusions_nil {q : QualityRequirement} {c : Facts} (h : exclusions q c = []) :
    (∀ b ∈ q.hard, c.Meets b) ∧ Assurance.check c.claims q.guarantees = .met := by
  unfold exclusions at h
  split at h
  · next hh =>
    refine ⟨fun b hb => ?_, ?_⟩
    · have := List.filterMap_eq_nil_iff.1 hh b hb
      unfold Facts.Meets
      cases hv : c.value? b.metric with
      | none => simp [hv] at this
      | some v => exact ⟨v, rfl, by simpa [hv] using this⟩
    · unfold guaranteeExclusions at h
      split at h
      · assumption
      · next f hf =>
        have hne := (Assurance.check_unmet_iff.1 hf).2
        cases f with
        | nil => exact absurd rfl hne
        | cons _ _ => simp at h
  · next hne => exact absurd h hne

/-- **A chosen candidate is admissible.** It meets every hard constraint, and its claims meet
the required guarantees. -/
theorem select_chosen_meets {q : QualityRequirement} {cs : List Facts} {n : String}
    {d : Option Metric} (h : (select q cs).decision = .chosen n d) :
    ∃ c ∈ cs, c.name = n ∧ (∀ b ∈ q.hard, c.Meets b) ∧
      Assurance.check c.claims q.guarantees = .met := by
  obtain ⟨c, hc, hn, he⟩ := select_chosen_mem h
  exact ⟨c, hc, hn, meets_of_exclusions_nil he⟩

/-- **When the selection refuses.** Exactly when a name occurs twice, or no candidate
survives. -/
theorem select_refused_iff {q : QualityRequirement} {cs : List Facts} :
    (select q cs).decision = .refused ↔ ¬ (cs.map (·.name)).Nodup ∨ survivors q cs = [] := by
  simp only [select]
  split
  · next hn => simp [decide_refused_iff, hn]
  · next hn => simp [hn]

/-- The record names every candidate, in the order given. -/
theorem select_considered (q : QualityRequirement) (cs : List Facts) :
    (select q cs).considered = cs.map (·.name) := rfl

/-- The record excludes exactly the candidates with a reason, each with all its reasons. -/
theorem select_excluded {q : QualityRequirement} {cs : List Facts} {e : String × List Exclusion} :
    e ∈ (select q cs).excluded ↔ ∃ c ∈ cs, e = (c.name, exclusions q c) ∧ exclusions q c ≠ [] := by
  simp only [select, List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, he⟩
    exact ⟨c, hc, rfl, by simpa using he⟩
  · rintro ⟨c, hc, rfl, he⟩
    exact ⟨⟨c, hc, rfl⟩, by simpa using he⟩

/-! ## Examples -/

namespace Example

/-- A proved bound of the error. -/
def maxError : Metric := { name := "maxError", lowerIsBetter := true }

/-- A static count of division and remainder operations, not a measurement of speed. -/
def divisions : Metric := { name := "divisions", lowerIsBetter := true }

def proven (id : String) : Assurance.Claim :=
  { id, status := .proven, evidence := "", scope := "", premises := [], assumptions := [] }

def direct : Facts :=
  { name := "direct", values := [(maxError, 0), (divisions, 1)], claims := [proven "realizes"] }

def split : Facts :=
  { name := "split", values := [(maxError, 0), (divisions, 3)], claims := [proven "realizes"] }

def fixed : Facts :=
  { name := "fixed", values := [(maxError, 2), (divisions, 0)], claims := [proven "realizes"] }

/-- `fixed` without its count of divisions. -/
def fixedUncounted : Facts := { fixed with values := [(maxError, 2)] }

/-- `split` with evidence from tests only. -/
def splitTested : Facts :=
  { split with claims := [{ proven "realizes" with status := .tested }] }

def realizesProven : Assurance.Profile := [{ claim := "realizes", required := .proven }]

def accuracyFirst : QualityRequirement :=
  { subject := "scale", hard := [], objectives := [maxError, divisions], guarantees := realizesProven }

def fewestDivisionsFirst : QualityRequirement :=
  { subject := "scale", hard := [{ metric := maxError, limit := 2 }],
    objectives := [divisions, maxError], guarantees := realizesProven }

def accuracyOnly : QualityRequirement := { accuracyFirst with objectives := [maxError] }

def exactOnly : QualityRequirement :=
  { fewestDivisionsFirst with hard := [{ metric := maxError, limit := 0 }] }

-- Accuracy first: `direct` and `split` are equal on the error, and the divisions separate them.
#guard select accuracyFirst [direct, split, fixed] ==
  { considered := ["direct", "split", "fixed"], excluded := [],
    decision := .chosen "direct" (some divisions) }

-- Fewest divisions first, with an error of at most 2.
#guard select fewestDivisionsFirst [direct, split, fixed] ==
  { considered := ["direct", "split", "fixed"], excluded := [],
    decision := .chosen "fixed" (some divisions) }

-- The order of the candidates does not decide.
#guard (select accuracyFirst [fixed, split, direct]).decision == .chosen "direct" (some divisions)
#guard (select fewestDivisionsFirst [split, fixed, direct]).decision == .chosen "fixed" (some divisions)

-- The error alone does not separate `direct` and `split`.
#guard (select accuracyOnly [direct, split, fixed]).decision == .tie ["direct", "split"]

-- A survivor without a value for a consulted objective.
#guard (select fewestDivisionsFirst [direct, split, fixedUncounted]).decision ==
  .undetermined ["direct", "split", "fixed"] divisions

-- A hard constraint excludes with the actual value, and the others are still compared.
#guard select exactOnly [direct, split, fixed] ==
  { considered := ["direct", "split", "fixed"],
    excluded := [("fixed", [.violates { metric := maxError, limit := 0 } 2])],
    decision := .chosen "direct" (some divisions) }

-- A candidate without a value for a bounded metric is excluded, not passed.
#guard select exactOnly [{ direct with values := [(divisions, 1)] }, split] ==
  { considered := ["direct", "split"], excluded := [("direct", [.missing maxError])],
    decision := .chosen "split" none }

-- Every candidate excluded: refused, with the reasons kept.
#guard select exactOnly [fixed, splitTested] ==
  { considered := ["fixed", "split"],
    excluded := [("fixed", [.violates { metric := maxError, limit := 0 } 2]),
      ("split", [.unmetGuarantee { claim := "realizes", required := .proven }])],
    decision := .refused }

-- Two candidates with one name: refused, whatever their values.
#guard select accuracyFirst [direct, { split with name := "direct" }] ==
  { considered := ["direct", "direct"], excluded := [], decision := .refused }

end Example

end Evidentc.Realization
