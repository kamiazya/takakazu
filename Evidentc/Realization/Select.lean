import Evident.Computation.Quality

/-!
# Selecting a candidate by a quality requirement

`select q cs` evaluates the quality requirement `q` (`Evident.Computation.Quality.Requirement`)
on the candidates `cs` and returns the record of the selection (`Quality.Record`). The order
is fixed:

0. a candidate whose values list a metric twice is excluded as ambiguous. `Facts.value?`
   reads the first entry, so without this the order of the entries would decide. Claims
   need no such step: `Assurance.check` reads every claim with a requirement's id, the
   weakest of them decides, and its verdict does not depend on their order
   (`Assurance.check_perm`, here `guaranteeExclusions_perm`). Two claims with one id are
   therefore the evaluator's matter, and this module adds no rule of its own for them;
1. a remaining candidate outside a hard constraint is excluded. A candidate without a value
   for a bounded metric is excluded as `missing`: an absent value never passes;
2. a remaining candidate whose claims do not meet the required guarantees is excluded. The
   verdict is that of `Evident.Verification.Assurance.check`, which is called and not
   redefined;
3. the candidates that are left, the survivors, are compared by the objectives in priority
   order: the first objective keeps the survivors with the best value, the next one compares
   only those, and so on until one is left. Each objective consulted leaves a `Quality.Step`
   in the record, with the best value and the names kept, so the record says where each
   survivor that was not chosen was dropped;
4. when no candidate survives, the decision is `refused`.

The record holds every candidate that was considered. For an excluded candidate it holds the
reasons of the first step that excludes it, and not those of later steps: a candidate
excluded at step 1 is not checked at step 2.

The decision is `chosen` only when the comparison leaves exactly one survivor. Survivors that
are equal on every objective give `tie`. When an objective has to be consulted and a survivor
still compared has no value for it, the decision is `undetermined`: the absent value is not
read as the best or the worst. An objective that is not consulted, because one survivor was
already left, needs no value. Candidates are told apart by their names, so when a name is
that of two candidates the decision is `duplicateNames`, whatever their values, and nothing is
compared.

A metric that occurs twice in the requirement does not change its meaning. A hard constraint
is applied for each of its occurrences, and a candidate must be within all of them. An
objective consulted a second time keeps every candidate still compared, as they are equal on
it: it adds a step to the record and separates nothing.

The position of a candidate in `cs`, the position of an entry among a candidate's values or
claims, and the spelling of a name are not compared anywhere. The lists in the record are in
the order of `cs`, and the reasons in the order of the requirement or of the entries.

## What is proved, and what is not

Proved: a chosen name is the name of a candidate of `cs` without any exclusion
(`select_chosen_mem`); that candidate is not ambiguous, meets every hard constraint, and its
claims meet the required guarantees (`select_chosen_meets`); on the first objective, a chosen
candidate has a value at least as good as that of every other survivor
(`select_chosen_best_first`); the decision is `refused` exactly when the names are distinct
and no candidate survives (`select_refused_iff`), and `duplicateNames` exactly when a name
occurs twice (`select_duplicateNames_iff`); the record lists every candidate
(`select_considered`) and exactly the candidates with a reason (`select_excluded`); the
reasons of step 2 are the same for every order of a candidate's claims
(`guaranteeExclusions_perm`).

Not proved here:

* that the decision is the same for every permutation of `cs` and of a candidate's values.
  The `#guard`s below check some permutations of the examples only. For a candidate's claims
  the invariance of step 2 is proved, and it is not carried through to `select` as a theorem;
* that a candidate's claims are complete. Step 2 calls `Assurance.check`, which reads the claims
  it is given; a candidate from which a refuting claim was left out is not detected here.
  Checking against an inventory of expected claims is the evaluator's `checkComplete`, which
  this selection does not call;
* that "not ambiguous" is the absence of a repeated metric as a `Nodup` statement.
  `select_chosen_meets` states `ambiguities c = []`, and no lemma relates it to `Nodup`;
* that every survivor other than the chosen one is strictly worse in the lexicographic order
  of the objectives consulted. Only the first objective is covered, and without strictness.

## The examples

The examples at the end use three metrics. `maxError` is a proved bound of the error.
`divisions` is a static count of division and remainder operations in the implementation's
text: it is not a measurement of speed, and "fewest divisions first" below is not "fastest
first". `inputBits`, where more is better, is the width of the inputs served.
-/

namespace Evidentc.Realization

open Evident.Computation Evident.Verification
open Evident.Computation.Quality (Metric Bound Facts Exclusion Step Decision Record)

/-- The elements that occur twice or more, each once, in the order of their first
occurrence. -/
def repeated {α : Type} [BEq α] (l : List α) : List α :=
  (l.filter fun a => l.count a > 1).eraseDups

/-- Step 0: the metrics the candidate lists twice. -/
def ambiguities (c : Facts) : List Exclusion :=
  (repeated (c.values.map (·.1))).map .ambiguousValue

/-- Step 1: the reasons from the hard constraints, in their order. -/
def hardExclusions (q : Quality.Requirement) (c : Facts) : List Exclusion :=
  q.hard.filterMap fun b =>
    match c.value? b.metric with
    | none => some (.missing b.metric)
    | some v => if b.admits v then none else some (.violates b v)

/-- Step 2: the reasons from the required guarantees, as `Assurance.check` reports them. -/
def guaranteeExclusions (q : Quality.Requirement) (c : Facts) : List Exclusion :=
  match Assurance.check c.claims q.guarantees with
  | .met => []
  | .unmet failing => failing.map .unmetGuarantee

/-- The reasons to exclude a candidate: those of the first of the steps 0, 1 and 2 that has
any. -/
def exclusions (q : Quality.Requirement) (c : Facts) : List Exclusion :=
  match ambiguities c with
  | [] =>
    match hardExclusions q c with
    | [] => guaranteeExclusions q c
    | reasons => reasons
  | reasons => reasons

/-- The candidates without a reason to exclude them. -/
def survivors (q : Quality.Requirement) (cs : List Facts) : List Facts :=
  cs.filter fun c => (exclusions q c).isEmpty

/-- The best of the values for the metric. For no value it is `0`, which only
`compareByObjectives` on no candidate reads. -/
def best (m : Metric) (vs : List Nat) : Nat :=
  (if m.lowerIsBetter then vs.min? else vs.max?).getD 0

/-- Step 3: each objective keeps the candidates with its best value. It returns the steps
taken and the decision. `decideSurvivors` calls it on two candidates or more; on no candidate
it returns `tie []`; on one candidate it returns that candidate as chosen when an objective has
a value for it, `undetermined` when a value is missing, and the tie of that candidate when
there is no objective. -/
def compareByObjectives : List Metric → List Facts → List Step × Decision
  | [], s => ([], .tie (s.map (·.name)))
  | m :: ms, s =>
    if s.all (fun c => (c.value? m).isSome) then
      let b := best m (s.filterMap (·.value? m))
      let kept := s.filter fun c => c.value? m == some b
      let step : Step := { metric := m, best := b, kept := kept.map (·.name) }
      match kept with
      | [c] => ([step], .chosen c.name (some m))
      | _ => (step :: (compareByObjectives ms kept).1, (compareByObjectives ms kept).2)
    else ([], .undetermined (s.map (·.name)) m)

/-- Steps 3 and 4 on the survivors. -/
def decideSurvivors (objectives : List Metric) : List Facts → List Step × Decision
  | [] => ([], .refused)
  | [c] => ([], .chosen c.name none)
  | s => compareByObjectives objectives s

/-- The comparison and the decision: none of the candidates is compared when a name is that
of two of them. -/
def outcome (q : Quality.Requirement) (cs : List Facts) : List Step × Decision :=
  if (cs.map (·.name)).Nodup then decideSurvivors q.objectives (survivors q cs)
  else ([], .duplicateNames (repeated (cs.map (·.name))))

/-- The selection. -/
def select (q : Quality.Requirement) (cs : List Facts) : Record where
  subject := q.subject
  considered := cs.map (·.name)
  excluded := (cs.map fun c => (c.name, exclusions q c)).filter fun e => !e.2.isEmpty
  comparison := (outcome q cs).1
  decision := (outcome q cs).2

/-! ## Theorems -/

/-- The reasons of step 2 do not depend on the order of the candidate's claims. -/
theorem guaranteeExclusions_perm {q : Quality.Requirement} {c c' : Facts}
    (h : c.claims.Perm c'.claims) : guaranteeExclusions q c = guaranteeExclusions q c' := by
  unfold guaranteeExclusions
  rw [Assurance.check_perm h]

/-- `c` is at least as good as `c'` on `m`, both with a value. -/
def AtLeastAsGood (m : Metric) (c c' : Facts) : Prop :=
  ∃ v v', c.value? m = some v ∧ c'.value? m = some v' ∧
    if m.lowerIsBetter then v ≤ v' else v' ≤ v

theorem compareByObjectives_chosen_mem :
    ∀ (ms : List Metric) (s : List Facts) {n : String} {d : Option Metric},
      (compareByObjectives ms s).2 = .chosen n d → ∃ c ∈ s, c.name = n
  | [], _, _, _, h => by simp [compareByObjectives] at h
  | m :: ms, s, n, d, h => by
    simp only [compareByObjectives] at h
    split at h
    · split at h
      · next c hc =>
        cases h
        exact ⟨c, (List.mem_filter.1 (hc ▸ List.mem_singleton_self c)).1, rfl⟩
      · obtain ⟨c, hc, hn⟩ := compareByObjectives_chosen_mem ms _ h
        exact ⟨c, (List.mem_filter.1 hc).1, hn⟩
    · cases h

theorem compareByObjectives_ne_refused :
    ∀ (ms : List Metric) (s : List Facts), (compareByObjectives ms s).2 ≠ .refused
  | [], _ => by simp [compareByObjectives]
  | m :: ms, s => by
    simp only [compareByObjectives]
    split
    · split
      · simp
      · exact compareByObjectives_ne_refused ms _
    · simp

theorem compareByObjectives_ne_duplicateNames :
    ∀ (ms : List Metric) (s : List Facts) (ns : List String),
      (compareByObjectives ms s).2 ≠ .duplicateNames ns
  | [], _, _ => by simp [compareByObjectives]
  | m :: ms, s, ns => by
    simp only [compareByObjectives]
    split
    · split
      · simp
      · exact compareByObjectives_ne_duplicateNames ms _ ns
    · simp

/-- The best value is at least as good as every value. -/
theorem best_spec (m : Metric) {vs : List Nat} {v : Nat} (hv : v ∈ vs) :
    if m.lowerIsBetter then best m vs ≤ v else v ≤ best m vs := by
  unfold best
  cases hm : m.lowerIsBetter with
  | true =>
    simp only [ite_true]
    cases h : vs.min? with
    | none => simp [List.min?_eq_none_iff.1 h] at hv
    | some b => exact (List.min?_eq_some_iff.1 h).2 v hv
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases h : vs.max? with
    | none => simp [List.max?_eq_none_iff.1 h] at hv
    | some b => exact (List.max?_eq_some_iff.1 h).2 v hv

/-- A candidate chosen by the comparison is at least as good, on the first objective, as
every candidate compared. -/
theorem compareByObjectives_chosen_best_first {m : Metric} {ms : List Metric} {s : List Facts}
    {n : String} {d : Option Metric} (h : (compareByObjectives (m :: ms) s).2 = .chosen n d) :
    ∃ c ∈ s, c.name = n ∧ ∀ c' ∈ s, AtLeastAsGood m c c' := by
  simp only [compareByObjectives] at h
  split at h
  · next hall =>
    have key :
        ∀ c ∈ s.filter (fun c => c.value? m == some (best m (s.filterMap (·.value? m)))),
          ∀ c' ∈ s, AtLeastAsGood m c c' := by
      intro c hc c' hc'
      have hcv : c.value? m = some (best m (s.filterMap (·.value? m))) := by
        simpa using (List.mem_filter.1 hc).2
      have hsome := List.all_eq_true.1 hall c' hc'
      cases hv' : c'.value? m with
      | none => simp [hv'] at hsome
      | some v' =>
        exact ⟨_, v', hcv, hv', best_spec m (List.mem_filterMap.2 ⟨c', hc', hv'⟩)⟩
    split at h
    · next c hc =>
      cases h
      have hmem := hc ▸ List.mem_singleton_self c
      exact ⟨c, (List.mem_filter.1 hmem).1, rfl, key c hmem⟩
    · obtain ⟨c, hc, hn⟩ := compareByObjectives_chosen_mem ms _ h
      exact ⟨c, (List.mem_filter.1 hc).1, hn, key c hc⟩
  · cases h

theorem decideSurvivors_chosen_mem {ms : List Metric} {s : List Facts} {n : String}
    {d : Option Metric} (h : (decideSurvivors ms s).2 = .chosen n d) : ∃ c ∈ s, c.name = n := by
  unfold decideSurvivors at h
  split at h
  · cases h
  · next c => cases h; exact ⟨c, List.mem_singleton_self c, rfl⟩
  · exact compareByObjectives_chosen_mem ms s h

theorem decideSurvivors_refused_iff {ms : List Metric} {s : List Facts} :
    (decideSurvivors ms s).2 = .refused ↔ s = [] := by
  unfold decideSurvivors
  split
  · simp
  · simp
  · next h _ => simpa [compareByObjectives_ne_refused] using h

theorem decideSurvivors_ne_duplicateNames (ms : List Metric) (s : List Facts)
    (ns : List String) : (decideSurvivors ms s).2 ≠ .duplicateNames ns := by
  unfold decideSurvivors
  split
  · simp
  · simp
  · exact compareByObjectives_ne_duplicateNames ms s ns

/-- **No fallback.** A chosen name is the name of a candidate that was given, and that
candidate has no reason to be excluded. -/
theorem select_chosen_mem {q : Quality.Requirement} {cs : List Facts} {n : String}
    {d : Option Metric} (h : (select q cs).decision = .chosen n d) :
    ∃ c ∈ cs, c.name = n ∧ exclusions q c = [] := by
  simp only [select, outcome] at h
  split at h
  · obtain ⟨c, hc, hn⟩ := decideSurvivors_chosen_mem h
    obtain ⟨hmem, he⟩ := List.mem_filter.1 hc
    exact ⟨c, hmem, hn, List.isEmpty_iff.1 he⟩
  · cases h

/-- A candidate without a reason is not ambiguous, meets every hard constraint with a value
that is present, and its claims meet the required guarantees. -/
theorem meets_of_exclusions_nil {q : Quality.Requirement} {c : Facts}
    (h : exclusions q c = []) :
    ambiguities c = [] ∧ (∀ b ∈ q.hard, c.Meets b) ∧
      Assurance.check c.claims q.guarantees = .met := by
  unfold exclusions at h
  split at h
  · next ha =>
    refine ⟨ha, ?_⟩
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
  · next hne => exact absurd h hne

/-- **A chosen candidate is admissible.** It is not ambiguous, it meets every hard constraint,
and its claims meet the required guarantees. -/
theorem select_chosen_meets {q : Quality.Requirement} {cs : List Facts} {n : String}
    {d : Option Metric} (h : (select q cs).decision = .chosen n d) :
    ∃ c ∈ cs, c.name = n ∧ ambiguities c = [] ∧ (∀ b ∈ q.hard, c.Meets b) ∧
      Assurance.check c.claims q.guarantees = .met := by
  obtain ⟨c, hc, hn, he⟩ := select_chosen_mem h
  exact ⟨c, hc, hn, meets_of_exclusions_nil he⟩

/-- **A chosen candidate is best on the first objective.** Every other survivor has a value
for it, and that value is not better. Strictness and the later objectives are not stated. -/
theorem select_chosen_best_first {q : Quality.Requirement} {cs : List Facts} {n : String}
    {d : Option Metric} {m : Metric} {ms : List Metric} (hq : q.objectives = m :: ms)
    (h : (select q cs).decision = .chosen n d) :
    ∃ c ∈ survivors q cs, c.name = n ∧
      ∀ c' ∈ survivors q cs, c' = c ∨ AtLeastAsGood m c c' := by
  simp only [select, outcome] at h
  split at h
  · unfold decideSurvivors at h
    split at h
    · cases h
    · next c hs =>
      cases h
      rw [hs]
      exact ⟨c, List.mem_singleton_self c, rfl, fun c' hc' => .inl (List.mem_singleton.1 hc')⟩
    · rw [hq] at h
      obtain ⟨c, hc, hn, hbest⟩ := compareByObjectives_chosen_best_first h
      exact ⟨c, hc, hn, fun c' hc' => .inr (hbest c' hc')⟩
  · cases h

/-- **When the selection refuses.** Exactly when the names are distinct and no candidate
survives. -/
theorem select_refused_iff {q : Quality.Requirement} {cs : List Facts} :
    (select q cs).decision = .refused ↔ (cs.map (·.name)).Nodup ∧ survivors q cs = [] := by
  simp only [select, outcome]
  split
  · next hn => simp [decideSurvivors_refused_iff, hn]
  · next hn => simp [hn]

/-- **When the names are not distinct.** The decision is `duplicateNames`, with the names that
occur twice or more, exactly when a name is that of two candidates. -/
theorem select_duplicateNames_iff {q : Quality.Requirement} {cs : List Facts}
    {ns : List String} :
    (select q cs).decision = .duplicateNames ns ↔
      ¬ (cs.map (·.name)).Nodup ∧ ns = repeated (cs.map (·.name)) := by
  simp only [select, outcome]
  split
  · next hn => simp [decideSurvivors_ne_duplicateNames, hn]
  · next hn => simp [hn, eq_comm]

/-- The record names every candidate, in the order given. -/
theorem select_considered (q : Quality.Requirement) (cs : List Facts) :
    (select q cs).considered = cs.map (·.name) := rfl

/-- The record excludes exactly the candidates with a reason, each with the reasons of the
first step that excludes it. -/
theorem select_excluded {q : Quality.Requirement} {cs : List Facts}
    {e : String × List Exclusion} :
    e ∈ (select q cs).excluded ↔
      ∃ c ∈ cs, e = (c.name, exclusions q c) ∧ exclusions q c ≠ [] := by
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

/-- The width of the inputs served: more is better. -/
def inputBits : Metric := { name := "inputBits", lowerIsBetter := false }

def proven (id : String) : Assurance.Claim :=
  { id, status := .proven, evidence := "", scope := "", premises := [], assumptions := [] }

def direct : Facts :=
  { name := "direct", values := [(maxError, 0), (divisions, 1), (inputBits, 29)],
    claims := [proven "realizes"] }

def split : Facts :=
  { name := "split", values := [(maxError, 0), (divisions, 3), (inputBits, 32)],
    claims := [proven "realizes"] }

def fixed : Facts :=
  { name := "fixed", values := [(maxError, 2), (divisions, 0), (inputBits, 16)],
    claims := [proven "realizes"] }

/-- `fixed` without its count of divisions. -/
def fixedUncounted : Facts := { fixed with values := [(maxError, 2), (inputBits, 16)] }

/-- `split` with evidence from tests only. -/
def splitTested : Facts :=
  { split with claims := [{ proven "realizes" with status := .tested }] }

def realizesProven : Assurance.Profile := [{ claim := "realizes", required := .proven }]

def accuracyFirst : Quality.Requirement :=
  { subject := "scale", hard := [], objectives := [maxError, divisions],
    guarantees := realizesProven }

def fewestDivisionsFirst : Quality.Requirement :=
  { subject := "scale", hard := [{ metric := maxError, limit := 2 }],
    objectives := [divisions, maxError], guarantees := realizesProven }

def accuracyOnly : Quality.Requirement := { accuracyFirst with objectives := [maxError] }

def exactOnly : Quality.Requirement :=
  { fewestDivisionsFirst with hard := [{ metric := maxError, limit := 0 }] }

def widestFirst : Quality.Requirement := { accuracyFirst with objectives := [inputBits] }

def atLeast30Bits : Quality.Requirement :=
  { accuracyFirst with hard := [{ metric := inputBits, limit := 30 }] }

-- Accuracy first. `fixed` is dropped by the error, and `split` by the divisions.
#guard select accuracyFirst [direct, split, fixed] ==
  { subject := "scale", considered := ["direct", "split", "fixed"], excluded := [],
    comparison := [{ metric := maxError, best := 0, kept := ["direct", "split"] },
      { metric := divisions, best := 1, kept := ["direct"] }],
    decision := .chosen "direct" (some divisions) }

-- Fewest divisions first, with an error of at most 2.
#guard select fewestDivisionsFirst [direct, split, fixed] ==
  { subject := "scale", considered := ["direct", "split", "fixed"], excluded := [],
    comparison := [{ metric := divisions, best := 0, kept := ["fixed"] }],
    decision := .chosen "fixed" (some divisions) }

-- The order of the candidates does not decide.
#guard (select accuracyFirst [fixed, split, direct]).decision ==
  .chosen "direct" (some divisions)
#guard (select fewestDivisionsFirst [split, fixed, direct]).decision ==
  .chosen "fixed" (some divisions)

-- The error alone does not separate `direct` and `split`.
#guard select accuracyOnly [direct, split, fixed] ==
  { subject := "scale", considered := ["direct", "split", "fixed"], excluded := [],
    comparison := [{ metric := maxError, best := 0, kept := ["direct", "split"] }],
    decision := .tie ["direct", "split"] }

-- An objective that occurs twice separates nothing the second time: still a tie.
#guard select { accuracyOnly with objectives := [maxError, maxError] } [direct, split, fixed] ==
  { subject := "scale", considered := ["direct", "split", "fixed"], excluded := [],
    comparison := [{ metric := maxError, best := 0, kept := ["direct", "split"] },
      { metric := maxError, best := 0, kept := ["direct", "split"] }],
    decision := .tie ["direct", "split"] }

-- A hard constraint that occurs twice excludes as it does once, with a reason for each.
#guard (select { exactOnly with hard := exactOnly.hard ++ exactOnly.hard }
    [direct, split, fixed]).decision == (select exactOnly [direct, split, fixed]).decision

-- A survivor without a value for a consulted objective.
#guard (select fewestDivisionsFirst [direct, split, fixedUncounted]).decision ==
  .undetermined ["direct", "split", "fixed"] divisions

-- Where more is better, the largest value is the best, and a bound is a lower bound.
#guard select widestFirst [direct, split, fixed] ==
  { subject := "scale", considered := ["direct", "split", "fixed"], excluded := [],
    comparison := [{ metric := inputBits, best := 32, kept := ["split"] }],
    decision := .chosen "split" (some inputBits) }
#guard select atLeast30Bits [direct, split, fixed] ==
  { subject := "scale", considered := ["direct", "split", "fixed"],
    excluded := [("direct", [.violates { metric := inputBits, limit := 30 } 29]),
      ("fixed", [.violates { metric := inputBits, limit := 30 } 16])],
    comparison := [], decision := .chosen "split" none }

-- A hard constraint excludes with the actual value, and the others are still compared.
#guard select exactOnly [direct, split, fixed] ==
  { subject := "scale", considered := ["direct", "split", "fixed"],
    excluded := [("fixed", [.violates { metric := maxError, limit := 0 } 2])],
    comparison := [{ metric := divisions, best := 1, kept := ["direct"] }],
    decision := .chosen "direct" (some divisions) }

-- A candidate without a value for a bounded metric is excluded, not passed.
#guard select exactOnly [{ direct with values := [(divisions, 1)] }, split] ==
  { subject := "scale", considered := ["direct", "split"],
    excluded := [("direct", [.missing maxError])],
    comparison := [], decision := .chosen "split" none }

-- Every candidate excluded: refused. `fixed` is excluded at step 1 and `split` at step 2.
#guard select exactOnly [fixed, splitTested] ==
  { subject := "scale", considered := ["fixed", "split"],
    excluded := [("fixed", [.violates { metric := maxError, limit := 0 } 2]),
      ("split", [.unmetGuarantee { claim := "realizes", required := .proven }])],
    comparison := [], decision := .refused }

-- Two candidates with one name: nothing is compared, whatever their values.
#guard select accuracyFirst [direct, { split with name := "direct" }, fixed] ==
  { subject := "scale", considered := ["direct", "direct", "fixed"], excluded := [],
    comparison := [], decision := .duplicateNames ["direct"] }

/-- `direct` with two entries for the error, in the order given. -/
def twoErrors (first second : Nat) : Facts :=
  { direct with values := [(maxError, first), (maxError, second), (divisions, 1)] }

-- A metric listed twice excludes the candidate, in either order of its entries: the first
-- entry would pass the bound in one order and violate it in the other.
#guard select exactOnly [twoErrors 0 9, split] ==
  { subject := "scale", considered := ["direct", "split"],
    excluded := [("direct", [.ambiguousValue maxError])],
    comparison := [], decision := .chosen "split" none }
#guard select exactOnly [twoErrors 9 0, split] == select exactOnly [twoErrors 0 9, split]

/-- `direct` with two claims of one id, in the order given. -/
def twoClaims (first second : Assurance.Status) : Facts :=
  { direct with claims := [{ proven "realizes" with status := first },
      { proven "realizes" with status := second }] }

-- Two claims with one id: the evaluator reads both and the weaker decides, in either order.
#guard select accuracyFirst [twoClaims .proven .tested, split] ==
  { subject := "scale", considered := ["direct", "split"],
    excluded := [("direct", [.unmetGuarantee { claim := "realizes", required := .proven }])],
    comparison := [], decision := .chosen "split" none }
#guard select accuracyFirst [twoClaims .tested .proven, split] ==
  select accuracyFirst [twoClaims .proven .tested, split]

-- Two claims with one id that both meet the guarantee do not exclude the candidate.
#guard (select accuracyFirst [twoClaims .proven .proven, split]).decision ==
  .chosen "direct" (some divisions)

end Example

end Evidentc.Realization
