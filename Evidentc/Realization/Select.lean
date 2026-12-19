import Evident.Computation.Quality
import Evident.Verification.Assurance

/-!
# Selecting a candidate by a quality requirement, with the record of the selection

`selectWith p q cs` evaluates the quality requirement `q`
(`Evident.Computation.Quality.Requirement`) on the candidates `cs`, with the evidence for
each judged by the assurance model under the one profile `p`, and returns the record of the
selection (`Selection.Record`). It is the one entry of this module that selects. The
requirement is the target-independent statement of what is asked, and lives in
Evident. What
is known of a candidate, the run of the selection and its record are the compiler's, and live
here, in the namespace `Evidentc.Realization.Selection`:

* `Selection.Candidate`, a candidate as it is given: its name, its values and the claims at
  hand for it;
* `Selection.Facts`, what is known of one candidate: its name, its values, and the verdict of
  the assurance model on it, with `Selection.Facts.value?` and `Selection.Facts.Meets`.
  `Candidate.facts p` computes it with `Assurance.check` for the profile `p`;
* `Selection.Exclusion`, `Selection.Step`, `Selection.Decision` and `Selection.Record`, the
  result of a selection: the profile the verdicts were computed under, the candidates that
  were considered, each excluded candidate with its reasons, the comparison of the others
  objective by objective, and the decision;
* `Selection.Admitted p q`, a candidate together with the proof that the check under `p` and
  `q` gives no reason to exclude it, and `admitted p q cs`, the admitted candidates of `cs`.

**One path for evidence.** This module interprets no claim and compares no status. Whether
the evidence at hand meets what is required of a candidate is decided by the assurance model,
`Evident.Verification.Assurance.check`, and the selection reads its verdict
(`Facts.assurance`, an `Assurance.Verdict`). It excludes every candidate whose verdict is not
`met`, and records the failing requirements that the verdict states
(`Exclusion.unmetAssurance`). A verdict `unmet` that states no failing requirement excludes
as well (`assuranceExclusions_eq_nil_iff`): only `met` passes.

**The verdict is computed, never given.** `selectWith` takes the assurance profile once, and
each candidate with its claims. It calls `Assurance.check` on each candidate's own claims for
that one profile, so every candidate is judged under the same requirements, no verdict is
supplied by the caller, and the record states the profile (`Record.profile`). A candidate
(`Selection.Candidate`) has no field for a verdict. An empty profile requires nothing, and
`selectWith` with it accepts a candidate without any claim: the record then states the empty
profile.

**What the evidence is about.** A requirement of the profile states the id of a claim, its
level, what the claim is about (`Assurance.Requirement.subject`) and the input range it is
asked over (`Assurance.Requirement.domain`). Which claims of a candidate count for it is
decided by `Assurance.check` and by nothing here: a claim with the id about another subject,
or about none when one is asked, is not read, and a claim whose range the model's test does
not place around the asked range does not support. So a candidate that is chosen has, for
every requirement of the profile, a claim of its own with the id and the subject of the
requirement, over a range that covers the asked one, at the level and without an assumption
(`selectWith_chosen_supported`), and a candidate with a reason to exclude it is never chosen,
whatever the other candidates are (`selectWith_excluded_not_chosen`). The subject and the
range are those of the profile, the same for every candidate: this module does not derive a
subject from a candidate, and that the claims listed for a candidate were issued for that
candidate is the caller's statement. Whether the claims given for a candidate are complete
is not decided here.

**The comparison on given verdicts is internal.** The comparison that `selectWith` runs
(`select`, with `selectSorted`, `survivors`, `decideSurvivors` and `compareByObjectives`)
takes `Selection.Facts`, whose verdict is a field: called directly, a hand-written `met`
would pass step 2 (pinned in the examples below, inside this module). These five functions
and the theorems about them are `private`. What that enforces, and what it does not:

* a `private` declaration is not in scope by its name in another module: a call of `select`
  outside this file does not elaborate (`Evidentc.Realization.SelectControls`, where the
  error is pinned). This is a rule of name resolution, per module. It is not a rule of the
  kernel: the constants are in the environment under a private name, a metaprogram can refer
  to them (the same module pins that the name exists), and code in this file can call them;
* `Selection.Facts` and the functions that give the reasons (`exclusions` and its three
  steps) are public, because the theorems are stated with them. Another module can therefore
  write its own comparison over `Selection.Facts`. Nothing here prevents that, and such a
  function is not this module's selection;
* `Selection.Record` is plain data with a public constructor: a record written by hand is a
  value of the type. A record is evidence of a selection only as the value of `selectWith`.

**Room for another strategy.** `Selection.Admitted p q` is the type for a selection strategy
other than the comparison above, as an optimisation over the checked candidates: its values
hold the proof that `exclusions q (candidate.facts p) = []`, so this is enforced by the
kernel and not by the privacy of a name. In any module, a value of `Selection.Admitted p q`
exists only for a candidate that is not ambiguous, meets every hard constraint, and whose own
claims meet `p` by `Assurance.check` (`Selection.Admitted.meets`). A function from
`List (Selection.Admitted p q)` can therefore choose only among candidates that pass the
check under `p` and `q`, however it chooses. `admitted p q cs` gives exactly the candidates
of `cs` that pass (`mem_admitted`), and the candidate `selectWith` chooses is one of them
(`selectWith_chosen_admitted`). No strategy is defined here.

The order is fixed:

* the names of the candidates must be distinct: candidates are told apart by their names, so
  when a name is that of two candidates the decision is `duplicateNames`, whatever their
  values, and nothing is evaluated or compared;
* the candidates are put in the order of their names. Every list of the record is in that
  order, so the record does not depend on the order in which the candidates were given
  (`selectWith_perm`);

0. a candidate whose values list a metric twice is excluded as ambiguous. `Facts.value?`
   reads the first entry, so without this the order of the entries would decide;
1. a remaining candidate outside a hard constraint is excluded. A candidate without a value
   for a bounded metric is excluded as `missing`: an absent value never passes, and is never
   read as `0`;
2. a remaining candidate whose assurance verdict is not `met` is excluded, with the verdict's
   failing requirements;
3. the candidates that are left, the survivors, are compared by the objectives in priority
   order: the first objective keeps the survivors with the best value, the next one compares
   only those, and so on until one is left. Each objective consulted leaves a
   `Selection.Step` in the record, with the best value and the names kept, so the record says
   where each survivor that was not chosen was dropped;
4. survivors that are equal on every objective are a tie. The requirement's tie rule decides:
   `refuse`, the default, gives the decision `tie` and no candidate; `leastName` gives
   `tieBroken`, with the least name and the names that were tied;
5. when no candidate survives, the decision is `refused`.

For an excluded candidate the record holds the reasons of the first step that excludes it,
and not those of later steps.

The decision is `chosen` only when the comparison leaves exactly one survivor, and
`tieBroken` only when the requirement states the rule. When an objective has to be consulted
and a survivor still compared has no value for it, the decision is `undetermined`: the absent
value is not read as the best or the worst. An objective that is not consulted, because one
survivor was already left, needs no value.

A metric that occurs twice in the requirement does not change its meaning. A hard constraint
is applied for each of its occurrences, and a candidate must be within all of them. An
objective consulted a second time keeps every candidate still compared, as they are equal on
it: it adds a step to the record and separates nothing. A metric is its name together with
its direction, so a candidate may list two metrics with one name and opposite directions.

## What is proved, and what is not

Proved, for `selectWith`: the record states the profile (`selectWith_profile`); a chosen
name is the name of a candidate that was given, without any exclusion
(`selectWith_chosen_mem`); that candidate is not ambiguous, meets every hard constraint, and
its own claims meet the one profile by the verdict of `Assurance.check`
(`selectWith_chosen_meets`, from `Candidate.meets_of_exclusions_nil`), with, for every
requirement of the profile, a claim that supports it (`selectWith_chosen_supported`); a
candidate whose claims do not meet the profile has a reason to exclude it
(`Candidate.excluded_of_unmet`), and a candidate with a reason is neither chosen nor the name
that a tie rule chose (`selectWith_excluded_not_chosen`); on the first objective, a chosen
candidate has a value at least as good as that of every other candidate without an exclusion
(`selectWith_chosen_best_first`); a decision `tieBroken` occurs only under the rule
`leastName`, its name is the least of the tied names, and each tied name is that of a
candidate whose claims meet the profile (`selectWith_tieBroken`,
`selectWith_tie_not_broken`); the decision is `refused` exactly when the names are distinct
and every candidate has a reason (`selectWith_refused_iff`), and `duplicateNames` exactly
when a name occurs twice (`selectWith_duplicateNames_iff`); the record lists every candidate
(`selectWith_considered`) and, for distinct names, exactly the candidates with a reason
(`selectWith_excluded`); the record is the same for every permutation of the candidates
(`selectWith_perm`) and for every order of the claims of each candidate
(`selectWith_claims_perm`, from `Assurance.check_perm`).

The statements on the order of the candidates, the chosen name, its admissibility, the first
objective, the tie, the refusal, the duplicate names, the names considered and the exclusions
are each the statement of a private theorem about `select` (`select_perm`,
`select_chosen_mem`, `select_chosen_meets`, `select_chosen_best_first`, `select_tieBroken`,
`select_tie_not_broken`, `select_refused_iff`, `select_duplicateNames_iff`,
`select_considered`, `select_excluded`), read for the verdicts that `Assurance.check` gives. Also
proved, about the reasons: only a verdict `met` passes step 2
(`assuranceExclusions_eq_nil_iff`), and when a candidate's verdict is that of
`Assurance.check`, the reasons of step 2 are the same for every order of the claims it was
computed from (`assuranceExclusions_check_perm`).

Not proved here:

* that the names of a broken tie are two or more, and that the candidates they name are equal
  on every objective. `selectWith_tieBroken` states that the chosen name is the least of the
  names listed and that each is an admissible candidate, and no more. With no objective, every
  survivor is tied, and the rule `leastName` then chooses by the name alone (pinned below);
* that a single survivor has a value for any objective. It is chosen without a comparison
  (pinned below);

* that the decision is the same for every permutation of a candidate's values. The `#guard`s
  below check some permutations of the examples only;
* that the claims given are complete: `selectWith` calls `Assurance.check`, not the check
  against an inventory, so a candidate from which a refuting claim was left out is not
  detected;
* that a claim listed for a candidate was issued for that candidate, or that a requirement
  asks a level that establishes something: the profile is passed to the assurance model as
  it is written, and a requirement for `refuted` or `unknown` is met as that model says;
* that "not ambiguous" is the absence of a repeated metric as a `Nodup` statement.
  `selectWith_chosen_meets` states `ambiguities (c.facts p) = []`, and no lemma relates it
  to `Nodup`;
* that every survivor other than the chosen one is strictly worse in the lexicographic order
  of the objectives consulted. Only the first objective is covered, and without strictness.

## Statements that changed

Relative to the first version of this module, where a candidate carried its claims, the
requirement carried the profile, and `select` called `Assurance.check` itself:

* `select_chosen_meets` and `meets_of_exclusions_nil`: the third conjunct was
  `Assurance.check c.claims q.guarantees = .met`, and is `c.assurance = .met`. The earlier
  statement, with the one profile, is now `selectWith_chosen_meets` and
  `Candidate.meets_of_exclusions_nil`;
* `guaranteeExclusions_perm` is removed with step 2 of the earlier `select`. What replaces it
  is `selectWith_claims_perm`, which is stronger: the whole record, and not only the reasons
  of one step, is the same for every order of a candidate's claims.
  `assuranceExclusions_check_perm` is the earlier statement on a verdict of `Assurance.check`;
* `select_considered`: was the equality `considered = cs.map (·.name)`, and is a permutation,
  since the record is in the order of the names;
* `select_excluded`: has the added hypothesis that the names are distinct. When a name is
  repeated the record lists no exclusion, where it listed them before; the decision is
  `duplicateNames` in both versions;
* `select_duplicateNames_iff`: the names are those repeated in the list of names in order,
  `repeated (sortNames (cs.map (·.name)))`, and were `repeated (cs.map (·.name))`;
* `select_refused_iff`, `select_chosen_mem` and `select_chosen_best_first` are unchanged in
  statement.

Relative to the second version, where `select` was a public entry beside `selectWith`:

* `select`, `selectSorted`, `survivors`, `decideSurvivors` and `compareByObjectives`, and the
  theorems about them, are private. Each statement above about `select` holds as before, as a
  private theorem, and has a public form about `selectWith`, where the candidates are
  `Selection.Candidate`s, the facts are `c.facts p`, and "survivor" is written
  `exclusions q (c.facts p) = []`. `select_profile` (`select` states no profile) is private
  with it;
* new: `selectWith_chosen_supported`, `Candidate.excluded_of_unmet`,
  `selectWith_excluded_not_chosen`, and `Selection.Admitted` with `admitted`,
  `Selection.Admitted.meets`, `mem_admitted` and `selectWith_chosen_admitted`.

## The examples

The examples at the end use three metrics. `maxError` is a proved bound of the error, the
accuracy of a candidate as a metric. `divisions` is a static count of division and remainder
operations in the implementation's text: it is not a measurement of speed, and "fewest
divisions first" below is not "fastest first". `inputBits`, where more is better, is the
width of the inputs served. The examples go through `selectWith` with one profile,
`realizesProven`, so each negative control on evidence is shown from the claims to the
record. The examples of `select` alone are marked as such: they are written here because
`select` cannot be called from another module. The controls on what a claim is about, on
its range, and on what another module can reach are in `Evidentc.Realization.SelectControls`.
-/

namespace Evidentc.Realization

open Evident.Computation Evident.Verification
open Evident.Computation.Quality (Metric Bound TieRule)

namespace Selection

/-- What is known of one candidate. -/
structure Facts where
  name : String
  /-- The known values, one entry for a metric. -/
  values : List (Metric × Nat)
  /-- The verdict of the assurance model on the evidence for this candidate. -/
  assurance : Assurance.Verdict
  deriving Repr

/-- The value of the metric, when it is known: that of its first entry. -/
def Facts.value? (c : Facts) (m : Metric) : Option Nat :=
  (c.values.find? (·.1 == m)).map (·.2)

/-- The candidate has a value for the bound's metric, and the value is within the bound. -/
def Facts.Meets (c : Facts) (b : Bound) : Prop :=
  ∃ v, c.value? b.metric = some v ∧ b.admits v = true

/-- Why a candidate was excluded. -/
inductive Exclusion where
  /-- Its values list the metric `m` twice, so its value would depend on their order. -/
  | ambiguousValue (m : Metric)
  /-- Its value `actual` is outside the bound. -/
  | violates (b : Bound) (actual : Nat)
  /-- It has no value for a bounded metric. -/
  | missing (m : Metric)
  /-- The assurance model's verdict on it is `unmet`, with the failing requirements that the
  verdict states. -/
  | unmetAssurance (failing : List Assurance.Requirement)
  deriving DecidableEq, Repr

/-- One step of the comparison: the objective that was consulted, the best value among the
candidates still compared, and the names of those that have it. The candidates compared at
this step and not in `kept` were dropped here. -/
structure Step where
  metric : Metric
  best : Nat
  kept : List String
  deriving DecidableEq, Repr

/-- The outcome of a selection. -/
inductive Decision where
  /-- One candidate, and the objective that separated it from the others (`none` when it was
  the only admissible candidate). -/
  | chosen (name : String) (decidedBy : Option Metric)
  /-- The candidates `names` are equal on every objective, and the requirement's tie rule
  `leastName` chose `name`. -/
  | tieBroken (name : String) (names : List String)
  /-- These candidates are equal on every objective, and no candidate is chosen. -/
  | tie (names : List String)
  /-- The objective `m` had to be consulted, and one of these candidates has no value for it. -/
  | undetermined (names : List String) (m : Metric)
  /-- These names are each the name of two candidates or more, so a name would not say which
  candidate is meant. -/
  | duplicateNames (names : List String)
  /-- No candidate is admissible. -/
  | refused
  deriving DecidableEq, Repr

/-- A candidate as it is given to `selectWith`: its name, its values and the claims at hand
for it. The verdict is not a field: `selectWith` computes it. -/
structure Candidate where
  name : String
  /-- The known values, one entry for a metric. -/
  values : List (Metric × Nat)
  /-- The claims at hand for this candidate. They are passed to the assurance model, and
  read nowhere else. -/
  claims : List Assurance.Claim
  deriving Repr

/-- What is known of a candidate under the profile `p`: its name, its values, and the verdict
of `Assurance.check` on its claims for `p`. -/
def Candidate.facts (p : Assurance.Profile) (c : Candidate) : Facts :=
  { name := c.name, values := c.values, assurance := Assurance.check c.claims p }

/-- The record of a selection: the profile the verdicts were computed under, when the
selection computed them, the names of every candidate that was considered, each
excluded candidate with its reasons, the steps of the comparison of the others in the order
they were taken, and the decision. Every list is in the order of the names. -/
structure Record where
  /-- The assurance profile under which every candidate's verdict was computed. `selectWith`
  states it (`selectWith_profile`). It is `none` only in the value of the private comparison
  `select`, which is given the verdicts, and in a record written by hand. -/
  profile : Option Assurance.Profile
  considered : List String
  excluded : List (String × List Exclusion)
  comparison : List Step
  decision : Decision
  deriving DecidableEq, Repr

end Selection

open Selection (Facts Candidate Exclusion Step Decision Record)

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

/-- Step 2: the reason from the assurance model's verdict. The verdict is read, not
computed: every verdict `unmet` gives a reason, also one that states no failing
requirement. -/
def assuranceExclusions (c : Facts) : List Exclusion :=
  match c.assurance with
  | .met => []
  | .unmet failing => [.unmetAssurance failing]

/-- The reasons to exclude a candidate: those of the first of the steps 0, 1 and 2 that has
any. -/
def exclusions (q : Quality.Requirement) (c : Facts) : List Exclusion :=
  match ambiguities c with
  | [] =>
    match hardExclusions q c with
    | [] => assuranceExclusions c
    | reasons => reasons
  | reasons => reasons

/-- The candidates without a reason to exclude them. -/
private def survivors (q : Quality.Requirement) (cs : List Facts) : List Facts :=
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
private def compareByObjectives : List Metric → List Facts → List Step × Decision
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

/-- Steps 3 and 5 on the survivors. -/
private def decideSurvivors (objectives : List Metric) : List Facts → List Step × Decision
  | [] => ([], .refused)
  | [c] => ([], .chosen c.name none)
  | s => compareByObjectives objectives s

/-- Step 4: the tie rule. Only a tie is changed, and only by a rule other than `refuse`. -/
def applyTie : TieRule → Decision → Decision
  | .leastName, .tie names =>
    (names.min?.map fun n => Decision.tieBroken n names).getD (.tie names)
  | _, d => d

/-- The candidates in the order of their names. -/
def sortByName (cs : List Facts) : List Facts :=
  cs.mergeSort fun a b => decide (a.name ≤ b.name)

/-- Names in order. -/
def sortNames (names : List String) : List String :=
  names.mergeSort fun a b => decide (a ≤ b)

/-- The selection on candidates with distinct names, in the order of their names. -/
private def selectSorted (q : Quality.Requirement) (cs : List Facts) : Record where
  profile := none
  considered := cs.map (·.name)
  excluded := (cs.map fun c => (c.name, exclusions q c)).filter fun e => !e.2.isEmpty
  comparison := (decideSurvivors q.objectives (survivors q cs)).1
  decision := applyTie q.tie (decideSurvivors q.objectives (survivors q cs)).2

/-- The comparison on verdicts that are given. It is private: the verdict of a candidate
(`Facts.assurance`) is whatever the caller wrote, nothing here says which claims or which
profile it was computed from, or that it was computed at all, and a hand-written `met` passes
step 2. The record says so by `profile := none`. The public entry, which computes the
verdicts from claims under one profile, is `selectWith`. -/
private def select (q : Quality.Requirement) (cs : List Facts) : Record :=
  if (cs.map (·.name)).Nodup then selectSorted q (sortByName cs)
  else
    { profile := none, considered := sortNames (cs.map (·.name)), excluded := [],
      comparison := [],
      decision := .duplicateNames (repeated (sortNames (cs.map (·.name)))) }

/-- **The selection, with the evidence judged by the assurance model under one profile.** The
profile `p` is given once, for all candidates. The verdict of each candidate is that of
`Evident.Verification.Assurance.check` on the candidate's own claims for `p`
(`Candidate.facts`), and no other verdict enters. The record states the profile. This
function reads no claim and compares no status: it calls the assurance model and the private
comparison `select`. -/
def selectWith (p : Assurance.Profile) (q : Quality.Requirement) (cs : List Candidate) :
    Record :=
  { select q (cs.map (Candidate.facts p)) with profile := some p }

/-! ## Theorems -/

/-- **Only `met` passes.** A candidate has no reason from step 2 exactly when the assurance
model's verdict on it is `met`. -/
theorem assuranceExclusions_eq_nil_iff {c : Facts} :
    assuranceExclusions c = [] ↔ c.assurance = .met := by
  unfold assuranceExclusions
  split <;> simp [*]

/-- When the verdict of a candidate is that of `Assurance.check`, the reasons of step 2 do
not depend on the order of the claims it was computed from. -/
theorem assuranceExclusions_check_perm {claims claims' : List Assurance.Claim}
    (h : claims.Perm claims') (p : Assurance.Profile) (c : Facts) :
    assuranceExclusions { c with assurance := Assurance.check claims p } =
      assuranceExclusions { c with assurance := Assurance.check claims' p } := by
  rw [Assurance.check_perm h]

/-- `c` is at least as good as `c'` on `m`, both with a value. -/
def AtLeastAsGood (m : Metric) (c c' : Facts) : Prop :=
  ∃ v v', c.value? m = some v ∧ c'.value? m = some v' ∧
    if m.lowerIsBetter then v ≤ v' else v' ≤ v

private theorem compareByObjectives_chosen_mem :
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

private theorem compareByObjectives_ne_refused :
    ∀ (ms : List Metric) (s : List Facts), (compareByObjectives ms s).2 ≠ .refused
  | [], _ => by simp [compareByObjectives]
  | m :: ms, s => by
    simp only [compareByObjectives]
    split
    · split
      · simp
      · exact compareByObjectives_ne_refused ms _
    · simp

private theorem compareByObjectives_ne_duplicateNames :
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
private theorem compareByObjectives_chosen_best_first {m : Metric} {ms : List Metric}
    {s : List Facts} {n : String} {d : Option Metric}
    (h : (compareByObjectives (m :: ms) s).2 = .chosen n d) :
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

private theorem decideSurvivors_chosen_mem {ms : List Metric} {s : List Facts} {n : String}
    {d : Option Metric} (h : (decideSurvivors ms s).2 = .chosen n d) : ∃ c ∈ s, c.name = n := by
  unfold decideSurvivors at h
  split at h
  · cases h
  · next c => cases h; exact ⟨c, List.mem_singleton_self c, rfl⟩
  · exact compareByObjectives_chosen_mem ms s h

private theorem decideSurvivors_refused_iff {ms : List Metric} {s : List Facts} :
    (decideSurvivors ms s).2 = .refused ↔ s = [] := by
  unfold decideSurvivors
  split
  · simp
  · simp
  · next h _ => simpa [compareByObjectives_ne_refused] using h

private theorem decideSurvivors_ne_duplicateNames (ms : List Metric) (s : List Facts)
    (ns : List String) : (decideSurvivors ms s).2 ≠ .duplicateNames ns := by
  unfold decideSurvivors
  split
  · simp
  · simp
  · exact compareByObjectives_ne_duplicateNames ms s ns

private theorem compareByObjectives_ne_tieBroken :
    ∀ (ms : List Metric) (s : List Facts) (n : String) (ns : List String),
      (compareByObjectives ms s).2 ≠ .tieBroken n ns
  | [], _, _, _ => by simp [compareByObjectives]
  | m :: ms, s, n, ns => by
    simp only [compareByObjectives]
    split
    · split
      · simp
      · exact compareByObjectives_ne_tieBroken ms _ n ns
    · simp

/-- The names of a tie are names of candidates compared. -/
private theorem compareByObjectives_tie_mem :
    ∀ (ms : List Metric) (s : List Facts) {names : List String},
      (compareByObjectives ms s).2 = .tie names → ∀ n ∈ names, ∃ c ∈ s, c.name = n
  | [], s, names, h => by
    simp only [compareByObjectives, Decision.tie.injEq] at h
    subst h
    intro n hn
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hn
    exact ⟨c, hc, rfl⟩
  | m :: ms, s, names, h => by
    simp only [compareByObjectives] at h
    split at h
    · split at h
      · cases h
      · intro n hn
        obtain ⟨c, hc, hcn⟩ := compareByObjectives_tie_mem ms _ h n hn
        exact ⟨c, (List.mem_filter.1 hc).1, hcn⟩
    · cases h

private theorem decideSurvivors_ne_tieBroken (ms : List Metric) (s : List Facts) (n : String)
    (ns : List String) : (decideSurvivors ms s).2 ≠ .tieBroken n ns := by
  unfold decideSurvivors
  split
  · simp
  · simp
  · exact compareByObjectives_ne_tieBroken ms s n ns

private theorem decideSurvivors_tie_mem {ms : List Metric} {s : List Facts} {names : List String}
    (h : (decideSurvivors ms s).2 = .tie names) : ∀ n ∈ names, ∃ c ∈ s, c.name = n := by
  unfold decideSurvivors at h
  split at h
  · cases h
  · cases h
  · exact compareByObjectives_tie_mem ms s h

/-! ### The tie rule -/

theorem applyTie_chosen {t : TieRule} {d : Decision} {n : String} {m : Option Metric}
    (h : applyTie t d = .chosen n m) : d = .chosen n m := by
  unfold applyTie at h
  split at h
  · next names => cases hm : names.min? <;> simp [hm] at h
  · exact h

theorem applyTie_refused_iff {t : TieRule} {d : Decision} :
    applyTie t d = .refused ↔ d = .refused := by
  unfold applyTie
  split
  · next names => cases hm : names.min? <;> simp
  · exact Iff.rfl

theorem applyTie_duplicateNames {t : TieRule} {d : Decision} {ns : List String}
    (h : applyTie t d = .duplicateNames ns) : d = .duplicateNames ns := by
  unfold applyTie at h
  split at h
  · next names => cases hm : names.min? <;> simp [hm] at h
  · exact h

/-- A decision `tieBroken` comes from a tie, under the rule `leastName`, with the least of
the tied names. -/
theorem applyTie_tieBroken {t : TieRule} {d : Decision} {n : String} {names : List String}
    (hd : ∀ n ns, d ≠ .tieBroken n ns) (h : applyTie t d = .tieBroken n names) :
    t = .leastName ∧ d = .tie names ∧ names.min? = some n := by
  unfold applyTie at h
  split at h
  · next ns =>
    cases hm : ns.min? with
    | none => simp [hm] at h
    | some k =>
      simp only [hm, Option.map_some, Option.getD_some, Decision.tieBroken.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, hm⟩
  · exact absurd h (hd _ _)

/-! ### The order of the names -/

/-- The candidates in the order of their names are the candidates. -/
theorem mem_sortByName {cs : List Facts} {c : Facts} : c ∈ sortByName cs ↔ c ∈ cs :=
  (List.mergeSort_perm cs _).mem_iff

private theorem mem_survivors_sortByName {q : Quality.Requirement} {cs : List Facts} {c : Facts} :
    c ∈ survivors q (sortByName cs) ↔ c ∈ survivors q cs := by
  simp only [survivors, List.mem_filter, mem_sortByName]

/-- Two elements of a list whose images are pairwise distinct are equal when their images
are. -/
theorem eq_of_map_nodup {β γ : Type} {f : β → γ} :
    ∀ {l : List β} {a b : β}, (l.map f).Nodup → a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, a, b, hn, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (by rw [hab]; exact List.mem_map_of_mem hb') hn.1
    · exact absurd (by rw [← hab]; exact List.mem_map_of_mem ha') hn.1
    · exact eq_of_map_nodup hn.2 ha' hb' hab

/-- Candidates with distinct names have one order by name, whatever order they are given in. -/
theorem sortByName_perm {cs cs' : List Facts} (hp : cs.Perm cs')
    (hn : (cs.map (·.name)).Nodup) : sortByName cs = sortByName cs' := by
  have hle : ∀ l : List Facts,
      (sortByName l).Pairwise fun a b => decide (a.name ≤ b.name) = true := fun l =>
    List.pairwise_mergeSort (le := fun a b => decide (a.name ≤ b.name))
      (fun a b c hab hbc => decide_eq_true
        (Std.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by
        rcases Std.le_total (a := a.name) (b := b.name) with h | h <;> simp [h]) l
  refine List.Perm.eq_of_pairwise (fun a b ha hb hab hba => ?_) (hle cs) (hle cs')
    ((List.mergeSort_perm cs _).trans (hp.trans (List.mergeSort_perm cs' _).symm))
  exact eq_of_map_nodup hn (mem_sortByName.1 ha) (hp.mem_iff.2 (mem_sortByName.1 hb))
    (Std.le_antisymm (of_decide_eq_true hab) (of_decide_eq_true hba))

/-- Names have one order, whatever order they are given in. -/
theorem sortNames_perm {l l' : List String} (hp : l.Perm l') : sortNames l = sortNames l' := by
  have hle : ∀ l : List String, (sortNames l).Pairwise fun a b => decide (a ≤ b) = true :=
    fun l => List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
      (fun a b c hab hbc => decide_eq_true
        (Std.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by rcases Std.le_total (a := a) (b := b) with h | h <;> simp [h]) l
  exact List.Perm.eq_of_pairwise
    (fun a b _ _ hab hba => Std.le_antisymm (of_decide_eq_true hab) (of_decide_eq_true hba))
    (hle l) (hle l')
    ((List.mergeSort_perm l _).trans (hp.trans (List.mergeSort_perm l' _).symm))

/-! ### The selection -/

variable {q : Quality.Requirement} {cs cs' : List Facts}

/-- **The order of the candidates does not matter.** The record, with its lists, its steps
and its decision, is the same for every permutation of the candidates. -/
private theorem select_perm (hp : cs.Perm cs') : select q cs = select q cs' := by
  have hnames := hp.map (fun c : Facts => c.name)
  unfold select
  by_cases hn : (cs.map (·.name)).Nodup
  · have hn' := hnames.nodup_iff.1 hn
    simp only [hn, hn', ↓reduceIte, sortByName_perm hp hn]
  · have hn' : ¬ (cs'.map (·.name)).Nodup := fun h => hn (hnames.nodup_iff.2 h)
    simp only [hn, hn', ↓reduceIte, sortNames_perm hnames]

private theorem select_decision_of_nodup (hn : (cs.map (·.name)).Nodup) :
    (select q cs).decision =
      applyTie q.tie (decideSurvivors q.objectives (survivors q (sortByName cs))).2 := by
  unfold select
  split
  · rfl
  · contradiction

private theorem select_decision_of_not_nodup (hn : ¬ (cs.map (·.name)).Nodup) :
    (select q cs).decision = .duplicateNames (repeated (sortNames (cs.map (·.name)))) := by
  unfold select
  split
  · contradiction
  · rfl

/-- **No fallback.** A chosen name is the name of a candidate that was given, and that
candidate has no reason to be excluded. -/
private theorem select_chosen_mem {n : String} {d : Option Metric}
    (h : (select q cs).decision = .chosen n d) :
    ∃ c ∈ cs, c.name = n ∧ exclusions q c = [] := by
  by_cases hn : (cs.map (·.name)).Nodup
  · rw [select_decision_of_nodup hn] at h
    obtain ⟨c, hc, hcn⟩ := decideSurvivors_chosen_mem (applyTie_chosen h)
    obtain ⟨hmem, he⟩ := List.mem_filter.1 (mem_survivors_sortByName.1 hc)
    exact ⟨c, hmem, hcn, List.isEmpty_iff.1 he⟩
  · rw [select_decision_of_not_nodup hn] at h
    cases h

/-- A candidate without a reason is not ambiguous, meets every hard constraint with a value
that is present, and the assurance model's verdict on it is `met`. -/
theorem meets_of_exclusions_nil {c : Facts} (h : exclusions q c = []) :
    ambiguities c = [] ∧ (∀ b ∈ q.hard, c.Meets b) ∧ c.assurance = .met := by
  unfold exclusions at h
  split at h
  · next ha =>
    refine ⟨ha, ?_⟩
    split at h
    · next hh =>
      refine ⟨fun b hb => ?_, assuranceExclusions_eq_nil_iff.1 h⟩
      have := List.filterMap_eq_nil_iff.1 hh b hb
      unfold Facts.Meets
      cases hv : c.value? b.metric with
      | none => simp [hv] at this
      | some v => exact ⟨v, rfl, by simpa [hv] using this⟩
    · next hne => exact absurd h hne
  · next hne => exact absurd h hne

/-- **A chosen candidate is admissible.** It is not ambiguous, it meets every hard constraint,
and the assurance model's verdict on it is `met`. -/
private theorem select_chosen_meets {n : String} {d : Option Metric}
    (h : (select q cs).decision = .chosen n d) :
    ∃ c ∈ cs, c.name = n ∧ ambiguities c = [] ∧ (∀ b ∈ q.hard, c.Meets b) ∧
      c.assurance = .met := by
  obtain ⟨c, hc, hn, he⟩ := select_chosen_mem h
  exact ⟨c, hc, hn, meets_of_exclusions_nil he⟩

/-- **A chosen candidate is best on the first objective.** Every other survivor has a value
for it, and that value is not better. Strictness and the later objectives are not stated. -/
private theorem select_chosen_best_first {n : String} {d : Option Metric} {m : Metric}
    {ms : List Metric} (hq : q.objectives = m :: ms)
    (h : (select q cs).decision = .chosen n d) :
    ∃ c ∈ survivors q cs, c.name = n ∧
      ∀ c' ∈ survivors q cs, c' = c ∨ AtLeastAsGood m c c' := by
  by_cases hn : (cs.map (·.name)).Nodup
  · rw [select_decision_of_nodup hn] at h
    have h := applyTie_chosen h
    unfold decideSurvivors at h
    split at h
    · cases h
    · next c hs =>
      cases h
      refine ⟨c, mem_survivors_sortByName.1 (hs ▸ List.mem_singleton_self c), rfl,
        fun c' hc' => .inl ?_⟩
      have hc' := mem_survivors_sortByName.2 hc'
      rw [hs] at hc'
      exact List.mem_singleton.1 hc'
    · rw [hq] at h
      obtain ⟨c, hc, hcn, hbest⟩ := compareByObjectives_chosen_best_first h
      exact ⟨c, mem_survivors_sortByName.1 hc, hcn,
        fun c' hc' => .inr (hbest c' (mem_survivors_sortByName.2 hc'))⟩
  · rw [select_decision_of_not_nodup hn] at h
    cases h

/-- **A tie is broken only by a stated rule.** A decision `tieBroken` occurs only when the
requirement states the rule `leastName`. Its name is one of the tied names and the least of
them, and each tied name is the name of a candidate that was given, without any reason to be
excluded. -/
private theorem select_tieBroken {n : String} {names : List String}
    (h : (select q cs).decision = .tieBroken n names) :
    q.tie = .leastName ∧ n ∈ names ∧ (∀ n' ∈ names, n ≤ n') ∧
      ∀ n' ∈ names, ∃ c ∈ cs, c.name = n' ∧ exclusions q c = [] := by
  by_cases hn : (cs.map (·.name)).Nodup
  · rw [select_decision_of_nodup hn] at h
    obtain ⟨ht, hd, hmin⟩ := applyTie_tieBroken (decideSurvivors_ne_tieBroken _ _) h
    obtain ⟨hmem, hle⟩ := List.min?_eq_some_iff.1 hmin
    refine ⟨ht, hmem, hle, fun n' hn' => ?_⟩
    obtain ⟨c, hc, hcn⟩ := decideSurvivors_tie_mem hd n' hn'
    obtain ⟨hm, he⟩ := List.mem_filter.1 (mem_survivors_sortByName.1 hc)
    exact ⟨c, hm, hcn, List.isEmpty_iff.1 he⟩
  · rw [select_decision_of_not_nodup hn] at h
    cases h

/-- **A tie is refused by default.** Under the rule `refuse`, which a requirement has unless
it states another, no decision is `tieBroken`. -/
private theorem select_tie_not_broken (ht : q.tie = .refuse) (n : String) (names : List String) :
    (select q cs).decision ≠ .tieBroken n names := fun h => by
  have := (select_tieBroken h).1
  rw [ht] at this
  cases this

/-- **When the selection refuses.** Exactly when the names are distinct and no candidate
survives. -/
private theorem select_refused_iff :
    (select q cs).decision = .refused ↔ (cs.map (·.name)).Nodup ∧ survivors q cs = [] := by
  have hnil : survivors q (sortByName cs) = [] ↔ survivors q cs = [] := by
    simp only [List.eq_nil_iff_forall_not_mem, mem_survivors_sortByName]
  by_cases hn : (cs.map (·.name)).Nodup
  · rw [select_decision_of_nodup hn, applyTie_refused_iff, decideSurvivors_refused_iff, hnil]
    exact ⟨fun h => ⟨hn, h⟩, fun h => h.2⟩
  · rw [select_decision_of_not_nodup hn]
    simp [hn]

/-- **When the names are not distinct.** The decision is `duplicateNames`, with the names that
occur twice or more, in their order, exactly when a name is that of two candidates. -/
private theorem select_duplicateNames_iff {ns : List String} :
    (select q cs).decision = .duplicateNames ns ↔
      ¬ (cs.map (·.name)).Nodup ∧ ns = repeated (sortNames (cs.map (·.name))) := by
  by_cases hn : (cs.map (·.name)).Nodup
  · rw [select_decision_of_nodup hn]
    exact ⟨fun h => absurd (applyTie_duplicateNames h) (decideSurvivors_ne_duplicateNames _ _ _),
      fun h => absurd hn h.1⟩
  · rw [select_decision_of_not_nodup hn]
    simp [hn, eq_comm]

/-- The record names every candidate, as many times as it was given. -/
private theorem select_considered (q : Quality.Requirement) (cs : List Facts) :
    (select q cs).considered.Perm (cs.map (·.name)) := by
  unfold select
  split
  · exact (List.mergeSort_perm cs _).map _
  · exact List.mergeSort_perm _ _

/-- For distinct names, the record excludes exactly the candidates with a reason, each with
the reasons of the first step that excludes it. -/
private theorem select_excluded (hn : (cs.map (·.name)).Nodup) {e : String × List Exclusion} :
    e ∈ (select q cs).excluded ↔
      ∃ c ∈ cs, e = (c.name, exclusions q c) ∧ exclusions q c ≠ [] := by
  have hx : (select q cs).excluded =
      ((sortByName cs).map fun c => (c.name, exclusions q c)).filter fun e => !e.2.isEmpty := by
    unfold select
    split
    · rfl
    · contradiction
  simp only [hx, List.mem_filter, List.mem_map, mem_sortByName]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, he⟩
    exact ⟨c, hc, rfl, by simpa using he⟩
  · rintro ⟨c, hc, rfl, he⟩
    exact ⟨⟨c, hc, rfl⟩, by simpa using he⟩

/-! ### The selection with the evidence judged under one profile -/

variable {p : Assurance.Profile} {ks ks' : List Candidate}

/-- The record states the profile that the verdicts were computed under. -/
theorem selectWith_profile (p : Assurance.Profile) (q : Quality.Requirement)
    (ks : List Candidate) : (selectWith p q ks).profile = some p := rfl

/-- `select` states no profile. -/
private theorem select_profile (q : Quality.Requirement) (cs : List Facts) :
    (select q cs).profile = none := by
  unfold select
  split <;> rfl

/-- A candidate without a reason under the profile `p` is not ambiguous, meets every hard
constraint with a value that is present, and its claims meet `p`, by the verdict of
`Assurance.check`. -/
theorem Candidate.meets_of_exclusions_nil {c : Candidate}
    (h : exclusions q (c.facts p) = []) :
    ambiguities (c.facts p) = [] ∧ (∀ b ∈ q.hard, (c.facts p).Meets b) ∧
      Assurance.check c.claims p = .met :=
  Evidentc.Realization.meets_of_exclusions_nil h

/-- **No fallback.** A name chosen by `selectWith` is the name of a candidate that was given,
and that candidate has no reason to be excluded under the profile. -/
theorem selectWith_chosen_mem {n : String} {d : Option Metric}
    (h : (selectWith p q ks).decision = .chosen n d) :
    ∃ c ∈ ks, c.name = n ∧ exclusions q (c.facts p) = [] := by
  have h' : (select q (ks.map (Candidate.facts p))).decision = .chosen n d := h
  obtain ⟨f, hf, hn, he⟩ := select_chosen_mem h'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
  exact ⟨c, hc, hn, he⟩

/-- **A chosen candidate is admissible, and its claims meet the one profile.** A candidate
chosen by `selectWith` is not ambiguous, meets every hard constraint, and its own claims meet
the profile `p`, the same for every candidate, by the verdict of `Assurance.check`. -/
theorem selectWith_chosen_meets {n : String} {d : Option Metric}
    (h : (selectWith p q ks).decision = .chosen n d) :
    ∃ c ∈ ks, c.name = n ∧ ambiguities (c.facts p) = [] ∧
      (∀ b ∈ q.hard, (c.facts p).Meets b) ∧ Assurance.check c.claims p = .met := by
  obtain ⟨c, hc, hn, he⟩ := selectWith_chosen_mem h
  exact ⟨c, hc, hn, Candidate.meets_of_exclusions_nil he⟩

/-- A name chosen by the tie rule is the name of a candidate whose claims meet the profile,
as is every tied name. The rule is the requirement's, and the name is the least. -/
theorem selectWith_tieBroken {n : String} {names : List String}
    (h : (selectWith p q ks).decision = .tieBroken n names) :
    q.tie = .leastName ∧ n ∈ names ∧ (∀ n' ∈ names, n ≤ n') ∧
      ∀ n' ∈ names, ∃ c ∈ ks, c.name = n' ∧ Assurance.check c.claims p = .met := by
  have h' : (select q (ks.map (Candidate.facts p))).decision = .tieBroken n names := h
  obtain ⟨ht, hmem, hle, hall⟩ := select_tieBroken h'
  refine ⟨ht, hmem, hle, fun n' hn' => ?_⟩
  obtain ⟨f, hf, hfn, he⟩ := hall n' hn'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
  exact ⟨c, hc, hfn, (Candidate.meets_of_exclusions_nil he).2.2⟩

/-- **The order of the candidates does not matter.** -/
theorem selectWith_perm (hp : ks.Perm ks') : selectWith p q ks = selectWith p q ks' := by
  unfold selectWith
  rw [select_perm (hp.map _)]

/-- What is known of a candidate does not depend on the order of its claims
(`Assurance.check_perm`). -/
theorem Candidate.facts_claims_perm {c c' : Candidate} (hn : c.name = c'.name)
    (hv : c.values = c'.values) (hc : c.claims.Perm c'.claims) : c.facts p = c'.facts p := by
  unfold Candidate.facts
  rw [hn, hv, Assurance.check_perm hc p]

/-- **The order of a candidate's claims does not matter.** Reordering the claims of each
candidate, by any `f` that keeps the name and the values of a candidate and permutes its
claims, gives the same record. -/
theorem selectWith_claims_perm (f : Candidate → Candidate)
    (h : ∀ c ∈ ks, (f c).name = c.name ∧ (f c).values = c.values ∧ (f c).claims.Perm c.claims) :
    selectWith p q (ks.map f) = selectWith p q ks := by
  have hmap : (ks.map f).map (Candidate.facts p) = ks.map (Candidate.facts p) := by
    rw [List.map_map]
    exact List.map_congr_left fun c hc =>
      Candidate.facts_claims_perm (h c hc).1 (h c hc).2.1 (h c hc).2.2
  unfold selectWith
  rw [hmap]

/-! ### The private theorems, for the verdicts of the assurance model -/

/-- The names of the facts are the names of the candidates. -/
private theorem facts_names (p : Assurance.Profile) (ks : List Candidate) :
    (ks.map (Candidate.facts p)).map (·.name) = ks.map (·.name) := by
  rw [List.map_map]
  rfl

/-- **A tie is refused by default.** Under the rule `refuse`, which a requirement has unless
it states another, no decision of `selectWith` is `tieBroken`. -/
theorem selectWith_tie_not_broken (ht : q.tie = .refuse) (n : String) (names : List String) :
    (selectWith p q ks).decision ≠ .tieBroken n names :=
  select_tie_not_broken (cs := ks.map (Candidate.facts p)) ht n names

/-- **A chosen candidate is best on the first objective.** Every other candidate without a
reason to exclude it has a value for it, and that value is not better. Strictness and the
later objectives are not stated. -/
theorem selectWith_chosen_best_first {n : String} {d : Option Metric} {m : Metric}
    {ms : List Metric} (hq : q.objectives = m :: ms)
    (h : (selectWith p q ks).decision = .chosen n d) :
    ∃ c ∈ ks, c.name = n ∧ exclusions q (c.facts p) = [] ∧
      ∀ c' ∈ ks, exclusions q (c'.facts p) = [] →
        c'.facts p = c.facts p ∨ AtLeastAsGood m (c.facts p) (c'.facts p) := by
  have h' : (select q (ks.map (Candidate.facts p))).decision = .chosen n d := h
  obtain ⟨f, hf, hn, hbest⟩ := select_chosen_best_first hq h'
  obtain ⟨hfm, hfe⟩ := List.mem_filter.1 hf
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hfm
  exact ⟨c, hc, hn, List.isEmpty_iff.1 hfe, fun c' hc' he' =>
    hbest _ (List.mem_filter.2 ⟨List.mem_map_of_mem hc', List.isEmpty_iff.2 he'⟩)⟩

/-- **When the selection refuses.** Exactly when the names are distinct and every candidate
has a reason to exclude it. -/
theorem selectWith_refused_iff :
    (selectWith p q ks).decision = .refused ↔
      (ks.map (·.name)).Nodup ∧ ∀ c ∈ ks, exclusions q (c.facts p) ≠ [] := by
  have h := select_refused_iff (q := q) (cs := ks.map (Candidate.facts p))
  rw [facts_names] at h
  refine h.trans (and_congr_right fun _ => ?_)
  simp only [survivors, List.filter_eq_nil_iff, List.mem_map, List.isEmpty_iff]
  constructor
  · exact fun hs c hc => hs _ ⟨c, hc, rfl⟩
  · rintro hs _ ⟨c, hc, rfl⟩
    exact hs c hc

/-- **When the names are not distinct.** The decision is `duplicateNames`, with the names that
occur twice or more, in their order, exactly when a name is that of two candidates. -/
theorem selectWith_duplicateNames_iff {ns : List String} :
    (selectWith p q ks).decision = .duplicateNames ns ↔
      ¬ (ks.map (·.name)).Nodup ∧ ns = repeated (sortNames (ks.map (·.name))) := by
  have h := select_duplicateNames_iff (q := q) (cs := ks.map (Candidate.facts p)) (ns := ns)
  rw [facts_names] at h
  exact h

/-- The record names every candidate, as many times as it was given. -/
theorem selectWith_considered (p : Assurance.Profile) (q : Quality.Requirement)
    (ks : List Candidate) : (selectWith p q ks).considered.Perm (ks.map (·.name)) := by
  have h := select_considered q (ks.map (Candidate.facts p))
  rw [facts_names] at h
  exact h

/-- For distinct names, the record excludes exactly the candidates with a reason, each with
the reasons of the first step that excludes it. -/
theorem selectWith_excluded (hn : (ks.map (·.name)).Nodup) {e : String × List Exclusion} :
    e ∈ (selectWith p q ks).excluded ↔
      ∃ c ∈ ks, e = (c.name, exclusions q (c.facts p)) ∧ exclusions q (c.facts p) ≠ [] := by
  have h := select_excluded (q := q) (cs := ks.map (Candidate.facts p))
    (by rw [facts_names]; exact hn) (e := e)
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨f, hf, he, hne⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    exact ⟨c, hc, he, hne⟩
  · rintro ⟨c, hc, he, hne⟩
    exact ⟨_, List.mem_map_of_mem hc, he, hne⟩

/-! ### What the evidence of a candidate is about -/

/-- A candidate whose claims do not meet the profile, by the verdict of `Assurance.check`,
has a reason to exclude it. The reason is that of the first step that excludes it, so it is
the verdict's only when the candidate is not ambiguous and within the hard constraints. -/
theorem Candidate.excluded_of_unmet {c : Candidate} (h : Assurance.check c.claims p ≠ .met) :
    exclusions q (c.facts p) ≠ [] :=
  fun he => h (Candidate.meets_of_exclusions_nil he).2.2

/-- **A candidate with a reason to exclude it is never selected**, whatever the other
candidates are: its name is not chosen, and is not the name that a tie rule chose. -/
theorem selectWith_excluded_not_chosen {c : Candidate} (hc : c ∈ ks)
    (he : exclusions q (c.facts p) ≠ []) :
    (∀ d, (selectWith p q ks).decision ≠ .chosen c.name d) ∧
      ∀ names, (selectWith p q ks).decision ≠ .tieBroken c.name names := by
  have same : ∀ c' ∈ ks, c'.name = c.name → exclusions q (c'.facts p) = [] →
      (ks.map (·.name)).Nodup → False := fun c' hc' hname he' hn =>
    he (eq_of_map_nodup hn hc' hc hname ▸ he')
  have nodup : ∀ {dec : Decision}, (selectWith p q ks).decision = dec →
      (∀ ns, dec ≠ .duplicateNames ns) → (ks.map (·.name)).Nodup := by
    intro dec hd hne
    refine Classical.byContradiction fun hn => hne (repeated (sortNames (ks.map (·.name)))) ?_
    rw [← hd]
    exact selectWith_duplicateNames_iff.2 ⟨hn, rfl⟩
  constructor
  · intro d h
    obtain ⟨c', hc', hname, he'⟩ := selectWith_chosen_mem h
    exact same c' hc' hname he' (nodup h fun _ => Decision.noConfusion)
  · intro names h
    have h' : (select q (ks.map (Candidate.facts p))).decision = .tieBroken c.name names := h
    obtain ⟨_, hmem, _, hall⟩ := select_tieBroken h'
    obtain ⟨f, hf, hname, he'⟩ := hall _ hmem
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hf
    exact same c' hc' hname he' (nodup h fun _ => Decision.noConfusion)

/-- **What the evidence of a chosen candidate is about.** For every requirement of the
profile, the chosen candidate has a claim of its own that supports it in the sense of the
assurance model (`Assurance.Requirement.Supports`: the id and the subject of the requirement,
and a range that covers the asked one), at the level asked and without an assumption. The
statement is that of `Assurance.check_met_iff`, read on the candidate's claims: a claim about
another subject, or over a range that does not cover, is not that claim. -/
theorem selectWith_chosen_supported {n : String} {d : Option Metric}
    (h : (selectWith p q ks).decision = .chosen n d) :
    ∃ c ∈ ks, c.name = n ∧ ∀ r ∈ p, ∃ k ∈ c.claims,
      r.Supports k ∧ r.required ≤ k.status ∧ k.carried = [] := by
  obtain ⟨c, hc, hn, _, _, hmet⟩ := selectWith_chosen_meets h
  refine ⟨c, hc, hn, fun r hr => ?_⟩
  obtain ⟨⟨k, hk, hsup, hgood, _⟩, _⟩ := Assurance.check_met_iff.1 hmet r hr
  exact ⟨k, hk, hsup, hgood⟩

/-! ### The checked candidates -/

/-- **A candidate that passed the check** under the profile `p` and the requirement `q`: the
candidate, with the proof that the check gives no reason to exclude it. The proof is a field,
so no value of this type exists for a candidate that the check excludes, in any module. It is
the type on which a selection strategy other than `selectWith` operates. -/
structure Selection.Admitted (p : Assurance.Profile) (q : Quality.Requirement) where
  candidate : Candidate
  /-- The check under `p` and `q` gives no reason to exclude the candidate. -/
  admitted : exclusions q (candidate.facts p) = []

/-- The candidates of `ks` that pass the check under `p` and `q`, in the order given. -/
def admitted (p : Assurance.Profile) (q : Quality.Requirement) (ks : List Candidate) :
    List (Selection.Admitted p q) :=
  ks.filterMap fun c => if h : exclusions q (c.facts p) = [] then some ⟨c, h⟩ else none

/-- An admitted candidate is not ambiguous, meets every hard constraint with a value that is
present, and its own claims meet the profile, by the verdict of `Assurance.check`. -/
theorem Selection.Admitted.meets (a : Selection.Admitted p q) :
    ambiguities (a.candidate.facts p) = [] ∧ (∀ b ∈ q.hard, (a.candidate.facts p).Meets b) ∧
      Assurance.check a.candidate.claims p = .met :=
  Candidate.meets_of_exclusions_nil a.admitted

/-- The admitted candidates of `ks` are exactly the admitted candidates that are in `ks`. -/
theorem mem_admitted {a : Selection.Admitted p q} :
    a ∈ admitted p q ks ↔ a.candidate ∈ ks := by
  simp only [admitted, List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, h⟩
    split at h
    · cases h
      exact hc
    · cases h
  · intro h
    refine ⟨a.candidate, h, ?_⟩
    split
    · rfl
    · exact absurd a.admitted ‹_›

/-- The candidate that `selectWith` chooses is one of the admitted candidates. -/
theorem selectWith_chosen_admitted {n : String} {d : Option Metric}
    (h : (selectWith p q ks).decision = .chosen n d) :
    ∃ a ∈ admitted p q ks, a.candidate.name = n := by
  obtain ⟨c, hc, hn, he⟩ := selectWith_chosen_mem h
  exact ⟨⟨c, he⟩, mem_admitted.2 hc, hn⟩

/-! ## Examples -/

namespace Example

/-- A proved bound of the error: the accuracy of a candidate, as a metric. -/
def maxError : Metric := { name := "maxError", lowerIsBetter := true }

/-- A static count of division and remainder operations, not a measurement of speed. -/
def divisions : Metric := { name := "divisions", lowerIsBetter := true }

/-- The width of the inputs served: more is better. -/
def inputBits : Metric := { name := "inputBits", lowerIsBetter := false }

def proven (id : String) : Assurance.Claim :=
  { id, status := .proven, evidence := "", scope := "", premises := [], assumptions := [] }

/-- What the examples require of the evidence. It is an input of the assurance model, not of
the selection. -/
def realizesProven : Assurance.Profile := [{ claim := "realizes", required := .proven }]

def direct : Candidate :=
  { name := "direct", values := [(maxError, 0), (divisions, 1), (inputBits, 29)],
    claims := [proven "realizes"] }

def split : Candidate :=
  { name := "split", values := [(maxError, 0), (divisions, 3), (inputBits, 32)],
    claims := [proven "realizes"] }

def fixed : Candidate :=
  { name := "fixed", values := [(maxError, 2), (divisions, 0), (inputBits, 16)],
    claims := [proven "realizes"] }

/-- `fixed` without its count of divisions. -/
def fixedUncounted : Candidate := { fixed with values := [(maxError, 2), (inputBits, 16)] }

/-- `split` with evidence from tests only. -/
def splitTested : Candidate :=
  { split with claims := [{ proven "realizes" with status := .tested }] }

def accuracyFirst : Quality.Requirement :=
  { hard := [], objectives := [maxError, divisions] }

def fewestDivisionsFirst : Quality.Requirement :=
  { hard := [{ metric := maxError, limit := 2 }], objectives := [divisions, maxError] }

def accuracyOnly : Quality.Requirement := { accuracyFirst with objectives := [maxError] }

def exactOnly : Quality.Requirement :=
  { fewestDivisionsFirst with hard := [{ metric := maxError, limit := 0 }] }

def widestFirst : Quality.Requirement := { accuracyFirst with objectives := [inputBits] }

def atLeast30Bits : Quality.Requirement :=
  { accuracyFirst with hard := [{ metric := inputBits, limit := 30 }] }

-- Accuracy first. `fixed` is dropped by the error, and `split` by the divisions. The lists
-- are in the order of the names.
#guard selectWith realizesProven accuracyFirst [direct, split, fixed] ==
  { profile := some realizesProven, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := maxError, best := 0, kept := ["direct", "split"] },
      { metric := divisions, best := 1, kept := ["direct"] }],
    decision := .chosen "direct" (some divisions) }

-- Fewest divisions first, with an error of at most 2.
#guard selectWith realizesProven fewestDivisionsFirst [direct, split, fixed] ==
  { profile := some realizesProven, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := divisions, best := 0, kept := ["fixed"] }],
    decision := .chosen "fixed" (some divisions) }

-- The order of the candidates does not decide, and does not change the record
-- (`select_perm` is the theorem).
#guard selectWith realizesProven accuracyFirst [fixed, split, direct] ==
  selectWith realizesProven accuracyFirst [direct, split, fixed]
#guard selectWith realizesProven fewestDivisionsFirst [split, fixed, direct] ==
  selectWith realizesProven fewestDivisionsFirst [direct, split, fixed]

-- The error alone does not separate `direct` and `split`. No rule is stated: no candidate.
#guard selectWith realizesProven accuracyOnly [direct, split, fixed] ==
  { profile := some realizesProven, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := maxError, best := 0, kept := ["direct", "split"] }],
    decision := .tie ["direct", "split"] }
#guard selectWith realizesProven accuracyOnly [split, fixed, direct] ==
  selectWith realizesProven accuracyOnly [direct, split, fixed]

-- The same tie under a stated rule: the least name, with the names that were tied.
#guard selectWith realizesProven { accuracyOnly with tie := .leastName } [split, fixed, direct] ==
  { profile := some realizesProven, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := maxError, best := 0, kept := ["direct", "split"] }],
    decision := .tieBroken "direct" ["direct", "split"] }

-- A stated rule changes nothing where the objectives separate the candidates.
#guard selectWith realizesProven { accuracyFirst with tie := .leastName } [direct, split, fixed] ==
  selectWith realizesProven accuracyFirst [direct, split, fixed]

-- An objective that occurs twice separates nothing the second time: still a tie.
#guard selectWith realizesProven { accuracyOnly with objectives := [maxError, maxError] }
    [direct, split, fixed] ==
  { profile := some realizesProven, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := maxError, best := 0, kept := ["direct", "split"] },
      { metric := maxError, best := 0, kept := ["direct", "split"] }],
    decision := .tie ["direct", "split"] }

-- A hard constraint that occurs twice excludes as it does once, with a reason for each.
#guard (selectWith realizesProven { exactOnly with hard := exactOnly.hard ++ exactOnly.hard }
    [direct, split, fixed]).decision ==
    (selectWith realizesProven exactOnly [direct, split, fixed]).decision

-- A survivor without a value for a consulted objective. The rule for ties does not decide it.
#guard (selectWith realizesProven fewestDivisionsFirst [direct, split, fixedUncounted]).decision ==
  .undetermined ["direct", "fixed", "split"] divisions
#guard (selectWith realizesProven { fewestDivisionsFirst with tie := .leastName }
    [direct, split, fixedUncounted]).decision ==
  .undetermined ["direct", "fixed", "split"] divisions

-- Where more is better, the largest value is the best, and a bound is a lower bound.
#guard selectWith realizesProven widestFirst [direct, split, fixed] ==
  { profile := some realizesProven, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := inputBits, best := 32, kept := ["split"] }],
    decision := .chosen "split" (some inputBits) }
#guard selectWith realizesProven atLeast30Bits [direct, split, fixed] ==
  { profile := some realizesProven, considered := ["direct", "fixed", "split"],
    excluded := [("direct", [.violates { metric := inputBits, limit := 30 } 29]),
      ("fixed", [.violates { metric := inputBits, limit := 30 } 16])],
    comparison := [], decision := .chosen "split" none }

-- A hard constraint excludes with the actual value, and the others are still compared.
#guard selectWith realizesProven exactOnly [direct, split, fixed] ==
  { profile := some realizesProven, considered := ["direct", "fixed", "split"],
    excluded := [("fixed", [.violates { metric := maxError, limit := 0 } 2])],
    comparison := [{ metric := divisions, best := 1, kept := ["direct"] }],
    decision := .chosen "direct" (some divisions) }

-- A candidate without a value for a bounded metric is excluded, not passed.
#guard selectWith realizesProven exactOnly [{ direct with values := [(divisions, 1)] }, split] ==
  { profile := some realizesProven, considered := ["direct", "split"],
    excluded := [("direct", [.missing maxError])],
    comparison := [], decision := .chosen "split" none }

-- Every candidate excluded: refused. `fixed` is excluded at step 1 and `split` at step 2,
-- by the verdict of the assurance model on a claim that is tested where proven is required.
#guard selectWith realizesProven exactOnly [fixed, splitTested] ==
  { profile := some realizesProven, considered := ["fixed", "split"],
    excluded := [("fixed", [.violates { metric := maxError, limit := 0 } 2]),
      ("split", [.unmetAssurance [{ claim := "realizes", required := .proven }]])],
    comparison := [], decision := .refused }

-- No claim at all: the assurance model's verdict is unmet, and the candidate is excluded.
#guard selectWith realizesProven accuracyFirst [{ direct with claims := [] }, split] ==
  { profile := some realizesProven, considered := ["direct", "split"],
    excluded := [("direct", [.unmetAssurance [{ claim := "realizes", required := .proven }]])],
    comparison := [], decision := .chosen "split" none }

-- Why `select` is private: its verdicts are the caller's word. A hand-written `met` for
-- a candidate with no claim at all is chosen by `select`, and the record states no profile.
-- Outside this module the call does not elaborate (`Evidentc.Realization.SelectControls`).
#guard select accuracyFirst [{ name := "direct", values := direct.values, assurance := .met }] ==
  { profile := none, considered := ["direct"], excluded := [], comparison := [],
    decision := .chosen "direct" none }

-- The same candidate through `selectWith`, with no claim and a profile that requires one,
-- is refused, and the record states the profile.
#guard selectWith realizesProven accuracyFirst [{ direct with claims := [] }] ==
  { profile := some realizesProven, considered := ["direct"],
    excluded := [("direct", [.unmetAssurance [{ claim := "realizes", required := .proven }]])],
    comparison := [], decision := .refused }

-- An empty profile requires nothing, and the record says that nothing was required.
#guard selectWith [] accuracyFirst [{ direct with claims := [] }] ==
  { profile := some [], considered := ["direct"], excluded := [], comparison := [],
    decision := .chosen "direct" none }

-- For `select`, a verdict `unmet` that states no failing requirement excludes as well: only
-- `met` passes. `Assurance.check` never returns it, so no call of `selectWith` gives it.
#guard select accuracyFirst [{ direct.facts realizesProven with assurance := .unmet [] },
    split.facts realizesProven] ==
  { profile := none, considered := ["direct", "split"],
    excluded := [("direct", [.unmetAssurance []])],
    comparison := [], decision := .chosen "split" none }

-- Limits of the tie rule, stated. With no objective and the rule `leastName`, the choice is
-- by the name alone, and the record says that a tie was broken.
#guard selectWith realizesProven { hard := [], objectives := [], tie := .leastName }
    [split, fixed, direct] ==
  { profile := some realizesProven, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [], decision := .tieBroken "direct" ["direct", "fixed", "split"] }

-- A single survivor is chosen without any comparison, also when it has no value for an
-- objective: `fixedUncounted` has no count of divisions.
#guard selectWith realizesProven fewestDivisionsFirst [fixedUncounted] ==
  { profile := some realizesProven, considered := ["fixed"], excluded := [], comparison := [],
    decision := .chosen "fixed" none }

-- Two candidates with one name: nothing is evaluated or compared, whatever their values,
-- in every order.
#guard selectWith realizesProven accuracyFirst [direct, { split with name := "direct" }, fixed] ==
  { profile := some realizesProven, considered := ["direct", "direct", "fixed"], excluded := [],
    comparison := [], decision := .duplicateNames ["direct"] }
#guard selectWith realizesProven accuracyFirst [fixed, { split with name := "direct" }, direct] ==
  selectWith realizesProven accuracyFirst [direct, { split with name := "direct" }, fixed]

/-- `direct` with two entries for the error, in the order given. -/
def twoErrors (first second : Nat) : Candidate :=
  { direct with values := [(maxError, first), (maxError, second), (divisions, 1)] }

-- A metric listed twice excludes the candidate, in either order of its entries: the first
-- entry would pass the bound in one order and violate it in the other.
#guard selectWith realizesProven exactOnly [twoErrors 0 9, split] ==
  { profile := some realizesProven, considered := ["direct", "split"],
    excluded := [("direct", [.ambiguousValue maxError])],
    comparison := [], decision := .chosen "split" none }
#guard selectWith realizesProven exactOnly [twoErrors 9 0, split] ==
  selectWith realizesProven exactOnly [twoErrors 0 9, split]

/-- `direct` with two claims of one id, in the order given. -/
def twoClaims (first second : Assurance.Status) : Candidate :=
  { direct with claims := [{ proven "realizes" with status := first },
      { proven "realizes" with status := second }] }

-- Two claims with one id: the assurance model reads both and the weaker decides, in either
-- order (`selectWith_claims_perm` is the theorem).
#guard selectWith realizesProven accuracyFirst [twoClaims .proven .tested, split] ==
  { profile := some realizesProven, considered := ["direct", "split"],
    excluded := [("direct", [.unmetAssurance [{ claim := "realizes", required := .proven }]])],
    comparison := [], decision := .chosen "split" none }
#guard selectWith realizesProven accuracyFirst [twoClaims .tested .proven, split] ==
  selectWith realizesProven accuracyFirst [twoClaims .proven .tested, split]

-- Two claims with one id that both meet the requirement do not exclude the candidate.
#guard (selectWith realizesProven accuracyFirst [twoClaims .proven .proven, split]).decision ==
  .chosen "direct" (some divisions)

end Example

end Evidentc.Realization
