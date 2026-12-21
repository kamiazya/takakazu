import Evident.Computation.Quality
import Evident.Verification.Assurance
import Evidentc.Realization.Adopted

/-!
# Selecting a candidate by a quality requirement, with the record of the selection

`selectWith p q cs` evaluates the quality requirement `q`
(`Evident.Computation.Quality.Requirement`) on the candidates `cs`, with the evidence for
each judged by the assurance model under the one profile `p`, and returns the record of the
selection (`Selection.Record`). It is one of the two entries of this module that select;
the other, `selectWithAllowing`, is the same selection with the evidence judged by
`Assurance.checkAllowing` under a profile that names the assumptions it allows (the section
"The selection with allowed assumptions"). The
requirement is the target-independent statement of what is asked, and lives in
Evident. What
is known of a candidate, the run of the selection and its record are the compiler's, and live
here, in the namespace `Evidentc.Realization.Selection`:

* `Selection.Candidate`, a candidate as it is given: its name, the subject that its claims
  must be about, its values, the claims at hand for it, and the requirements it asks of its
  own evidence (`Candidate.own`, none unless given);
* `Selection.Facts`, what is known of one candidate: its name, its values, and the verdict of
  the assurance model on it, with `Selection.Facts.value?` and `Selection.Facts.Meets`.
  `Candidate.facts p` computes it with `Assurance.check` for the profile `p` as it is asked
  of the candidate (`Candidate.profile`);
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

**What the evidence is about.** A candidate states the subject that its claims must be about
(`Candidate.subject`). The path that builds candidates from realizations computes it, as the
compute site and the printed text of the code generated for the candidate, so that two
candidates with different code have different subjects. This module does not build
candidates and does not check how the field was computed: it reads it.

A requirement of the profile states the id of a claim, its level, what the claim is about
(`Assurance.Requirement.subject`) and the input range it is asked over
(`Assurance.Requirement.domain`). There are two cases, and `selectWith` treats them
differently (`Selection.retarget`, `Candidate.profile`):

* a requirement that states **no subject** is asked of each candidate about that candidate's
  own subject (`Selection.retarget_of_none`). Only a claim about the candidate's own subject
  counts for it. A claim about another subject, that of another candidate among them, or
  about none, does not: a candidate that has no other claim with the id is excluded
  (`Candidate.excluded_of_no_claim_about`) and is never chosen, whatever the other candidates
  are (`selectWith_other_subject_not_chosen`);
* a requirement that states **a subject** is the requirer's explicit statement about a named
  thing. It is passed to the assurance model exactly as written, the same for every
  candidate (`Selection.retarget_of_some`), and the candidate's own subject is not read for
  it. Nothing ties such a requirement to one candidate: two candidates may hold the same
  claim about the named thing.

In both cases the id, the level and the range are the requirement's
(`Selection.retarget_same`), and which claims count is decided by `Assurance.check`, called
on the candidate's own claims, and by nothing here. A candidate that is chosen has, for every
requirement of the profile, a claim of its own with the id, over a range that covers the
asked one, at the level and without an assumption, and the theorem says which case holds for
the requirement: the claim is about the chosen candidate's own subject, or about the subject
that the requirement states (`selectWith_chosen_supported`). A candidate with a reason to
exclude it is never chosen, whatever the other candidates are
(`selectWith_excluded_not_chosen`).

**Two candidates with one subject are refused.** When the names are distinct and a subject is
that of two candidates, the decision is `duplicateSubjects`, with the repeated subjects, and
nothing is evaluated (`selectWith_duplicateSubjects_iff`): otherwise one claim about that
subject would count for each of them. This is the trust boundary of the subject: computing a
candidate's subject is the caller's, and the selection only refuses subjects that are equal
as text. Two candidates whose subjects the caller computed differently for the same code are
not told apart from two different pieces of code.

What this does not establish: an empty profile, and a profile whose requirements all state a
subject, bind no claim to a candidate's own subject. That the subject of a candidate is the
site and the text of its code is the statement of whoever builds the candidate, and that a
claim was issued by someone who examined that text is outside the assurance model. Whether
the claims given for a candidate are complete is not decided here. The record states the
profile as it was given (`Record.profile`), and an exclusion lists the failing requirements
as they were asked of the candidate, with the candidate's subject where the requirement
stated none.

**A weaker record over the same range excludes.** The assurance model compares the records of
one range: a claim serves a requirement only when every claim that the requirement reads over
the same range also meets its level without an assumption (`Assurance.Requirement.Serves`,
`Assurance.Requirement.not_serves_of_not_good`). So a correct but weaker claim of a candidate,
at a lower level or with an assumption, with the id and the subject that the requirement reads
and over the same range as a claim that meets the requirement, makes the requirement unmet,
unless a claim over another range serves it, and the candidate is then excluded with
`unmetAssurance`, although that claim alone meets the requirement. The example `twoClaims .proven .tested` below pins this, in either order
of the claims. A record over another range is not compared
(`Assurance.Requirement.Serves.cons_of_other_range`): a weaker claim over a range that no
supporting claim states leaves a met requirement met, when it is not a refutation that applies
and its range is well-formed (`Assurance.Requirement.SatisfiedWith.cons_of_other_range`). The
selection does not decide which records a caller meant to count, so a caller should not attach
to a candidate a weaker record over the same range that it does not mean to count.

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
claims meet `p`, as it is asked of the candidate, by `Assurance.check`
(`Selection.Admitted.meets`). A function from
`List (Selection.Admitted p q)` can therefore choose only among candidates that pass the
check under `p` and `q`, however it chooses. A strategy gets the checked set from
`admitted p q cs` only when the names and the subjects of `cs` are distinct: then it gives
exactly the candidates of `cs` that pass (`mem_admitted`, `exists_mem_admitted_iff`), and
otherwise it gives none (`admitted_eq_nil_of_duplicateNames`,
`admitted_eq_nil_of_duplicateSubjects`), in the cases that `selectWith` refuses, since two
candidates with one subject could both be admitted on one claim. A list of `Admitted` values
built otherwise than by `admitted` is not checked for distinct subjects. The candidate that
`selectWith` chooses is one of the admitted candidates, as is every candidate of a broken tie
(`selectWith_chosen_admitted`, `selectWith_tieBroken_admitted`). No strategy is defined
here.

The order is fixed:

* the names of the candidates must be distinct: candidates are told apart by their names, so
  when a name is that of two candidates the decision is `duplicateNames`, whatever their
  values, and nothing is evaluated or compared;
* then the subjects must be distinct: when a subject is that of two candidates the decision
  is `duplicateSubjects`, and nothing is evaluated or compared;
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

The comparison on an objective is stated with Quality's order `Metric.NoWorse`, lifted to two
candidates that both have a value (`AtLeastAsGood`), and `best_spec` states that the best value is no
worse than every value: Quality owns the order and the meaning of a bound, and this module
owns evaluating the candidates, choosing, breaking ties and the record.

A metric that occurs twice in the requirement does not change its meaning. A hard constraint
is applied for each of its occurrences, and a candidate must be within all of them. An
objective consulted a second time keeps every candidate still compared, as they are equal on
it: it adds a step to the record and separates nothing. A metric is its name together with
its direction, so a candidate may list two metrics with one name and opposite directions.

## What is proved, and what is not

Proved, for `selectWith`: the record states the profile (`selectWith_profile`); a chosen
name is the name of a candidate that was given, without any exclusion
(`selectWith_chosen_mem`); that candidate is not ambiguous, meets every hard constraint, and
its own claims meet the one profile, as it is asked of the candidate, by the verdict of
`Assurance.check` (`selectWith_chosen_meets`, from `Candidate.meets_of_exclusions_nil`),
with, for every requirement of the profile, a claim that supports it and is about the
candidate's own subject or about the subject that the requirement states
(`selectWith_chosen_supported`); a candidate whose claims do not meet the profile has a
reason to exclude it (`Candidate.excluded_of_unmet`, `Candidate.excluded_of_no_claim_about`),
and a candidate with a reason is neither chosen nor the name that a tie rule chose
(`selectWith_excluded_not_chosen`, `selectWith_other_subject_not_chosen`); on the first
objective, a chosen candidate has a value at least as good as that of every other candidate
without an exclusion (`selectWith_chosen_best_first`), and no other candidate without an
exclusion has its values on every objective (`selectWith_chosen_unique`); the only candidate
without an exclusion is chosen (`selectWith_chosen_of_only`); a decision `tieBroken` occurs
only under the rule `leastName`, its name is the least of the tied names, and each tied name
is that of a candidate without a reason to exclude it (`selectWith_tieBroken`,
`selectWith_tieBroken_admitted`, `selectWith_tie_not_broken`); under the default rule, for
distinct names and subjects, when every candidate without an exclusion has a value for every
objective and the objectives leave two of them or more (`bestCandidates`, by `keptBy`), the
decision is `tie` with exactly their names (`selectWith_tie`), and they are equal on every
objective (`bestCandidates_equal`, `mem_bestCandidates`); like `admitted`, `bestCandidates`
gives none when a name or a subject occurs twice
(`bestCandidates_eq_nil_of_duplicateNames`, `bestCandidates_eq_nil_of_duplicateSubjects`);
the decision is `refused` exactly when the names and the subjects are distinct and every
candidate has a reason (`selectWith_refused_iff`), `duplicateNames` exactly when a name
occurs twice (`selectWith_duplicateNames_iff`), and `duplicateSubjects` exactly when the
names are distinct and a subject occurs twice (`selectWith_duplicateSubjects_iff`); the
record lists
every candidate (`selectWith_considered`) and, for distinct names and subjects, exactly the
candidates with a reason (`selectWith_excluded`); the record is the same for every
permutation of the candidates (`selectWith_perm`) and for every order of the claims of each
candidate (`selectWith_claims_perm`, from `Assurance.check_perm`).

The statements on the order of the candidates, the chosen name, its admissibility, the first
objective, the tie, the refusal, the duplicate names, the names considered and the exclusions
are each the statement of a private theorem about `select` (`select_perm`,
`select_chosen_mem`, `select_chosen_meets`, `select_chosen_best_first`, `select_tieBroken`,
`select_tie_not_broken`, `select_refused_iff`, `select_duplicateNames_iff`,
`select_considered`, `select_excluded`, and `select_chosen_unique`, `select_tie`,
`select_chosen_of_only`), read for the verdicts that `Assurance.check` gives, with the
condition that the subjects are distinct for the refusal, the tie, the only candidate and
the exclusions. Also
proved, about the reasons: only a verdict `met` passes step 2
(`assuranceExclusions_eq_nil_iff`), and when a candidate's verdict is that of
`Assurance.check`, the reasons of step 2 are the same for every order of the claims it was
computed from (`assuranceExclusions_check_perm`).

Not proved here:

* that the names of a broken tie are two or more, and that the candidates they name are equal
  on every objective. `selectWith_tieBroken` states that the chosen name is the least of the
  names listed and that each is an admissible candidate, and no more. With no objective, every
  survivor is tied, and the rule `leastName` then chooses by the name alone (pinned below);
* the converse of `selectWith_tie`: that a decision `tie` occurs only with the names of
  `bestCandidates`, and that the tie is the decision when a survivor has no value for an
  objective that is not consulted. `selectWith_tie` asks a value of every survivor for every
  objective;
* that the candidates of `bestCandidates` are better than the others in the lexicographic
  order of the objectives. `keptBy` is defined as the comparison, and is not related here to
  an order stated separately;
* that a single survivor has a value for any objective. It is chosen without a comparison
  (pinned below);

* that the decision is the same for every permutation of a candidate's values. The `#guard`s
  below check some permutations of the examples only;
* that the claims given are complete: `selectWith` calls `Assurance.check`, not the check
  against an inventory, so a candidate from which a refuting claim was left out is not
  detected;
* that the subject of a candidate was computed from its code, that a claim about that subject
  was issued by someone who examined the code, or that a requirement asks a level that
  establishes something: apart from the subject of a requirement that states none, the
  profile is passed to the assurance model as it is written, and a requirement for `refuted`
  or `unknown` is met as that model says;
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
  theorems about them, are private. Each of the ten statements above about `select`
  (`select_perm`, `select_chosen_mem`, `select_chosen_meets`, `select_chosen_best_first`,
  `select_tieBroken`, `select_tie_not_broken`, `select_refused_iff`,
  `select_duplicateNames_iff`, `select_considered`, `select_excluded`) holds as before, as a
  private theorem, and has a public form about `selectWith` with the same conclusion, where
  the candidates are `Selection.Candidate`s, the facts are `c.facts p`, and "survivor" is
  written `exclusions q (c.facts p) = []`;
* fifteen further theorems that were public have no public form, because their statements
  name a private function and say nothing that is not in the public forms above: the lemmas
  about `compareByObjectives` (`_chosen_mem`, `_ne_refused`, `_ne_duplicateNames`,
  `_chosen_best_first`, `_ne_tieBroken`, `_tie_mem`) and `decideSurvivors` (`_chosen_mem`,
  `_refused_iff`, `_ne_duplicateNames`, `_ne_tieBroken`, `_tie_mem`),
  `mem_survivors_sortByName`, `select_decision_of_nodup`, `select_decision_of_not_nodup`, and
  `select_profile` (`select` states no profile; `selectWith_profile` is the statement for the
  entry);
* new: `selectWith_chosen_supported`, `Candidate.excluded_of_unmet`,
  `selectWith_excluded_not_chosen`, and `Selection.Admitted` with `admitted`,
  `Selection.Admitted.meets`, `mem_admitted` and `selectWith_chosen_admitted`.

## The examples

The examples at the end use three metrics. `maxError` is a proved bound of the error, the
accuracy of a candidate as a metric. `divisions` is a static count of division and remainder
operations in the implementation's text: it is not a measurement of speed, and "fewest
divisions first" below is not "fastest first". `inputBits`, where more is better, is the
width of the inputs served. The examples go through `selectWith` with one profile,
`realizesProven`, which states no subject and is asked of each candidate about its own, so
each negative control on evidence is shown from the claims to the record. The examples of `select` alone are marked as such: they are written here because
`select` cannot be called from another module. The controls on what a claim is about, on
its range, and on what another module can reach are in `Evidentc.Realization.SelectControls`.
The examples of `selectWithAllowing` follow those of `selectWith`.

Relative to the third version, where a candidate had no subject and every requirement was
passed to the assurance model as written:

* `Selection.Candidate` has the field `subject`, and `Candidate.facts` checks the claims
  against `Candidate.profile p`, in which each requirement that states no subject is about
  the candidate's. In `Candidate.meets_of_exclusions_nil`, `selectWith_chosen_meets`,
  `Candidate.excluded_of_unmet` and `Selection.Admitted.meets`, the verdict
  `Assurance.check c.claims p` is therefore `Assurance.check c.claims (c.profile p)`. The two
  are the same for a profile whose requirements all state a subject. For a requirement
  without a subject the meaning changed, and the new statement is neither stronger nor
  weaker: it counts other claims (the cases are listed under "Changed in meaning" below);
* `selectWith_chosen_supported` states the support for the requirement as it is asked of the
  candidate, and which subject the claim is about;
* `selectWith_tieBroken` concludes `exclusions q (c.facts p) = []` for every tied name, as
  `select_tieBroken` does, where it concluded the verdict of the check only;
* `Candidate.facts_claims_perm` and `selectWith_claims_perm` also ask that the subject is
  kept;
* `Selection.Decision` has the constructor `duplicateSubjects`, and `selectWith` gives it,
  without evaluating anything, when the names are distinct and a subject is that of two
  candidates (`selectWith_duplicateSubjects_iff`, new): candidates with one subject could hold
  one claim about it, and it would count for each of them. `selectWith_refused_iff` has the
  added conjunct that the subjects are distinct, and `selectWith_tie`,
  `selectWith_chosen_of_only` and `selectWith_excluded` the added hypothesis that they are;
  `selectWith_duplicateNames_iff`, `selectWith_considered` and `selectWith_perm` are unchanged
  in statement;
* new: `Selection.retarget` with its three theorems, `Candidate.profile`, `keptBy` with
  `keptBy_nil`, `mem_of_mem_keptBy` and `keptBy_equal`, `bestCandidates` with
  `mem_bestCandidates`, `bestCandidates_equal`, `bestCandidates_eq_nil_of_duplicateNames`
  and `bestCandidates_eq_nil_of_duplicateSubjects`, `applyTie_refuse`, `applyTie_of_chosen`,
  `selectWith_chosen_unique`, `selectWith_tie`, `selectWith_chosen_of_only`,
  `Candidate.excluded_of_no_claim_about`, `selectWith_other_subject_not_chosen` and
  `selectWith_tieBroken_admitted`.

**Changed in meaning, relative to the third version.** A requirement that states no subject
is now asked of each candidate about the candidate's own subject, so that a claim counts for
a candidate only when it is about that candidate. This changes which claims count, and is
neither stronger nor weaker than the reading by the requirement as written:

1. a candidate whose only claim with the id states the candidate's subject was excluded
   before (the requirement read only claims that state no subject) and is admitted now;
2. a proven claim that states no subject used to meet the requirement and no longer does;
3. a refuted claim that states no subject used to exclude the candidate and no longer
   applies, since the assurance model reads for a requirement only the claims about its
   subject;
4. a claim derived by the assurance model's `deriveFrom` states no subject, so it meets no
   requirement asked about a candidate's subject;
5. a refuted claim that states the candidate's subject had no effect before and now excludes
   the candidate, unless its range is provably elsewhere;
6. a claim about the candidate's subject that carries an assumption, or is below the level
   asked, had no effect before and now counts, as such a claim that states no subject counted
   before: over the same range as a claim that meets the requirement, it makes the requirement
   unmet, unless a claim over another range serves it; over a range that no supporting claim
   states, it leaves a met requirement met, when its range is well-formed and it is not a
   refutation that applies (item 5).

The list is not exhaustive. The rule is this: for a requirement that states no subject, a
claim of the candidate counts exactly when its subject is the candidate's own, where before
it counted exactly when it stated no subject; what a claim that counts does to the verdict is
the assurance model's, unchanged. `admitted` now gives no candidate when names or subjects
are repeated (`admitted_eq_nil_of_duplicateNames`, `admitted_eq_nil_of_duplicateSubjects`),
and `mem_admitted` has the added hypotheses that they are distinct.

Relative to the fourth version, where a candidate was asked the profile alone:

* `Selection.Candidate` has the field `own`, the requirements the candidate asks of its own
  evidence, empty unless given. `Candidate.profile p` is `c.own ++ p.map (retarget c.subject)`:
  the own requirements are passed to the assurance model as they are written, before the
  profile. For a candidate whose `own` is empty, which is every candidate written without the
  field, the profile and the facts are those of the fourth version
  (`Candidate.profile_of_own_nil`, `Candidate.facts_of_own_nil`), so every statement about
  `c.profile p` or `c.facts p` reads as before for such candidates;
* `Candidate.facts_claims_perm` and `selectWith_claims_perm` also ask that the own requirements
  are kept;
* `Candidate.excluded_of_unmet`, `Candidate.meets_of_exclusions_nil`,
  `selectWith_chosen_meets` and `Selection.Admitted.meets` are unchanged in statement, and the
  profile they state includes the own requirements; `selectWith_chosen_supported` is
  unchanged in statement and covers the requirements of `p` only;
* new: `Candidate.profile_of_own_nil`, `Candidate.facts_of_own_nil` and
  `Candidate.excluded_of_no_own_claim_about`;
* `Candidate.profile` is defined by `Candidate.asked`, the construction that the selection
  with allowed assumptions shares; `Candidate.profile_eq` states it as above.

The order of the exclusion steps and the rule that an excluded candidate is recorded with the
reasons of the first step that excludes it are unchanged. An own requirement that is unmet is
therefore recorded only for a candidate that is not ambiguous and within every hard
constraint; whether the record should list the reasons of every step is not decided here.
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
  /-- The names are distinct, and these subjects are each the subject of two candidates or
  more, so a claim about one of them would count for each of those candidates. -/
  | duplicateSubjects (subjects : List String)
  /-- No candidate is admissible. -/
  | refused
  deriving DecidableEq, Repr

/-- A candidate as it is given to `selectWith`: its name, the subject that its claims must be
about, its values and the claims at hand for it. The verdict is not a field: `selectWith`
computes it. -/
structure Candidate where
  name : String
  /-- What the claims of this candidate must be about, for the requirements of the profile
  that state no subject. The path that builds candidates from realizations computes it: the
  compute site, and the printed text of the code generated for the candidate. This module
  does not build candidates, and reads the field as it is given. -/
  subject : String
  /-- The known values, one entry for a metric. -/
  values : List (Metric × Nat)
  /-- The claims at hand for this candidate. They are passed to the assurance model, and
  read nowhere else. -/
  claims : List Assurance.Claim
  /-- The requirements that this candidate asks of its own evidence, each as it is written,
  checked before the profile and beside it. The path that builds candidates from
  realizations computes them (the requirement on the realization's claim about the candidate's
  generated code). A candidate written by hand has none, and is then judged under the profile
  alone, as before this field (`Candidate.profile_of_own_nil`, `Candidate.facts_of_own_nil`). -/
  own : Assurance.Profile := []
  deriving Repr

/-- The requirement `r`, asked about `subject` when it states no subject. A requirement that
states a subject is returned as it is written. -/
def retarget (subject : String) (r : Assurance.Requirement) : Assurance.Requirement :=
  match r.subject with
  | none => { r with subject := some subject }
  | some _ => r

/-- **The requirements asked of a candidate**, in a form `α` of a requirement: the candidate's
own requirements (`Candidate.own`), each as written and put in that form by `ofOwn`, then the
requirements of the profile `p`, each passed through `onSubject` with the candidate's subject.
It is the construction of what a candidate is asked with one form `ofOwn` for every own
requirement: `Candidate.profile` is it for plain requirements, and `Candidate.allowingProfile`
for requirements with allowed assumptions, so
the paths that evaluate them (the verdict of `selectWith`, of `selectWithAllowing`, and the
checks of the diagnostics) read the same requirements. `Candidate.allowingProfileWith`, which
takes the allowing forms of the own requirements as a list, is the general form:
`c.asked ofOwn retargetAllowing p` is `c.allowingProfileWith (·.own.map ofOwn) p`. -/
def Candidate.asked {α : Type} (ofOwn : Assurance.Requirement → α)
    (onSubject : String → α → α) (p : List α) (c : Candidate) : List α :=
  c.own.map ofOwn ++ p.map (onSubject c.subject)

/-- The profile `p` as it is asked of the candidate (`Candidate.asked`): the candidate's own
requirements (`Candidate.own`), as written, then the requirements of `p`, each that states no
subject about the candidate's own subject, and the others as written
(`Candidate.profile_eq`). -/
def Candidate.profile (p : Assurance.Profile) (c : Candidate) : Assurance.Profile :=
  c.asked id retarget p

/-- What is known of a candidate under the profile `p`: its name, its values, and the verdict
of `Assurance.check` on its claims for `p` as it is asked of the candidate
(`Candidate.profile`). -/
def Candidate.facts (p : Assurance.Profile) (c : Candidate) : Facts :=
  { name := c.name, values := c.values, assurance := Assurance.check c.claims (c.profile p) }

/-- The record of a selection: the profile the verdicts were computed under, when the
selection computed them, the names of every candidate that was considered, each
excluded candidate with its reasons, the steps of the comparison of the others in the order
they were taken, and the decision. Every list is in the order of the names. -/
structure Record where
  /-- The assurance profile under which every candidate's verdict was computed, as it was
  given: `selectWith` states it (`selectWith_profile`), and asks each requirement without a
  subject about the candidate's own (`Candidate.profile`). It is `none` only in the value of
  the private comparison `select`, which is given the verdicts, in a record written by hand,
  and in the record of `selectRecordAllowing` for a profile that allows an assumption: this
  field has no place for an allowed list, so such a profile is not stated here, and a record
  that states a profile is one in which no assumption was allowed
  (`selectRecordAllowing_profile_eq_none_iff`). -/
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

/-- The candidates that the objectives leave: each objective in turn keeps the candidates with
its best value. It is the comparison of step 3 without its record and without its early end,
and the statements about a tie are made with it. -/
def keptBy : List Metric → List Facts → List Facts
  | [], s => s
  | m :: ms, s =>
    keptBy ms (s.filter fun c => c.value? m == some (best m (s.filterMap (·.value? m))))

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

namespace Selection

/-- The requirement `r` with allowed assumptions, asked about `subject` when it states no
subject (`retarget`), with its allowed list unchanged. -/
def retargetAllowing (subject : String) (r : Assurance.AllowingRequirement) :
    Assurance.AllowingRequirement :=
  { r with toRequirement := retarget subject r.toRequirement }

/-- What a candidate is asked, with its own requirements in the form `ownAllowing` gives them,
then the requirements of `p`, each that states no subject about the candidate's own subject
(`retargetAllowing`). `Candidate.allowingProfile p c` is
`c.allowingProfileWith (·.own.map fun r => { toRequirement := r }) p`. -/
def Candidate.allowingProfileWith (ownAllowing : Candidate → Assurance.AllowingProfile)
    (p : Assurance.AllowingProfile) (c : Candidate) : Assurance.AllowingProfile :=
  ownAllowing c ++ p.map (retargetAllowing c.subject)

/-- The allowing profile `p` as it is asked of the candidate (`Candidate.asked`, as for
`Candidate.profile`): the candidate's own requirements (`Candidate.own`), each as written and
with no assumption allowed, then the requirements of `p`, each that states no subject about the
candidate's own subject (`retargetAllowing`), with its allowed list unchanged. Without their
allowed lists, these are the requirements of `Candidate.profile`
(`Candidate.allowingProfile_requirements`). An own requirement allows nothing because
`Plan.check`, which checks the same requirement on the same claims, checks it with
`Assurance.check`, which allows no assumption. -/
def Candidate.allowingProfile (p : Assurance.AllowingProfile) (c : Candidate) :
    Assurance.AllowingProfile :=
  c.asked (fun r => { toRequirement := r }) retargetAllowing p

/-- The verdict of `Assurance.checkAllowing`: `met` when it reports nothing, and otherwise
`unmet` with the requirements that it reports, without their allowed lists. -/
def allowingVerdict (cs : List Assurance.Claim) (p : Assurance.AllowingProfile) :
    Assurance.Verdict :=
  match Assurance.checkAllowing cs p with
  | [] => .met
  | f@(_ :: _) => .unmet (f.map (·.toRequirement))

/-- What is known of a candidate under the allowing profile `p`: its name, its values, and the
verdict of `Assurance.checkAllowing` on its claims for `p` as it is asked of the candidate. -/
def Candidate.factsAllowing (p : Assurance.AllowingProfile) (c : Candidate) : Facts :=
  { name := c.name, values := c.values,
    assurance := allowingVerdict c.claims (c.allowingProfile p) }

/-- The assumptions that the candidate's verdict under `p` may rest on: each assumption that a
claim of the candidate carries (`Assurance.Claim.carried`), that a requirement of `p`, as it is
asked of the candidate, reads, and that this requirement allows; each once. It reads only the
status and the assumptions that a claim states itself: the assumptions of its premises are not
followed. It is the flat view of `adoptedBy`, the one function that the check of a plan under
a policy reads too (`Candidate.adopted_eq`). -/
def Candidate.adopted (p : Assurance.AllowingProfile) (c : Candidate) : List String :=
  adoptedNames (adoptedBy c.claims (c.allowingProfile p))

/-- The failing requirements of the candidate under `p`, as `Assurance.checkAllowing` reports
them, each with its allowed list and with the reasons why the candidate's claims do not meet
it (`Assurance.Requirement.refusals`). -/
def Candidate.refusals (p : Assurance.AllowingProfile) (c : Candidate) :
    List (Assurance.AllowingRequirement × List Assurance.Refusal) :=
  (Assurance.checkAllowing c.claims (c.allowingProfile p)).map fun r =>
    (r, r.toRequirement.refusals r.allowed c.claims)

/-- The record of a selection with allowed assumptions. -/
structure AllowingRecord where
  /-- The allowing profile, as it was given. -/
  profile : Assurance.AllowingProfile
  /-- The record of the selection. Its `profile` is the requirements of `profile` without their
  allowed lists. -/
  record : Record
  /-- For each candidate that `record` excludes and whose claims do not meet `profile`, in the
  order of `record.excluded`: its name and `Candidate.refusals`. -/
  refusals : List (String × List (Assurance.AllowingRequirement × List Assurance.Refusal))
  /-- The candidate that the decision names (`chosen` or `tieBroken`), with the assumptions
  that its verdict may rest on (`Candidate.adopted`); `none` when the decision names none. An
  empty list means that the claims meet the profile under the plain `Assurance.check`
  (`selectWithAllowing_unconditional`): no claim that a requirement reads states an assumption
  that the verdict rests on. Assumptions that the premises of a claim rest on and that the
  claim does not name are not seen. -/
  adopted : Option (String × List String)
  deriving DecidableEq, Repr

/-- The name of the candidate that the decision names: the chosen one, or the one that a tie
rule chose. -/
def Decision.decided : Decision → Option String
  | .chosen n _ => some n
  | .tieBroken n _ => some n
  | _ => none

end Selection

open Selection (AllowingRecord)

/-- The candidate with the name `n`, when the names are distinct; `none` when no candidate has
it or when a name is that of two candidates. -/
def findByName (ks : List Candidate) (n : String) : Option Candidate :=
  if (ks.map (·.name)).Nodup then ks.find? (·.name == n) else none

/-- The profile that the record of `selectRecordAllowing` states: the requirements of `p`
when none allows an assumption, and `none` otherwise, since `Record.profile` has no place for
an allowed list. -/
def recordProfile (p : Assurance.AllowingProfile) : Option Assurance.Profile :=
  if p.all (·.allowed.isEmpty) then some (p.map (·.toRequirement)) else none

/-- Whether `ownAllowing` allows a name on some candidate's own requirements. Computed, never
passed in. -/
def allowsOwn (ownAllowing : Candidate → Assurance.AllowingProfile) (cs : List Candidate) : Bool :=
  cs.any fun c => (ownAllowing c).any (!·.allowed.isEmpty)

/-- **The one body of the selection with allowed assumptions.** The comparison of `select` on
the verdicts of `Assurance.checkAllowing` for what each candidate is asked
(`Candidate.allowingProfileWith`), where `ownAllowing` puts the own requirements in their
allowing form. When the names are distinct and a subject is that of two candidates, the
decision is `duplicateSubjects` and nothing is evaluated. The record's strict view
(`Record.profile`) is `some` only when neither `p` nor `ownAllowing` on any candidate allows a
name (`recordProfile`, `allowsOwn`). -/
def selectRecordWith (ownAllowing : Candidate → Assurance.AllowingProfile)
    (p : Assurance.AllowingProfile) (q : Quality.Requirement) (cs : List Candidate) : Record :=
  let profile := if allowsOwn ownAllowing cs then none else recordProfile p
  if (cs.map (·.name)).Nodup ∧ ¬ (cs.map (·.subject)).Nodup then
    { profile := profile, considered := sortNames (cs.map (·.name)), excluded := [],
      comparison := [],
      decision := .duplicateSubjects (repeated (sortNames (cs.map (·.subject)))) }
  else
    { select q (cs.map fun c =>
        { name := c.name, values := c.values,
          assurance := Selection.allowingVerdict c.claims (c.allowingProfileWith ownAllowing p) })
      with profile := profile }

/-- The selection with allowed assumptions on `selectRecordWith`, with the reasons of the
failing requirements and the assumptions that the decided candidate rests on, each computed on
what the candidate is asked (`Candidate.allowingProfileWith ownAllowing p`); the adopted names
are those of `adoptedBy`. -/
def selectWithAllowingWith (ownAllowing : Candidate → Assurance.AllowingProfile)
    (p : Assurance.AllowingProfile) (q : Quality.Requirement) (cs : List Candidate) :
    AllowingRecord :=
  let r := selectRecordWith ownAllowing p q cs
  { profile := p, record := r,
    refusals := r.excluded.filterMap fun e =>
      (findByName cs e.1).bind fun c =>
        match (Assurance.checkAllowing c.claims (c.allowingProfileWith ownAllowing p)).map
            fun r => (r, r.toRequirement.refusals r.allowed c.claims) with
        | [] => none
        | rs@(_ :: _) => some (e.1, rs),
    adopted := r.decision.decided.bind fun n => (findByName cs n).map fun c =>
      (n, adoptedNames (adoptedBy c.claims (c.allowingProfileWith ownAllowing p))) }

/-- The record of `selectWithAllowing`: the selection of `selectWith`, with the verdicts
computed by `Assurance.checkAllowing` (`Candidate.factsAllowing`). Its profile is
`recordProfile p`. It is `selectRecordWith` with every own requirement allowing nothing
(`selectRecordAllowing_eq`). -/
def selectRecordAllowing (p : Assurance.AllowingProfile) (q : Quality.Requirement)
    (cs : List Candidate) : Record :=
  selectRecordWith (fun c => c.own.map fun r => { toRequirement := r }) p q cs

/-- **The selection, with the evidence judged under one profile with allowed assumptions.**
It is `selectWith` with `Assurance.checkAllowing` in place of `Assurance.check`
(`selectRecordAllowing`), together with the reasons of the failing requirements and the
assumptions that the decided candidate rests on (`Selection.AllowingRecord`). It is
`selectWithAllowingWith` with every own requirement allowing nothing
(`selectWithAllowing_eq`). -/
def selectWithAllowing (p : Assurance.AllowingProfile) (q : Quality.Requirement)
    (cs : List Candidate) : AllowingRecord :=
  selectWithAllowingWith (fun c => c.own.map fun r => { toRequirement := r }) p q cs

/-- With own requirements that allow nothing, no own requirement allows a name. -/
theorem allowsOwn_lift (cs : List Candidate) :
    allowsOwn (fun c => c.own.map fun r => ({ toRequirement := r } :
      Assurance.AllowingRequirement)) cs = false := by
  simp [allowsOwn]

/-- `selectRecordAllowing`, unfolded. -/
theorem selectRecordAllowing_eq (p : Assurance.AllowingProfile) (q : Quality.Requirement)
    (cs : List Candidate) :
    selectRecordAllowing p q cs =
      if (cs.map (·.name)).Nodup ∧ ¬ (cs.map (·.subject)).Nodup then
        { profile := recordProfile p, considered := sortNames (cs.map (·.name)),
          excluded := [], comparison := [],
          decision := .duplicateSubjects (repeated (sortNames (cs.map (·.subject)))) }
      else
        { select q (cs.map (Candidate.factsAllowing p)) with profile := recordProfile p } := by
  unfold selectRecordAllowing selectRecordWith
  rw [allowsOwn_lift]
  rfl

/-- `selectWithAllowing`, unfolded. -/
theorem selectWithAllowing_eq (p : Assurance.AllowingProfile) (q : Quality.Requirement)
    (cs : List Candidate) :
    selectWithAllowing p q cs =
      let r := selectRecordAllowing p q cs
      { profile := p, record := r,
        refusals := r.excluded.filterMap fun e =>
          (findByName cs e.1).bind fun c =>
            match c.refusals p with
            | [] => none
            | rs@(_ :: _) => some (e.1, rs),
        adopted := r.decision.decided.bind fun n =>
          (findByName cs n).map fun c => (n, c.adopted p) } :=
  rfl

/-- **The selection, with the evidence judged by the assurance model under one profile.** The
profile `p` is given once, for all candidates. The verdict of each candidate is that of
`Evident.Verification.Assurance.check` on the candidate's own claims for `p`, where each
requirement that states no subject is asked about the candidate's own subject
(`Candidate.facts`, `Candidate.profile`), and no other verdict enters. The record states the
profile. When the names are distinct and a subject is that of two candidates, the decision is
`duplicateSubjects` and nothing is evaluated: such candidates could share a claim. This
function reads no claim and compares no status: it is the strict case of
`selectWithAllowing`, the profile read with no allowed assumption (`selectWith_eq`), whose
verdicts are those of `Assurance.check` (`selectWith_def`). -/
def selectWith (p : Assurance.Profile) (q : Quality.Requirement) (cs : List Candidate) :
    Record :=
  (selectWithAllowing (p.map fun r => { toRequirement := r }) q cs).record

/-- With nothing allowed, the verdict is that of `Assurance.check`
(`Assurance.checkAllowing_nil`). -/
private theorem factsAllowing_lift (p : Assurance.Profile) (c : Candidate) :
    c.factsAllowing (p.map fun r => { toRequirement := r }) = c.facts p := by
  have hp : c.allowingProfile (p.map fun r => { toRequirement := r }) =
      (c.profile p).map fun r => { toRequirement := r } := by
    simp only [Candidate.allowingProfile, Candidate.profile, Candidate.asked, List.map_append,
      List.map_map, Function.comp_def, id]
    rfl
  unfold Candidate.factsAllowing Candidate.facts Selection.allowingVerdict
  rw [hp, Assurance.checkAllowing_nil]
  congr 1
  unfold Assurance.check
  generalize Assurance.failing c.claims (c.profile p) = f
  cases f <;> simp [List.map_map, Function.comp_def]

/-- A profile read with no allowed assumption states itself. -/
private theorem recordProfile_lift (p : Assurance.Profile) :
    recordProfile (p.map fun r => ({ toRequirement := r } : Assurance.AllowingRequirement)) =
      some p := by
  unfold recordProfile
  rw [ite_eq_left (by simp), List.map_map]
  exact congrArg some (List.map_id p)

/-- `selectWith`, unfolded: the comparison on the verdicts of `Assurance.check`, with the
profile stated. -/
theorem selectWith_def (p : Assurance.Profile) (q : Quality.Requirement)
    (cs : List Candidate) :
    selectWith p q cs =
      if (cs.map (·.name)).Nodup ∧ ¬ (cs.map (·.subject)).Nodup then
        { profile := some p, considered := sortNames (cs.map (·.name)), excluded := [],
          comparison := [],
          decision := .duplicateSubjects (repeated (sortNames (cs.map (·.subject)))) }
      else { select q (cs.map (Candidate.facts p)) with profile := some p } := by
  have hf : Candidate.factsAllowing (p.map fun r => { toRequirement := r }) =
      Candidate.facts p := funext (factsAllowing_lift p)
  show selectRecordAllowing _ q cs = _
  rw [selectRecordAllowing_eq, recordProfile_lift, hf]

/-- The candidates without a reason to exclude them that the objectives leave, in the order
of their names, when the names and the subjects of `ks` are distinct: those among which
`selectWith` has to decide. None otherwise, in exactly the cases that `selectWith` refuses
with `duplicateNames` or `duplicateSubjects` and evaluates nothing, as for `admitted`:
candidates with one subject could hold one claim about it, and it would count for each of
them. -/
def bestCandidates (p : Assurance.Profile) (q : Quality.Requirement) (ks : List Candidate) :
    List Facts :=
  if (ks.map (·.name)).Nodup ∧ (ks.map (·.subject)).Nodup then
    keptBy q.objectives
      ((sortByName (ks.map (Candidate.facts p))).filter fun c => (exclusions q c).isEmpty)
  else []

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
  ∃ v v', c.value? m = some v ∧ c'.value? m = some v' ∧ m.NoWorse v v'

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
    m.NoWorse (best m vs) v := by
  unfold Metric.NoWorse best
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

private theorem compareByObjectives_ne_duplicateSubjects :
    ∀ (ms : List Metric) (s : List Facts) (ss : List String),
      (compareByObjectives ms s).2 ≠ .duplicateSubjects ss
  | [], _, _ => by simp [compareByObjectives]
  | m :: ms, s, ss => by
    simp only [compareByObjectives]
    split
    · split
      · simp
      · exact compareByObjectives_ne_duplicateSubjects ms _ ss
    · simp

private theorem decideSurvivors_ne_duplicateSubjects (ms : List Metric) (s : List Facts)
    (ss : List String) : (decideSurvivors ms s).2 ≠ .duplicateSubjects ss := by
  unfold decideSurvivors
  split
  · simp
  · simp
  · exact compareByObjectives_ne_duplicateSubjects ms s ss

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

/-! ### The candidates that the objectives leave -/

theorem keptBy_nil : ∀ ms : List Metric, keptBy ms [] = []
  | [] => rfl
  | _ :: ms => by simpa [keptBy] using keptBy_nil ms

/-- The candidates left are among those compared. -/
theorem mem_of_mem_keptBy :
    ∀ (ms : List Metric) {s : List Facts} {c : Facts}, c ∈ keptBy ms s → c ∈ s
  | [], _, _, h => h
  | _ :: ms, _, _, h => (List.mem_filter.1 (mem_of_mem_keptBy ms h)).1

/-- **The candidates left are equal on every objective.** -/
theorem keptBy_equal :
    ∀ (ms : List Metric) {s : List Facts} {c c' : Facts}, c ∈ keptBy ms s → c' ∈ keptBy ms s →
      ∀ m ∈ ms, c.value? m = c'.value? m
  | [], _, _, _, _, _, _, hm => by cases hm
  | m :: ms, _, c, c', hc, hc', m', hm' => by
    rcases List.mem_cons.1 hm' with rfl | hm'
    · have h := (List.mem_filter.1 (mem_of_mem_keptBy ms hc)).2
      have h' := (List.mem_filter.1 (mem_of_mem_keptBy ms hc')).2
      rw [beq_iff_eq] at h h'
      rw [h, h']
    · exact keptBy_equal ms hc hc' m' hm'

private theorem best_singleton (m : Metric) (v : Nat) : best m [v] = v := by
  unfold best
  split <;> rfl

/-- One candidate with a value for every objective is left by them. -/
private theorem keptBy_singleton :
    ∀ (ms : List Metric) (c : Facts), (∀ m ∈ ms, (c.value? m).isSome) → keptBy ms [c] = [c]
  | [], _, _ => rfl
  | m :: ms, c, h => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h m (List.mem_cons_self ..))
    have hk : ([c].filter fun c' => c'.value? m == some (best m ([c].filterMap (·.value? m))))
        = [c] := by
      simp [hv, best_singleton]
    rw [keptBy, hk]
    exact keptBy_singleton ms c fun m' hm' => h m' (List.mem_cons_of_mem _ hm')

/-- When every candidate compared has a value for every objective and the objectives do not
leave exactly one, the comparison ends in the tie of those they leave. -/
private theorem compareByObjectives_tie_of_kept :
    ∀ (ms : List Metric) (s : List Facts), (∀ m ∈ ms, ∀ c ∈ s, (c.value? m).isSome) →
      (∀ c, keptBy ms s ≠ [c]) →
      (compareByObjectives ms s).2 = .tie ((keptBy ms s).map (·.name))
  | [], _, _, _ => rfl
  | m :: ms, s, hv, hk => by
    have hall : (s.all fun c => (c.value? m).isSome) = true :=
      List.all_eq_true.2 fun c hc => hv m (List.mem_cons_self ..) c hc
    simp only [compareByObjectives, hall, ↓reduceIte]
    split
    · next c hc =>
      refine absurd ?_ (hk c)
      rw [keptBy, hc]
      exact keptBy_singleton ms c fun m' hm' =>
        hv m' (List.mem_cons_of_mem _ hm') c
          (List.mem_filter.1 (hc ▸ List.mem_singleton_self c)).1
    · exact compareByObjectives_tie_of_kept ms _
        (fun m' hm' c hc => hv m' (List.mem_cons_of_mem _ hm') c (List.mem_filter.1 hc).1) hk

/-- A candidate chosen by the comparison is the only one compared with its values on the
objectives. -/
private theorem compareByObjectives_chosen_unique :
    ∀ (ms : List Metric) (s : List Facts) {n : String} {d : Option Metric},
      (compareByObjectives ms s).2 = .chosen n d →
      ∃ c ∈ s, c.name = n ∧ ∀ c' ∈ s, (∀ m ∈ ms, c'.value? m = c.value? m) → c' = c
  | [], _, _, _, h => by simp [compareByObjectives] at h
  | m :: ms, s, n, d, h => by
    simp only [compareByObjectives] at h
    split at h
    · split at h
      · next c hc =>
        cases h
        have hmem := hc ▸ List.mem_singleton_self c
        refine ⟨c, (List.mem_filter.1 hmem).1, rfl, fun c' hc' he => ?_⟩
        have hin : c' ∈ s.filter fun c =>
            c.value? m == some (best m (s.filterMap (·.value? m))) :=
          List.mem_filter.2 ⟨hc', by
            rw [he m (List.mem_cons_self ..)]
            exact (List.mem_filter.1 hmem).2⟩
        rw [hc] at hin
        exact List.mem_singleton.1 hin
      · obtain ⟨c, hc, hn, hu⟩ := compareByObjectives_chosen_unique ms _ h
        obtain ⟨hcs, hcv⟩ := List.mem_filter.1 hc
        exact ⟨c, hcs, hn, fun c' hc' he =>
          hu c' (List.mem_filter.2 ⟨hc', by rw [he m (List.mem_cons_self ..)]; exact hcv⟩)
            fun m' hm' => he m' (List.mem_cons_of_mem _ hm')⟩
    · cases h

/-- A list without a repetition that has `x` and whose elements are all `x` is `[x]`. -/
private theorem eq_singleton_of_nodup {β : Type} {x : β} :
    ∀ {l : List β}, l.Nodup → x ∈ l → (∀ y ∈ l, y = x) → l = [x]
  | [], _, hx, _ => by cases hx
  | [a], _, _, h => by rw [h a (List.mem_singleton_self a)]
  | a :: b :: t, hn, _, h => by
    have hab : a = b :=
      (h a (List.mem_cons_self ..)).trans
        (h b (List.mem_cons_of_mem _ (List.mem_cons_self ..))).symm
    exact absurd (hab ▸ List.mem_cons_self ..) (List.nodup_cons.1 hn).1

/-! ### The tie rule -/

theorem applyTie_refuse (d : Decision) : applyTie .refuse d = d := by
  cases d <;> rfl

theorem applyTie_of_chosen (t : TieRule) (n : String) (m : Option Metric) :
    applyTie t (.chosen n m) = .chosen n m := by
  cases t <;> rfl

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

theorem applyTie_duplicateSubjects {t : TieRule} {d : Decision} {ss : List String}
    (h : applyTie t d = .duplicateSubjects ss) : d = .duplicateSubjects ss := by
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

/-- **A chosen candidate is not tied.** No other survivor has its values on every
objective. -/
private theorem select_chosen_unique {n : String} {d : Option Metric}
    (h : (select q cs).decision = .chosen n d) :
    ∃ c ∈ survivors q cs, c.name = n ∧
      ∀ c' ∈ survivors q cs, (∀ m ∈ q.objectives, c'.value? m = c.value? m) → c' = c := by
  by_cases hn : (cs.map (·.name)).Nodup
  · rw [select_decision_of_nodup hn] at h
    have h := applyTie_chosen h
    unfold decideSurvivors at h
    split at h
    · cases h
    · next c hs =>
      cases h
      refine ⟨c, mem_survivors_sortByName.1 (hs ▸ List.mem_singleton_self c), rfl,
        fun c' hc' _ => ?_⟩
      have hc' := mem_survivors_sortByName.2 hc'
      rw [hs] at hc'
      exact List.mem_singleton.1 hc'
    · obtain ⟨c, hc, hcn, hu⟩ := compareByObjectives_chosen_unique _ _ h
      exact ⟨c, mem_survivors_sortByName.1 hc, hcn,
        fun c' hc' he => hu c' (mem_survivors_sortByName.2 hc') he⟩
  · rw [select_decision_of_not_nodup hn] at h
    cases h

/-- **A tie is the decision, by default.** Under the rule `refuse`, when every survivor has a
value for every objective and the objectives leave two survivors or more, the decision is
the tie of those they leave. -/
private theorem select_tie (hn : (cs.map (·.name)).Nodup) (ht : q.tie = .refuse)
    (hv : ∀ c ∈ survivors q cs, ∀ m ∈ q.objectives, (c.value? m).isSome)
    (hk : 2 ≤ (keptBy q.objectives (survivors q (sortByName cs))).length) :
    (select q cs).decision =
      .tie ((keptBy q.objectives (survivors q (sortByName cs))).map (·.name)) := by
  have hv' : ∀ m ∈ q.objectives, ∀ c ∈ survivors q (sortByName cs), (c.value? m).isSome :=
    fun m hm c hc => hv c (mem_survivors_sortByName.1 hc) m hm
  rw [select_decision_of_nodup hn, ht, applyTie_refuse]
  generalize survivors q (sortByName cs) = s at hk hv' ⊢
  have hne : ∀ c, keptBy q.objectives s ≠ [c] := fun c hc => by
    rw [hc] at hk
    simp at hk
  unfold decideSurvivors
  split
  · rw [keptBy_nil] at hk
    exact absurd hk (by decide)
  · next c =>
    exact absurd (keptBy_singleton _ c fun m hm => hv' m hm c (List.mem_singleton_self c))
      (hne c)
  · exact compareByObjectives_tie_of_kept _ _ hv' hne

/-- **The only survivor is chosen**, without a comparison. -/
private theorem select_chosen_of_only (hn : (cs.map (·.name)).Nodup) {c : Facts}
    (hc : c ∈ survivors q cs) (ho : ∀ c' ∈ survivors q cs, c' = c) :
    (select q cs).decision = .chosen c.name none := by
  have hs : survivors q (sortByName cs) = [c] := by
    refine eq_singleton_of_nodup ?_ (mem_survivors_sortByName.2 hc)
      fun y hy => ho y (mem_survivors_sortByName.1 hy)
    have hnames : ((sortByName cs).map (·.name)).Nodup :=
      ((List.mergeSort_perm cs _).map (·.name)).nodup_iff.2 hn
    have hnd : (sortByName cs).Nodup :=
      List.Pairwise.of_map (S := (· ≠ ·)) (·.name)
        (fun _ _ (h : _ ≠ _) hab => h (congrArg Facts.name hab)) hnames
    exact hnd.sublist List.filter_sublist
  rw [select_decision_of_nodup hn, hs]
  exact applyTie_of_chosen _ _ _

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

/-- The comparison on facts, which have no subject, never gives `duplicateSubjects`. -/
private theorem select_ne_duplicateSubjects (ss : List String) :
    (select q cs).decision ≠ .duplicateSubjects ss := by
  by_cases hn : (cs.map (·.name)).Nodup
  · rw [select_decision_of_nodup hn]
    exact fun h => decideSurvivors_ne_duplicateSubjects _ _ _ (applyTie_duplicateSubjects h)
  · rw [select_decision_of_not_nodup hn]
    exact Decision.noConfusion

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

/-- The names of the facts are the names of the candidates. -/
private theorem facts_names (p : Assurance.Profile) (ks : List Candidate) :
    (ks.map (Candidate.facts p)).map (·.name) = ks.map (·.name) := by
  rw [List.map_map]
  rfl

/-- Unless the names are distinct and a subject is repeated, `selectWith` is the comparison on
the verdicts that it computes. -/
private theorem selectWith_select
    (h : ¬ ((ks.map (·.name)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup)) :
    selectWith p q ks = { select q (ks.map (Candidate.facts p)) with profile := some p } := by
  rw [selectWith_def, ite_eq_right h]

/-- A decision of `selectWith` other than `duplicateSubjects` is that of the comparison. -/
private theorem selectWith_decision_select {dec : Decision}
    (hd : (selectWith p q ks).decision = dec) (hne : ∀ ss, dec ≠ .duplicateSubjects ss) :
    (select q (ks.map (Candidate.facts p))).decision = dec := by
  rw [selectWith_def] at hd
  by_cases hc : (ks.map (·.name)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup
  · rw [ite_eq_left hc] at hd
    exact absurd hd.symm (hne _)
  · rw [ite_eq_right hc] at hd
    exact hd

/-- The record states the profile that the verdicts were computed under. -/
theorem selectWith_profile (p : Assurance.Profile) (q : Quality.Requirement)
    (ks : List Candidate) : (selectWith p q ks).profile = some p := by
  rw [selectWith_def]
  split <;> rfl

/-- `select` states no profile. -/
private theorem select_profile (q : Quality.Requirement) (cs : List Facts) :
    (select q cs).profile = none := by
  unfold select
  split <;> rfl

/-- A requirement that states no subject is asked about the candidate's. -/
theorem Selection.retarget_of_none {r : Assurance.Requirement} (subject : String)
    (h : r.subject = none) :
    Selection.retarget subject r = { r with subject := some subject } := by
  unfold Selection.retarget
  rw [h]

/-- A requirement that states a subject is asked as it is written. -/
theorem Selection.retarget_of_some {r : Assurance.Requirement} (subject : String) {s : String}
    (h : r.subject = some s) : Selection.retarget subject r = r := by
  unfold Selection.retarget
  rw [h]

/-- Only the subject changes: the id of the claim, the level and the range are the
requirement's. -/
theorem Selection.retarget_same (subject : String) (r : Assurance.Requirement) :
    (Selection.retarget subject r).claim = r.claim ∧
      (Selection.retarget subject r).required = r.required ∧
      (Selection.retarget subject r).domain = r.domain := by
  unfold Selection.retarget
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- The profile as it is asked of the candidate: its own requirements as written, then the
requirements of `p`, each through `retarget` with the candidate's subject. -/
theorem Candidate.profile_eq (p : Assurance.Profile) (c : Candidate) :
    c.profile p = c.own ++ p.map (Selection.retarget c.subject) := by
  unfold Candidate.profile Candidate.asked
  rw [List.map_id]

/-- **Without own requirements, the profile alone.** A candidate whose `own` is empty, as for
every candidate written without the field, is asked the profile `p` alone, each requirement
that states no subject about the candidate's own subject: the profile of the version before
the field. -/
theorem Candidate.profile_of_own_nil {c : Candidate} (h : c.own = []) :
    c.profile p = p.map (Selection.retarget c.subject) := by
  rw [Candidate.profile_eq, h, List.nil_append]

/-- Without own requirements, what is known of a candidate is what the version before the
field computed: its name, its values and the verdict of `Assurance.check` on its claims for
the profile alone. -/
theorem Candidate.facts_of_own_nil {c : Candidate} (h : c.own = []) :
    c.facts p =
      ⟨c.name, c.values, Assurance.check c.claims (p.map (Selection.retarget c.subject))⟩ := by
  unfold Candidate.facts
  rw [Candidate.profile_of_own_nil h]

/-- A candidate without a reason under the profile `p` is not ambiguous, meets every hard
constraint with a value that is present, and its claims meet `p` as it is asked of the
candidate, by the verdict of `Assurance.check`. -/
theorem Candidate.meets_of_exclusions_nil {c : Candidate}
    (h : exclusions q (c.facts p) = []) :
    ambiguities (c.facts p) = [] ∧ (∀ b ∈ q.hard, (c.facts p).Meets b) ∧
      Assurance.check c.claims (c.profile p) = .met :=
  Evidentc.Realization.meets_of_exclusions_nil h

/-- **No fallback.** A name chosen by `selectWith` is the name of a candidate that was given,
and that candidate has no reason to be excluded under the profile. -/
theorem selectWith_chosen_mem {n : String} {d : Option Metric}
    (h : (selectWith p q ks).decision = .chosen n d) :
    ∃ c ∈ ks, c.name = n ∧ exclusions q (c.facts p) = [] := by
  have h' : (select q (ks.map (Candidate.facts p))).decision = .chosen n d :=
    selectWith_decision_select h fun _ => Decision.noConfusion
  obtain ⟨f, hf, hn, he⟩ := select_chosen_mem h'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
  exact ⟨c, hc, hn, he⟩

/-- **A chosen candidate is admissible, and its claims meet the one profile.** A candidate
chosen by `selectWith` is not ambiguous, meets every hard constraint, and its own claims meet
the profile `p` as it is asked of the candidate, by the verdict of `Assurance.check`. -/
theorem selectWith_chosen_meets {n : String} {d : Option Metric}
    (h : (selectWith p q ks).decision = .chosen n d) :
    ∃ c ∈ ks, c.name = n ∧ ambiguities (c.facts p) = [] ∧
      (∀ b ∈ q.hard, (c.facts p).Meets b) ∧
      Assurance.check c.claims (c.profile p) = .met := by
  obtain ⟨c, hc, hn, he⟩ := selectWith_chosen_mem h
  exact ⟨c, hc, hn, Candidate.meets_of_exclusions_nil he⟩

/-- **A tie is broken only by a stated rule.** A decision `tieBroken` occurs only when the
requirement states the rule `leastName`. Its name is one of the tied names and the least of
them, and each tied name is the name of a candidate that was given, without any reason to be
excluded under the profile: not ambiguous, within every hard constraint, and with claims that
meet the profile (`Candidate.meets_of_exclusions_nil`). -/
theorem selectWith_tieBroken {n : String} {names : List String}
    (h : (selectWith p q ks).decision = .tieBroken n names) :
    q.tie = .leastName ∧ n ∈ names ∧ (∀ n' ∈ names, n ≤ n') ∧
      ∀ n' ∈ names, ∃ c ∈ ks, c.name = n' ∧ exclusions q (c.facts p) = [] := by
  have h' : (select q (ks.map (Candidate.facts p))).decision = .tieBroken n names :=
    selectWith_decision_select h fun _ => Decision.noConfusion
  obtain ⟨ht, hmem, hle, hall⟩ := select_tieBroken h'
  refine ⟨ht, hmem, hle, fun n' hn' => ?_⟩
  obtain ⟨f, hf, hfn, he⟩ := hall n' hn'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
  exact ⟨c, hc, hfn, he⟩

/-- **The order of the candidates does not matter.** -/
theorem selectWith_perm (hp : ks.Perm ks') : selectWith p q ks = selectWith p q ks' := by
  have hn := (hp.map (·.name)).nodup_iff
  have hs := (hp.map (·.subject)).nodup_iff
  rw [selectWith_def, selectWith_def]
  by_cases hc : (ks.map (·.name)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup
  · have hc' : (ks'.map (·.name)).Nodup ∧ ¬ (ks'.map (·.subject)).Nodup :=
      ⟨hn.1 hc.1, fun h => hc.2 (hs.2 h)⟩
    rw [ite_eq_left hc, ite_eq_left hc', sortNames_perm (hp.map (·.name)),
      sortNames_perm (hp.map (·.subject))]
  · have hc' : ¬ ((ks'.map (·.name)).Nodup ∧ ¬ (ks'.map (·.subject)).Nodup) :=
      fun h => hc ⟨hn.2 h.1, fun h' => h.2 (hs.1 h')⟩
    rw [ite_eq_right hc, ite_eq_right hc', select_perm (hp.map _)]

/-- What is known of a candidate does not depend on the order of its claims
(`Assurance.check_perm`). -/
theorem Candidate.facts_claims_perm {c c' : Candidate} (hn : c.name = c'.name)
    (hs : c.subject = c'.subject) (hv : c.values = c'.values) (ho : c.own = c'.own)
    (hc : c.claims.Perm c'.claims) :
    c.facts p = c'.facts p := by
  unfold Candidate.facts
  rw [Candidate.profile_eq, Candidate.profile_eq, hn, hs, hv, ho, Assurance.check_perm hc]

/-- **The order of a candidate's claims does not matter.** Reordering the claims of each
candidate, by any `f` that keeps the name, the subject, the values and the own requirements of
a candidate and permutes its claims, gives the same record. -/
theorem selectWith_claims_perm (f : Candidate → Candidate)
    (h : ∀ c ∈ ks, (f c).name = c.name ∧ (f c).subject = c.subject ∧
      (f c).values = c.values ∧ (f c).own = c.own ∧ (f c).claims.Perm c.claims) :
    selectWith p q (ks.map f) = selectWith p q ks := by
  have hmap : (ks.map f).map (Candidate.facts p) = ks.map (Candidate.facts p) := by
    rw [List.map_map]
    exact List.map_congr_left fun c hc =>
      Candidate.facts_claims_perm (h c hc).1 (h c hc).2.1 (h c hc).2.2.1 (h c hc).2.2.2.1
        (h c hc).2.2.2.2
  have hn : (ks.map f).map (·.name) = ks.map (·.name) := by
    rw [List.map_map]
    exact List.map_congr_left fun c hc => (h c hc).1
  have hs : (ks.map f).map (·.subject) = ks.map (·.subject) := by
    rw [List.map_map]
    exact List.map_congr_left fun c hc => (h c hc).2.1
  rw [selectWith_def, selectWith_def]
  rw [hn, hs, hmap]

/-! ### The private theorems, for the verdicts of the assurance model -/

/-- **A tie is refused by default.** Under the rule `refuse`, which a requirement has unless
it states another, no decision of `selectWith` is `tieBroken`. -/
theorem selectWith_tie_not_broken (ht : q.tie = .refuse) (n : String) (names : List String) :
    (selectWith p q ks).decision ≠ .tieBroken n names := fun h =>
  select_tie_not_broken (cs := ks.map (Candidate.facts p)) ht n names
    (selectWith_decision_select h fun _ => Decision.noConfusion)

/-- **A chosen candidate is best on the first objective.** Every other candidate without a
reason to exclude it has a value for it, and that value is not better. Strictness and the
later objectives are not stated. -/
theorem selectWith_chosen_best_first {n : String} {d : Option Metric} {m : Metric}
    {ms : List Metric} (hq : q.objectives = m :: ms)
    (h : (selectWith p q ks).decision = .chosen n d) :
    ∃ c ∈ ks, c.name = n ∧ exclusions q (c.facts p) = [] ∧
      ∀ c' ∈ ks, exclusions q (c'.facts p) = [] →
        c'.facts p = c.facts p ∨ AtLeastAsGood m (c.facts p) (c'.facts p) := by
  have h' : (select q (ks.map (Candidate.facts p))).decision = .chosen n d :=
    selectWith_decision_select h fun _ => Decision.noConfusion
  obtain ⟨f, hf, hn, hbest⟩ := select_chosen_best_first hq h'
  obtain ⟨hfm, hfe⟩ := List.mem_filter.1 hf
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hfm
  exact ⟨c, hc, hn, List.isEmpty_iff.1 hfe, fun c' hc' he' =>
    hbest _ (List.mem_filter.2 ⟨List.mem_map_of_mem hc', List.isEmpty_iff.2 he'⟩)⟩

/-- The names are distinct whenever the decision is not `duplicateNames`. -/
private theorem selectWith_nodup {dec : Decision} (hd : (selectWith p q ks).decision = dec)
    (hne : ∀ ns, dec ≠ .duplicateNames ns) : (ks.map (·.name)).Nodup := by
  have h := select_duplicateNames_iff (q := q) (cs := ks.map (Candidate.facts p))
    (ns := repeated (sortNames (ks.map (·.name))))
  rw [facts_names] at h
  refine Classical.byContradiction fun hn => hne (repeated (sortNames (ks.map (·.name)))) ?_
  rw [← hd, selectWith_select fun hc => hn hc.1]
  exact h.2 ⟨hn, rfl⟩

/-- The facts of the survivors are those of the candidates without a reason. -/
private theorem mem_survivors_facts {f : Facts} :
    f ∈ survivors q (ks.map (Candidate.facts p)) ↔
      ∃ c ∈ ks, c.facts p = f ∧ exclusions q (c.facts p) = [] := by
  simp only [survivors, List.mem_filter, List.mem_map, List.isEmpty_iff]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, he⟩
    exact ⟨c, hc, rfl, he⟩
  · rintro ⟨c, hc, rfl, he⟩
    exact ⟨⟨c, hc, rfl⟩, he⟩

/-- **A chosen candidate is not tied.** No other candidate without a reason to exclude it has
the values of the chosen one on every objective: such a candidate is the chosen one. -/
theorem selectWith_chosen_unique {n : String} {d : Option Metric}
    (h : (selectWith p q ks).decision = .chosen n d) :
    ∃ c ∈ ks, c.name = n ∧ exclusions q (c.facts p) = [] ∧
      ∀ c' ∈ ks, exclusions q (c'.facts p) = [] →
        (∀ m ∈ q.objectives, (c'.facts p).value? m = (c.facts p).value? m) → c' = c := by
  have h' : (select q (ks.map (Candidate.facts p))).decision = .chosen n d :=
    selectWith_decision_select h fun _ => Decision.noConfusion
  obtain ⟨f, hf, hn, hu⟩ := select_chosen_unique h'
  obtain ⟨c, hc, rfl, he⟩ := mem_survivors_facts.1 hf
  refine ⟨c, hc, hn, he, fun c' hc' he' heq => ?_⟩
  have hfacts := hu _ (mem_survivors_facts.2 ⟨c', hc', rfl, he'⟩) heq
  exact eq_of_map_nodup (selectWith_nodup h fun _ => Decision.noConfusion) hc' hc
    (congrArg Facts.name hfacts)

/-- No candidate is in `bestCandidates` for a list in which a name is that of two
candidates. -/
theorem bestCandidates_eq_nil_of_duplicateNames (h : ¬ (ks.map (·.name)).Nodup) :
    bestCandidates p q ks = [] := by
  unfold bestCandidates
  rw [ite_eq_right fun hc => h hc.1]

/-- **No candidate is in `bestCandidates` for a list in which a subject is that of two
candidates**, so one claim cannot make two of them best. -/
theorem bestCandidates_eq_nil_of_duplicateSubjects (h : ¬ (ks.map (·.subject)).Nodup) :
    bestCandidates p q ks = [] := by
  unfold bestCandidates
  rw [ite_eq_right fun hc => h hc.2]

/-- For distinct names and subjects, `bestCandidates` is the list that the objectives leave
of the candidates without a reason to exclude them, in the order of their names. -/
private theorem bestCandidates_of_nodup (hn : (ks.map (·.name)).Nodup)
    (hs : (ks.map (·.subject)).Nodup) :
    bestCandidates p q ks =
      keptBy q.objectives (survivors q (sortByName (ks.map (Candidate.facts p)))) := by
  unfold bestCandidates
  rw [ite_eq_left ⟨hn, hs⟩]
  rfl

/-- The candidates of `bestCandidates` are candidates that were given, without a reason to
exclude them. -/
theorem mem_bestCandidates {f : Facts} (h : f ∈ bestCandidates p q ks) :
    ∃ c ∈ ks, c.facts p = f ∧ exclusions q (c.facts p) = [] := by
  unfold bestCandidates at h
  split at h
  · obtain ⟨hm, he⟩ := List.mem_filter.1 (mem_of_mem_keptBy _ h)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (mem_sortByName.1 hm)
    exact ⟨c, hc, rfl, List.isEmpty_iff.1 he⟩
  · simp at h

/-- The candidates of `bestCandidates` are equal on every objective. -/
theorem bestCandidates_equal {f f' : Facts} (h : f ∈ bestCandidates p q ks)
    (h' : f' ∈ bestCandidates p q ks) : ∀ m ∈ q.objectives, f.value? m = f'.value? m := by
  unfold bestCandidates at h h'
  split at h
  · rw [ite_eq_left ‹_›] at h'
    exact keptBy_equal _ h h'
  · simp at h

/-- **A tie is the decision, by default.** Under the rule `refuse`, which a requirement has
unless it states another, for distinct names and distinct subjects: when every candidate
without a reason to exclude it has a value for every objective, and the objectives leave two
of them or more, the decision is `tie` with the names of exactly those they leave, and no
candidate is chosen. -/
theorem selectWith_tie (hn : (ks.map (·.name)).Nodup) (hs : (ks.map (·.subject)).Nodup)
    (ht : q.tie = .refuse)
    (hv : ∀ c ∈ ks, exclusions q (c.facts p) = [] →
      ∀ m ∈ q.objectives, ((c.facts p).value? m).isSome)
    (hk : 2 ≤ (bestCandidates p q ks).length) :
    (selectWith p q ks).decision = .tie ((bestCandidates p q ks).map (·.name)) := by
  rw [bestCandidates_of_nodup hn hs] at hk ⊢
  rw [selectWith_select fun hc => hc.2 hs]
  exact select_tie (cs := ks.map (Candidate.facts p)) (by rw [facts_names]; exact hn) ht
    (fun f hf m hm => by
      obtain ⟨c, hc, rfl, he⟩ := mem_survivors_facts.1 hf
      exact hv c hc he m hm) hk

/-- **The only candidate without a reason is chosen**, for distinct names and distinct
subjects, without a comparison, whatever the tie rule. -/
theorem selectWith_chosen_of_only (hn : (ks.map (·.name)).Nodup)
    (hs : (ks.map (·.subject)).Nodup) {c : Candidate} (hc : c ∈ ks)
    (he : exclusions q (c.facts p) = [])
    (ho : ∀ c' ∈ ks, c' ≠ c → exclusions q (c'.facts p) ≠ []) :
    (selectWith p q ks).decision = .chosen c.name none := by
  rw [selectWith_select fun hc => hc.2 hs]
  exact select_chosen_of_only (cs := ks.map (Candidate.facts p)) (by rw [facts_names]; exact hn)
    (mem_survivors_facts.2 ⟨c, hc, rfl, he⟩) fun f hf => by
      obtain ⟨c', hc', rfl, he'⟩ := mem_survivors_facts.1 hf
      rw [Classical.byContradiction fun hne => ho c' hc' hne he']

/-- **When the selection refuses.** Exactly when the names are distinct, the subjects are
distinct, and every candidate has a reason to exclude it. -/
theorem selectWith_refused_iff :
    (selectWith p q ks).decision = .refused ↔
      (ks.map (·.name)).Nodup ∧ (ks.map (·.subject)).Nodup ∧
        ∀ c ∈ ks, exclusions q (c.facts p) ≠ [] := by
  by_cases hc : (ks.map (·.name)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup
  · rw [selectWith_def]
    rw [ite_eq_left hc]
    exact ⟨Decision.noConfusion, fun h => absurd h.2.1 hc.2⟩
  · have h := select_refused_iff (q := q) (cs := ks.map (Candidate.facts p))
    rw [facts_names] at h
    rw [selectWith_select hc]
    refine h.trans
      ⟨fun ⟨hn, hsv⟩ => ⟨hn, Classical.byContradiction fun hs => hc ⟨hn, hs⟩, ?_⟩,
        fun ⟨hn, _, hall⟩ => ⟨hn, ?_⟩⟩
    · simp only [survivors, List.filter_eq_nil_iff, List.mem_map, List.isEmpty_iff] at hsv
      exact fun c hc => hsv _ ⟨c, hc, rfl⟩
    · simp only [survivors, List.filter_eq_nil_iff, List.mem_map, List.isEmpty_iff]
      rintro _ ⟨c, hc, rfl⟩
      exact hall c hc

/-- **When the names are not distinct.** The decision is `duplicateNames`, with the names that
occur twice or more, in their order, exactly when a name is that of two candidates. -/
theorem selectWith_duplicateNames_iff {ns : List String} :
    (selectWith p q ks).decision = .duplicateNames ns ↔
      ¬ (ks.map (·.name)).Nodup ∧ ns = repeated (sortNames (ks.map (·.name))) := by
  by_cases hc : (ks.map (·.name)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup
  · rw [selectWith_def]
    rw [ite_eq_left hc]
    exact ⟨Decision.noConfusion, fun h => absurd hc.1 h.1⟩
  · have h := select_duplicateNames_iff (q := q) (cs := ks.map (Candidate.facts p)) (ns := ns)
    rw [facts_names] at h
    rw [selectWith_select hc]
    exact h

/-- **When a subject is that of two candidates.** For distinct names, the decision is
`duplicateSubjects`, with the subjects that occur twice or more, in their order, exactly when
a subject is that of two candidates. Such candidates could hold one claim about that subject,
and it would count for each of them, so nothing is evaluated. -/
theorem selectWith_duplicateSubjects_iff {ss : List String} :
    (selectWith p q ks).decision = .duplicateSubjects ss ↔
      (ks.map (·.name)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup ∧
        ss = repeated (sortNames (ks.map (·.subject))) := by
  by_cases hc : (ks.map (·.name)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup
  · rw [selectWith_def]
    rw [ite_eq_left hc]
    simp only [Decision.duplicateSubjects.injEq]
    exact ⟨fun h => ⟨hc.1, hc.2, h.symm⟩, fun h => h.2.2.symm⟩
  · rw [selectWith_select hc]
    exact ⟨fun h => absurd h (select_ne_duplicateSubjects ss),
      fun h => absurd ⟨h.1, h.2.1⟩ hc⟩

/-- The record names every candidate, as many times as it was given. -/
theorem selectWith_considered (p : Assurance.Profile) (q : Quality.Requirement)
    (ks : List Candidate) : (selectWith p q ks).considered.Perm (ks.map (·.name)) := by
  by_cases hc : (ks.map (·.name)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup
  · rw [selectWith_def]
    rw [ite_eq_left hc]
    exact List.mergeSort_perm _ _
  · have h := select_considered q (ks.map (Candidate.facts p))
    rw [facts_names] at h
    rw [selectWith_select hc]
    exact h

/-- For distinct names and distinct subjects, the record excludes exactly the candidates with
a reason, each with the reasons of the first step that excludes it. -/
theorem selectWith_excluded (hn : (ks.map (·.name)).Nodup) (hs : (ks.map (·.subject)).Nodup)
    {e : String × List Exclusion} :
    e ∈ (selectWith p q ks).excluded ↔
      ∃ c ∈ ks, e = (c.name, exclusions q (c.facts p)) ∧ exclusions q (c.facts p) ≠ [] := by
  rw [selectWith_select fun hc => hc.2 hs]
  have h := select_excluded (q := q) (cs := ks.map (Candidate.facts p))
    (by rw [facts_names]; exact hn) (e := e)
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨f, hf, he, hne⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    exact ⟨c, hc, he, hne⟩
  · rintro ⟨c, hc, he, hne⟩
    exact ⟨_, List.mem_map_of_mem hc, he, hne⟩

/-! ### What the evidence of a candidate is about -/

/-- A candidate whose claims do not meet the profile as it is asked of the candidate, by the
verdict of `Assurance.check`, has a reason to exclude it. The reason is that of the first
step that excludes it, so it is the verdict's only when the candidate is not ambiguous and
within the hard constraints. -/
theorem Candidate.excluded_of_unmet {c : Candidate}
    (h : Assurance.check c.claims (c.profile p) ≠ .met) : exclusions q (c.facts p) ≠ [] :=
  fun he => h (Candidate.meets_of_exclusions_nil he).2.2

/-- **A claim about another subject does not count for a candidate.** When the profile has a
requirement that states no subject, and no claim of the candidate with the id of that
requirement is about the candidate's own subject, the candidate has a reason to exclude it.
The claims may be about any other subject, that of another candidate among them, or about
none. -/
theorem Candidate.excluded_of_no_claim_about {c : Candidate} {r : Assurance.Requirement}
    (hr : r ∈ p) (hs : r.subject = none)
    (h : ∀ k ∈ c.claims, k.id = r.claim → k.subject ≠ some c.subject) :
    exclusions q (c.facts p) ≠ [] :=
  Candidate.excluded_of_unmet fun hmet =>
    Assurance.Requirement.not_satisfied_of_no_claim_about
      (r := Selection.retarget c.subject r) (s := c.subject)
      (by rw [Selection.retarget_of_none _ hs])
      (by rw [(Selection.retarget_same c.subject r).1]; exact h)
      (Assurance.check_met_iff.1 hmet _ (List.mem_append_right _ (List.mem_map_of_mem hr)))

/-- **An own requirement is asked as written.** When a requirement among the candidate's own
(`Candidate.own`) states the subject `s`, and no claim of the candidate with the id of that
requirement is about `s`, the candidate has a reason to exclude it, whatever the profile. -/
theorem Candidate.excluded_of_no_own_claim_about {c : Candidate} {r : Assurance.Requirement}
    (hr : r ∈ c.own) {s : String} (hs : r.subject = some s)
    (h : ∀ k ∈ c.claims, k.id = r.claim → k.subject ≠ some s) :
    exclusions q (c.facts p) ≠ [] :=
  Candidate.excluded_of_unmet fun hmet =>
    Assurance.Requirement.not_satisfied_of_no_claim_about hs h
      (Assurance.check_met_iff.1 hmet _
        (by rw [Candidate.profile_eq]; exact List.mem_append_left _ hr))

/-- **A candidate with a reason to exclude it is never selected**, whatever the other
candidates are: its name is not chosen, and is not the name that a tie rule chose. -/
theorem selectWith_excluded_not_chosen {c : Candidate} (hc : c ∈ ks)
    (he : exclusions q (c.facts p) ≠ []) :
    (∀ d, (selectWith p q ks).decision ≠ .chosen c.name d) ∧
      ∀ names, (selectWith p q ks).decision ≠ .tieBroken c.name names := by
  have same : ∀ c' ∈ ks, c'.name = c.name → exclusions q (c'.facts p) = [] →
      (ks.map (·.name)).Nodup → False := fun c' hc' hname he' hn =>
    he (eq_of_map_nodup hn hc' hc hname ▸ he')
  constructor
  · intro d h
    obtain ⟨c', hc', hname, he'⟩ := selectWith_chosen_mem h
    exact same c' hc' hname he' (selectWith_nodup h fun _ => Decision.noConfusion)
  · intro names h
    have h' : (select q (ks.map (Candidate.facts p))).decision = .tieBroken c.name names :=
      selectWith_decision_select h fun _ => Decision.noConfusion
    obtain ⟨_, hmem, _, hall⟩ := select_tieBroken h'
    obtain ⟨f, hf, hname, he'⟩ := hall _ hmem
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hf
    exact same c' hc' hname he' (selectWith_nodup h fun _ => Decision.noConfusion)

/-- **A candidate whose claims are about another subject is never selected**, whatever the
other candidates are, under a profile with a requirement that states no subject: its name is
not chosen, and is not the name that a tie rule chose. -/
theorem selectWith_other_subject_not_chosen {c : Candidate} (hc : c ∈ ks)
    {r : Assurance.Requirement} (hr : r ∈ p) (hs : r.subject = none)
    (h : ∀ k ∈ c.claims, k.id = r.claim → k.subject ≠ some c.subject) :
    (∀ d, (selectWith p q ks).decision ≠ .chosen c.name d) ∧
      ∀ names, (selectWith p q ks).decision ≠ .tieBroken c.name names :=
  selectWith_excluded_not_chosen hc (Candidate.excluded_of_no_claim_about hr hs h)

/-- **What the evidence of a chosen candidate is about.** For every requirement `r` of the
profile, the chosen candidate has a claim of its own that supports `r` as it is asked of the
candidate, in the sense of the assurance model (`Assurance.Requirement.Supports`: the id and
the subject asked, and a range that covers the asked one), at the level asked and without an
assumption. The last conjunct says which subject that is: when `r` states no subject, the
claim is about the chosen candidate's own subject; when `r` states the subject `s`, the claim
is about `s`. The statement is that of `Assurance.check_met_iff`, read on the candidate's
claims: a claim about another subject, or over a range that does not cover, is not that
claim. -/
theorem selectWith_chosen_supported {n : String} {d : Option Metric}
    (h : (selectWith p q ks).decision = .chosen n d) :
    ∃ c ∈ ks, c.name = n ∧ ∀ r ∈ p, ∃ k ∈ c.claims,
      (Selection.retarget c.subject r).Supports k ∧ r.required ≤ k.status ∧ k.carried = [] ∧
      ((r.subject = none ∧ k.subject = some c.subject) ∨
        ∃ s, r.subject = some s ∧ k.subject = some s) := by
  obtain ⟨c, hc, hn, _, _, hmet⟩ := selectWith_chosen_meets h
  refine ⟨c, hc, hn, fun r hr => ?_⟩
  obtain ⟨⟨k, hk, hsup, ⟨hlevel, hcarried⟩, _⟩, _⟩ :=
    Assurance.check_met_iff.1 hmet _ (List.mem_append_right _ (List.mem_map_of_mem hr))
  rw [(Selection.retarget_same c.subject r).2.1] at hlevel
  refine ⟨k, hk, hsup, hlevel, hcarried, ?_⟩
  have hsub := hsup.1.2
  cases hs : r.subject with
  | none =>
    rw [Selection.retarget_of_none _ hs] at hsub
    exact .inl ⟨rfl, hsub⟩
  | some s =>
    rw [Selection.retarget_of_some _ hs] at hsub
    exact .inr ⟨s, rfl, hsub.trans hs⟩

/-! ### The checked candidates -/

/-- **A candidate that passed the check** under the profile `p` and the requirement `q`: the
candidate, with the proof that the check gives no reason to exclude it. The proof is a field,
so no value of this type exists for a candidate that the check excludes, in any module. It is
the type on which a selection strategy other than `selectWith` operates. -/
structure Selection.Admitted (p : Assurance.Profile) (q : Quality.Requirement) where
  candidate : Candidate
  /-- The check under `p` and `q` gives no reason to exclude the candidate. -/
  admitted : exclusions q (candidate.facts p) = []

/-- The candidates of `ks` that pass the check under `p` and `q`, in the order given, when the
names and the subjects of `ks` are distinct; none otherwise, in exactly the cases that
`selectWith` refuses with `duplicateNames` or `duplicateSubjects`: candidates with one subject
could hold one claim about it, and it would count for each of them. -/
def admitted (p : Assurance.Profile) (q : Quality.Requirement) (ks : List Candidate) :
    List (Selection.Admitted p q) :=
  if (ks.map (·.name)).Nodup ∧ (ks.map (·.subject)).Nodup then
    ks.filterMap fun c => if h : exclusions q (c.facts p) = [] then some ⟨c, h⟩ else none
  else []

/-- An admitted candidate is not ambiguous, meets every hard constraint with a value that is
present, and its own claims meet the profile as it is asked of the candidate, by the verdict
of `Assurance.check`. -/
theorem Selection.Admitted.meets (a : Selection.Admitted p q) :
    ambiguities (a.candidate.facts p) = [] ∧ (∀ b ∈ q.hard, (a.candidate.facts p).Meets b) ∧
      Assurance.check a.candidate.claims (a.candidate.profile p) = .met :=
  Candidate.meets_of_exclusions_nil a.admitted

/-- No candidate is admitted from a list in which a name is that of two candidates. -/
theorem admitted_eq_nil_of_duplicateNames (h : ¬ (ks.map (·.name)).Nodup) :
    admitted p q ks = [] := by
  unfold admitted
  rw [ite_eq_right fun hc => h hc.1]

/-- **No candidate is admitted from a list in which a subject is that of two candidates**, so
a strategy over the admitted candidates cannot let one claim count for two of them. -/
theorem admitted_eq_nil_of_duplicateSubjects (h : ¬ (ks.map (·.subject)).Nodup) :
    admitted p q ks = [] := by
  unfold admitted
  rw [ite_eq_right fun hc => h hc.2]

/-- For distinct names and subjects, the admitted candidates of `ks` are exactly the admitted
candidates that are in `ks`. -/
theorem mem_admitted (hn : (ks.map (·.name)).Nodup) (hs : (ks.map (·.subject)).Nodup)
    {a : Selection.Admitted p q} : a ∈ admitted p q ks ↔ a.candidate ∈ ks := by
  unfold admitted
  rw [ite_eq_left ⟨hn, hs⟩]
  simp only [List.mem_filterMap]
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

/-- For distinct names and subjects, a candidate is that of an admitted candidate exactly when
it is in `ks` and has no reason to exclude it. -/
theorem exists_mem_admitted_iff (hn : (ks.map (·.name)).Nodup)
    (hs : (ks.map (·.subject)).Nodup) {c : Candidate} :
    (∃ a ∈ admitted p q ks, a.candidate = c) ↔
      c ∈ ks ∧ exclusions q (c.facts p) = [] := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(mem_admitted hn hs).1 ha, a.admitted⟩
  · rintro ⟨hc, he⟩
    exact ⟨⟨c, he⟩, (mem_admitted hn hs).2 hc, rfl⟩

/-- The subjects are distinct whenever the names are and the decision is not
`duplicateSubjects`. -/
private theorem selectWith_subjects_nodup {dec : Decision}
    (hd : (selectWith p q ks).decision = dec) (hne : ∀ ss, dec ≠ .duplicateSubjects ss)
    (hn : (ks.map (·.name)).Nodup) : (ks.map (·.subject)).Nodup :=
  Classical.byContradiction fun hs =>
    hne _ (hd ▸ selectWith_duplicateSubjects_iff.2 ⟨hn, hs, rfl⟩)

/-- The candidate that `selectWith` chooses is one of the admitted candidates. -/
theorem selectWith_chosen_admitted {n : String} {d : Option Metric}
    (h : (selectWith p q ks).decision = .chosen n d) :
    ∃ a ∈ admitted p q ks, a.candidate.name = n := by
  obtain ⟨c, hc, hn, he⟩ := selectWith_chosen_mem h
  have hnd := selectWith_nodup h fun _ => Decision.noConfusion
  have hsd := selectWith_subjects_nodup h (fun _ => Decision.noConfusion) hnd
  exact ⟨⟨c, he⟩, (mem_admitted hnd hsd).2 hc, hn⟩

/-- Each name of a broken tie is the name of an admitted candidate, as is the name that the
rule chose. -/
theorem selectWith_tieBroken_admitted {n : String} {names : List String}
    (h : (selectWith p q ks).decision = .tieBroken n names) :
    ∀ n' ∈ names, ∃ a ∈ admitted p q ks, a.candidate.name = n' := fun n' hn' => by
  obtain ⟨c, hc, hname, he⟩ := (selectWith_tieBroken h).2.2.2 n' hn'
  have hnd := selectWith_nodup h fun _ => Decision.noConfusion
  have hsd := selectWith_subjects_nodup h (fun _ => Decision.noConfusion) hnd
  exact ⟨⟨c, he⟩, (mem_admitted hnd hsd).2 hc, hname⟩

/-! ## The selection with allowed assumptions

`selectWith` judges the evidence by `Assurance.check`, which allows no assumption: a candidate
whose claims carry one (`Assurance.Claim.carried`) is excluded, whatever its claims establish
under that assumption. `selectWithAllowing` is the same selection with the evidence judged by
`Assurance.checkAllowing` under an `Assurance.AllowingProfile`, in which each requirement
names the assumptions that it allows (`Assurance.AllowingRequirement.allowed`, `[]` unless
stated). Nothing else changes: the order of the steps, the comparison, the tie rule and the
refusals of repeated names and subjects are those of `selectWith`, by the same private
comparison `select`.

* Where the allowed assumptions are stated: in the profile, with each requirement, and
  nowhere else. A quality requirement (`Quality.Requirement`) holds no assurance requirement,
  by its definition, and is unchanged.
* What a candidate is asked: its own requirements (`Candidate.own`), as written and with no
  assumption allowed, then the requirements of the profile with the candidate's subject put
  in, each with its allowed list (`Candidate.allowingProfile`). Both paths build what they ask
  by one function, `Candidate.asked`: without the allowed lists, the allowing path asks exactly
  the requirements of `selectWith` (`Candidate.allowingProfile_requirements`), with the same
  levels and ranges (`Candidate.allowingProfile_required`, `Candidate.allowingProfile_domains`).
  An own requirement unmet under the plain check excludes the candidate, whatever is allowed
  (`Candidate.excludedAllowing_of_own_unsatisfied`), so a candidate derived from a realization
  is not admitted on another realization's claim on this path either.
* Selection time and plan time: an own requirement allows nothing, as `Plan.check`, which
  checks the same requirement with `Assurance.check`. A requirement of the profile may allow an
  assumption here, and `Plan.check` checks the further requirements of the request with
  `Assurance.check` as well, which allows none: a candidate chosen on an allowed assumption in
  such a requirement can have its plan refused by `Plan.check` (one example in
  `Evidentc.Realization.OfferExamples`; no theorem states it, and an adopted assumption does
  not by itself mean that the requirement could not be met without it). This selection does
  not hide that difference, and does not decide which of the two the caller follows.
* The default allows nothing: with every `allowed` list empty, the record is that of
  `selectWith` for the requirements as written (`selectRecordAllowing_nil`), and no
  assumption is adopted (`Candidate.adopted_nil`).
* What is recorded (`Selection.AllowingRecord`): the allowing profile as it was given; the
  record of the selection (`Selection.Record`), whose `profile` field states the requirements
  when no requirement allows an assumption, and is `none` otherwise, so that a `Record` read
  on its own never shows a profile that allowed assumptions as one that allowed none
  (`selectRecordAllowing_profile_eq_none_iff`); for each candidate that the record excludes
  and whose claims do not meet the allowing profile, the failing requirements, each with its
  allowed list and with the reasons of `Assurance.Requirement.refusals`, among which
  `assumptions` names the assumptions that are carried and not allowed
  (`selectWithAllowing_refusals`, and `selectWithAllowing_refusals_complete` for distinct
  names and subjects); and, for the candidate that the decision names, the assumptions that it
  rests on (`Candidate.adopted`).
* An assumption-conditioned guarantee is never recorded as unconditional: when the decided
  candidate is recorded with no adopted assumption, its claims meet the profile under the
  plain `Assurance.check`, with no assumption at all
  (`selectWithAllowing_unconditional`); every adopted assumption is one that a requirement of
  the profile allows (`Candidate.mem_adopted`).

`Candidate.adopted` is an over-approximation: it lists every allowed assumption that a claim
read by a requirement carries, also a claim over another range than the one that serves the
requirement. It may therefore list an assumption that the verdict does not need, and it is
enough for the verdict: when the claims meet the allowing profile, they meet each of its
requirements with the adopted assumptions as the allowed list
(`Candidate.satisfiedAllowing_adopted`). It reads only the status and the assumptions that a
claim states itself (`Assurance.Claim.carried`): the assumptions of the claim's premises are
not followed, so a claim derived from an assumed premise that does not name that assumption
is read as resting on none.

What `checkAllowing` does not decide, and so neither does this selection: whether an allowed
assumption holds (it is a name, read as text, and allowing it is the requirer's statement,
not evidence for it); whether two names denote one assumption; whether the assumptions are
consistent with each other, or with a refutation of one of them recorded under another id;
cycles among claims and premises (a claim is read with the status that it states); and over
which subject and range an allowed assumption holds. `checkAllowing` reads no record of the
assumption itself, so a claim over `[0, 10]` that carries an allowed assumption meets a
requirement over `[0, 10]` even when that assumption is only established over `[0, 5]`. That
the assumption holds over the whole subject and range of each requirement that allows it is
the caller's obligation, and a selection made here is conditional on it: allowing an
assumption does not establish where it applies.

The caller's contract. Before calling `selectWithAllowing`, the caller establishes, for each
allowed name and each requirement, as asked of each candidate, that a claim carrying it could
meet: that the assumption is meant for that requirement's subject; that it holds on every input
of the requirement's range (on every input of the subject when no range is stated); the basis
of both (a Lean proof of the assumption's proposition over that subject and range, a record of
the assumption whose range covers the requirement's, or a decision written down with the
selection naming the subject, the range and who decided, in that order of strength); and that
the name denotes that proposition. A caller that cannot establish this does not allow the name.
Allowing a name is an input of the selection; that the assumption holds where it is used is
not, and no check here establishes it. A stricter check that also reads the records of the
assumptions would still not decide whether an assumption is true, or which proposition a name
denotes. A claim
whose status is `refuted` and that the requirement reads still fails it, whatever is allowed,
unless its range is provably elsewhere (`Assurance.Requirement.not_satisfiedAllowing_of_refuted`).
The claims are checked as given, not against an inventory (`checkAllowingComplete`): a claim
left out is not detected. A claim that names no assumption is read as resting on none: that
the list of assumptions of a claim is complete is the statement of whoever wrote the claim.
-/

/-! ### Theorems on the selection with allowed assumptions -/

section Allowing

variable {p : Assurance.AllowingProfile} {q : Quality.Requirement} {ks ks' : List Candidate}

/-- The verdict is `met` exactly when `Assurance.checkAllowing` reports nothing. -/
theorem allowingVerdict_eq_met_iff {cs : List Assurance.Claim} {p : Assurance.AllowingProfile} :
    Selection.allowingVerdict cs p = .met ↔ Assurance.checkAllowing cs p = [] := by
  unfold Selection.allowingVerdict
  split <;> simp_all

/-- The requirement `r` of `p`, as it is asked of the candidate, is in the allowing profile of
the candidate, with the allowed list of `r`. -/
theorem Candidate.mem_allowingProfile {c : Candidate} {r : Assurance.AllowingRequirement}
    (hr : r ∈ p) :
    ({ r with toRequirement := Selection.retarget c.subject r.toRequirement } :
      Assurance.AllowingRequirement) ∈ c.allowingProfile p :=
  List.mem_append_right _ (List.mem_map_of_mem hr)

/-- **An own requirement is asked as written, with nothing allowed.** Each requirement of
`Candidate.own` is in the allowing profile of the candidate, with its subject as written and
an empty allowed list, whatever the profile `p` allows. -/
theorem Candidate.mem_allowingProfile_own {c : Candidate} {r : Assurance.Requirement}
    (hr : r ∈ c.own) :
    ({ toRequirement := r } : Assurance.AllowingRequirement) ∈ c.allowingProfile p :=
  List.mem_append_left _ (List.mem_map_of_mem hr)

/-- With nothing allowed, the verdict is that of `Assurance.check`
(`Assurance.checkAllowing_nil`). -/
theorem Candidate.factsAllowing_nil (p : Assurance.Profile) (c : Candidate) :
    c.factsAllowing (p.map fun r => { toRequirement := r }) = c.facts p := by
  have hp : c.allowingProfile (p.map fun r => { toRequirement := r }) =
      (c.profile p).map fun r => { toRequirement := r } := by
    unfold Candidate.allowingProfile Candidate.asked
    rw [Candidate.profile_eq, List.map_append, List.map_map, List.map_map]
    rfl
  unfold Candidate.factsAllowing Candidate.facts Selection.allowingVerdict
  rw [hp, Assurance.checkAllowing_nil]
  congr 1
  unfold Assurance.check
  generalize Assurance.failing c.claims (c.profile p) = f
  cases f <;> simp [List.map_map, Function.comp_def]

/-- **With nothing allowed, the selection is that of `selectWith`.** For the profile `p` read
with no allowed assumption, the record of `selectWithAllowing`, with its profile, exclusions,
reasons, comparison and decision, is the record of `selectWith p`. -/
theorem selectRecordAllowing_nil (p : Assurance.Profile) (q : Quality.Requirement)
    (ks : List Candidate) :
    selectRecordAllowing (p.map fun r => { toRequirement := r }) q ks = selectWith p q ks :=
  rfl

/-- The adopted assumptions of a candidate: each is carried by a claim of the candidate that a
requirement of `p`, as it is asked of the candidate, reads, and that requirement allows it. -/
theorem Candidate.mem_adopted_iff {c : Candidate} {a : String} :
    a ∈ c.adopted p ↔ ∃ r ∈ c.allowingProfile p, ∃ k ∈ c.claims,
      r.toRequirement.reads k = true ∧ a ∈ k.carried ∧ a ∈ r.allowed := by
  unfold Candidate.adopted adoptedNames adoptedBy
  simp only [List.flatMap_map, List.mem_eraseDups, List.mem_flatMap, List.mem_filter,
    List.elem_iff]
  constructor
  · rintro ⟨r, hr, k, ⟨hk, hrk⟩, ha, har⟩
    exact ⟨r, hr, k, hk, hrk, ha, har⟩
  · rintro ⟨r, hr, k, hk, hrk, ha, har⟩
    exact ⟨r, hr, k, ⟨hk, hrk⟩, ha, har⟩

/-- **Only what is allowed is adopted.** Every adopted assumption is allowed by a requirement
of the profile, as the requirer wrote it. -/
theorem Candidate.mem_adopted {c : Candidate} {a : String} (h : a ∈ c.adopted p) :
    ∃ r ∈ p, a ∈ r.allowed := by
  obtain ⟨r, hr, _, _, _, _, har⟩ := Candidate.mem_adopted_iff.1 h
  rcases List.mem_append.1 hr with hown | hr
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hown
    cases har
  obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
  exact ⟨r', hr', har⟩

/-- **A record states a profile only when nothing was allowed.** The record of
`selectRecordAllowing` states no profile exactly when a requirement allows an assumption. -/
theorem selectRecordAllowing_profile_eq_none_iff :
    (selectRecordAllowing p q ks).profile = none ↔ ∃ r ∈ p, r.allowed ≠ [] := by
  have h : (selectRecordAllowing p q ks).profile = recordProfile p := by
    rw [selectRecordAllowing_eq]
    split <;> rfl
  rw [h]
  unfold recordProfile
  by_cases ha : p.all (·.allowed.isEmpty) = true
  · rw [ite_eq_left ha]
    simp only [List.all_eq_true, List.isEmpty_iff] at ha
    exact ⟨fun h => (by cases h), fun ⟨r, hr, hne⟩ => absurd (ha r hr) hne⟩
  · rw [ite_eq_right ha]
    simp only [List.all_eq_true, List.isEmpty_iff, Classical.not_forall] at ha
    obtain ⟨r, hr, hne⟩ := ha
    exact ⟨fun _ => ⟨r, hr, hne⟩, fun _ => rfl⟩

/-- With nothing allowed, no assumption is adopted. -/
theorem Candidate.adopted_nil (p : Assurance.Profile) (c : Candidate) :
    c.adopted (p.map fun r => { toRequirement := r }) = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun _ ha => by
    obtain ⟨r, hr, har⟩ := Candidate.mem_adopted ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr
    cases har

/-- **The adopted assumptions are enough.** When the claims of the candidate meet `p` under
`Assurance.checkAllowing`, they meet each requirement of `p`, as it is asked of the candidate,
with the adopted assumptions in place of its own allowed list. -/
theorem Candidate.satisfiedAllowing_adopted {c : Candidate}
    (hmet : (c.factsAllowing p).assurance = .met) :
    ∀ r ∈ c.allowingProfile p, r.toRequirement.SatisfiedAllowing (c.adopted p) c.claims :=
  fun r hr =>
    Assurance.Requirement.SatisfiedWith.imp (fun k hk hrk hg => ⟨hg.1, fun a ha =>
      Candidate.mem_adopted_iff.2 ⟨r, hr, k, hk, (Assurance.Requirement.reads_iff _ _).2 hrk,
        ha, hg.2 a ha⟩⟩)
      (Assurance.checkAllowing_eq_nil_iff.1 (allowingVerdict_eq_met_iff.1 hmet) r hr)

/-- **A guarantee without an adopted assumption is unconditional.** When the claims of the
candidate meet `p` under `Assurance.checkAllowing` and no assumption is adopted, they meet the
requirements of `p`, without their allowed lists, under the plain `Assurance.check`, which
allows no assumption. -/
theorem Candidate.check_met_of_adopted_nil {c : Candidate}
    (hmet : (c.factsAllowing p).assurance = .met) (hnil : c.adopted p = []) :
    Assurance.check c.claims (c.profile (p.map (·.toRequirement))) = .met := by
  have hall := Assurance.checkAllowing_eq_nil_iff.1 (allowingVerdict_eq_met_iff.1 hmet)
  refine Assurance.check_met_iff.2 fun r' hr' => ?_
  rw [Candidate.profile_eq, List.map_map] at hr'
  rcases List.mem_append.1 hr' with hown | hr'
  · exact Assurance.Requirement.satisfied_iff_satisfiedAllowing_nil.2
      (hall _ (Candidate.mem_allowingProfile_own hown))
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
  have hs := hall _ (Candidate.mem_allowingProfile (c := c) hr)
  exact Assurance.Requirement.SatisfiedWith.imp (fun k hk hrk hg => ⟨hg.1,
    List.eq_nil_iff_forall_not_mem.2 fun a ha => by
      have hmem : a ∈ c.adopted p := Candidate.mem_adopted_iff.2
        ⟨_, Candidate.mem_allowingProfile (c := c) hr, k, hk,
          (Assurance.Requirement.reads_iff _ _).2 hrk, ha, hg.2 a ha⟩
      rw [hnil] at hmem
      cases hmem⟩) hs

/-- A candidate whose claims do not meet a requirement of `p` under its allowed list, as it is
asked of the candidate, has a reason to exclude it. -/
theorem Candidate.excludedAllowing_of_unsatisfied {c : Candidate}
    {r : Assurance.AllowingRequirement} (hr : r ∈ p)
    (h : ¬ (Selection.retarget c.subject r.toRequirement).SatisfiedAllowing r.allowed c.claims) :
    exclusions q (c.factsAllowing p) ≠ [] := fun he =>
  h (Assurance.checkAllowing_eq_nil_iff.1
    (allowingVerdict_eq_met_iff.1 (Evidentc.Realization.meets_of_exclusions_nil he).2.2) _
    (Candidate.mem_allowingProfile hr))

/-- Unless the names are distinct and a subject is repeated, the record is the comparison on
the verdicts that it computes. -/
private theorem selectRecordAllowing_select
    (h : ¬ ((ks.map (·.name)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup)) :
    selectRecordAllowing p q ks =
      { select q (ks.map (Candidate.factsAllowing p)) with profile := recordProfile p } := by
  rw [selectRecordAllowing_eq]
  rw [ite_eq_right h]

private theorem factsAllowing_names (p : Assurance.AllowingProfile) (ks : List Candidate) :
    (ks.map (Candidate.factsAllowing p)).map (·.name) = ks.map (·.name) := by
  rw [List.map_map]
  rfl

/-- A decision other than `duplicateSubjects` is that of the comparison. -/
private theorem selectRecordAllowing_decision_select {dec : Decision}
    (hd : (selectRecordAllowing p q ks).decision = dec)
    (hne : ∀ ss, dec ≠ .duplicateSubjects ss) :
    (select q (ks.map (Candidate.factsAllowing p))).decision = dec := by
  rw [selectRecordAllowing_eq] at hd
  by_cases hc : (ks.map (·.name)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup
  · rw [ite_eq_left hc] at hd
    exact absurd hd.symm (hne _)
  · rw [ite_eq_right hc] at hd
    exact hd

/-- The names are distinct whenever the decision is neither `duplicateNames` nor
`duplicateSubjects`. -/
private theorem selectRecordAllowing_nodup {dec : Decision}
    (hd : (selectRecordAllowing p q ks).decision = dec)
    (hne : ∀ ns, dec ≠ .duplicateNames ns) (hne' : ∀ ss, dec ≠ .duplicateSubjects ss) :
    (ks.map (·.name)).Nodup := by
  have h := select_duplicateNames_iff (q := q) (cs := ks.map (Candidate.factsAllowing p))
    (ns := repeated (sortNames (ks.map (·.name))))
  rw [factsAllowing_names] at h
  refine Classical.byContradiction fun hn => hne (repeated (sortNames (ks.map (·.name)))) ?_
  rw [← selectRecordAllowing_decision_select hd hne']
  exact h.2 ⟨hn, rfl⟩

/-- A chosen name is the name of a candidate that was given, without a reason to exclude it
under the allowing profile. -/
theorem selectRecordAllowing_chosen_mem {n : String} {d : Option Metric}
    (h : (selectRecordAllowing p q ks).decision = .chosen n d) :
    ∃ c ∈ ks, c.name = n ∧ exclusions q (c.factsAllowing p) = [] := by
  obtain ⟨f, hf, hn, he⟩ :=
    select_chosen_mem (selectRecordAllowing_decision_select h fun _ => Decision.noConfusion)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
  exact ⟨c, hc, hn, he⟩

/-- A broken tie occurs only under the rule `leastName`, and its name is that of a candidate
without a reason to exclude it under the allowing profile. -/
theorem selectRecordAllowing_tieBroken {n : String} {names : List String}
    (h : (selectRecordAllowing p q ks).decision = .tieBroken n names) :
    q.tie = .leastName ∧ ∃ c ∈ ks, c.name = n ∧ exclusions q (c.factsAllowing p) = [] := by
  obtain ⟨ht, hmem, _, hall⟩ :=
    select_tieBroken (selectRecordAllowing_decision_select h fun _ => Decision.noConfusion)
  obtain ⟨f, hf, hname, he⟩ := hall n hmem
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
  exact ⟨ht, c, hc, hname, he⟩

/-- The decided name is that of a candidate that was given, without a reason to exclude it
under the allowing profile, and the names are distinct. -/
theorem selectRecordAllowing_decided {n : String}
    (h : (selectRecordAllowing p q ks).decision.decided = some n) :
    (ks.map (·.name)).Nodup ∧
      ∃ c ∈ ks, c.name = n ∧ exclusions q (c.factsAllowing p) = [] := by
  cases hd : (selectRecordAllowing p q ks).decision with
  | chosen n' d =>
    rw [hd] at h
    cases h
    exact ⟨selectRecordAllowing_nodup hd (fun _ => Decision.noConfusion)
      (fun _ => Decision.noConfusion), selectRecordAllowing_chosen_mem hd⟩
  | tieBroken n' names =>
    rw [hd] at h
    cases h
    exact ⟨selectRecordAllowing_nodup hd (fun _ => Decision.noConfusion)
      (fun _ => Decision.noConfusion), (selectRecordAllowing_tieBroken hd).2⟩
  | _ => rw [hd] at h; cases h

/-- **A candidate with a reason to exclude it is never selected**, whatever the other
candidates are: its name is not chosen, and is not the name that a tie rule chose. -/
theorem selectRecordAllowing_excluded_not_chosen {c : Candidate} (hc : c ∈ ks)
    (he : exclusions q (c.factsAllowing p) ≠ []) :
    (∀ d, (selectRecordAllowing p q ks).decision ≠ .chosen c.name d) ∧
      ∀ names, (selectRecordAllowing p q ks).decision ≠ .tieBroken c.name names := by
  have key : ∀ {dec : Decision}, (selectRecordAllowing p q ks).decision = dec →
      dec.decided = some c.name → False := fun {dec} hd hdec => by
    rw [← hd] at hdec
    obtain ⟨hn, c', hc', hname, he'⟩ := selectRecordAllowing_decided hdec
    exact he (eq_of_map_nodup hn hc' hc hname ▸ he')
  exact ⟨fun d h => key h rfl, fun names h => key h rfl⟩

/-- **A candidate that needs an assumption that is not allowed is never selected.** When a
claim of the candidate that a requirement `r` of the profile reads, as it is asked of the
candidate, carries an assumption that `r` does not allow, and every claim that supports `r` is
over the range of that claim (as when no claim states a range), the candidate's name is
neither chosen nor the name that a tie rule chose, whatever the other candidates are. -/
theorem selectRecordAllowing_not_allowed_not_chosen {c : Candidate} (hc : c ∈ ks)
    {r : Assurance.AllowingRequirement} (hr : r ∈ p) {k : Assurance.Claim} (hk : k ∈ c.claims)
    (hid : (Selection.retarget c.subject r.toRequirement).Reads k) {a : String}
    (ha : a ∈ k.carried) (hna : a ∉ r.allowed)
    (hone : ∀ d ∈ c.claims,
      (Selection.retarget c.subject r.toRequirement).Supports d → k.sameRange d = true) :
    (∀ d, (selectRecordAllowing p q ks).decision ≠ .chosen c.name d) ∧
      ∀ names, (selectRecordAllowing p q ks).decision ≠ .tieBroken c.name names :=
  selectRecordAllowing_excluded_not_chosen hc (Candidate.excludedAllowing_of_unsatisfied hr
    (Assurance.Requirement.not_satisfiedAllowing_of_not_allowed hk hid ha hna hone))

/-- **Allowing assumptions does not make up for missing evidence.** When the claims of the
candidate do not reach the level of a requirement `r` of the profile, as it is asked of the
candidate, whatever they carry (`Assurance.Requirement.SatisfiedLevel`: no claim with the id
and the subject, no range that covers, a status below the level, a refutation that applies, or
a range that is not well-formed), the candidate is never selected, for every allowed list of
every requirement. -/
theorem selectRecordAllowing_level_not_chosen {c : Candidate} (hc : c ∈ ks)
    {r : Assurance.AllowingRequirement} (hr : r ∈ p)
    (hl : ¬ (Selection.retarget c.subject r.toRequirement).SatisfiedLevel c.claims) :
    (∀ d, (selectRecordAllowing p q ks).decision ≠ .chosen c.name d) ∧
      ∀ names, (selectRecordAllowing p q ks).decision ≠ .tieBroken c.name names :=
  selectRecordAllowing_excluded_not_chosen hc
    (Candidate.excludedAllowing_of_unsatisfied hr fun h => hl h.satisfiedLevel)

/-- **A claim of unknown status is refused, whatever is allowed.** When a requirement of the
profile asks for `proven` or `tested`, and a claim that it reads, as it is asked of the
candidate, has the status `unknown`, the candidate is never selected, when every claim that
supports the requirement is over the range of that claim. -/
theorem selectRecordAllowing_unknown_not_chosen {c : Candidate} (hc : c ∈ ks)
    {r : Assurance.AllowingRequirement} (hr : r ∈ p)
    (hreq : r.required = .proven ∨ r.required = .tested) {k : Assurance.Claim}
    (hk : k ∈ c.claims) (hid : (Selection.retarget c.subject r.toRequirement).Reads k)
    (hs : k.status = .unknown)
    (hone : ∀ d ∈ c.claims,
      (Selection.retarget c.subject r.toRequirement).Supports d → k.sameRange d = true) :
    (∀ d, (selectRecordAllowing p q ks).decision ≠ .chosen c.name d) ∧
      ∀ names, (selectRecordAllowing p q ks).decision ≠ .tieBroken c.name names := by
  refine selectRecordAllowing_level_not_chosen hc hr fun hlev => ?_
  obtain ⟨⟨w, hw, hws, _, hall⟩, _⟩ := hlev
  have hle := hall k hk hid (hone w hw hws)
  rw [(Selection.retarget_same c.subject r.toRequirement).2.1, hs] at hle
  rcases hreq with h | h <;> rw [h] at hle <;> exact absurd hle (by decide)

/-- `selectRecordAllowing_not_allowed_not_chosen` for claims that state no range, with no
hypothesis on the supporting claims. -/
theorem selectRecordAllowing_not_allowed_not_chosen_of_no_domain {c : Candidate} (hc : c ∈ ks)
    {r : Assurance.AllowingRequirement} (hr : r ∈ p)
    (hcs : ∀ k ∈ c.claims, k.domain = none) {k : Assurance.Claim} (hk : k ∈ c.claims)
    (hid : (Selection.retarget c.subject r.toRequirement).Reads k) {a : String}
    (ha : a ∈ k.carried) (hna : a ∉ r.allowed) :
    (∀ d, (selectRecordAllowing p q ks).decision ≠ .chosen c.name d) ∧
      ∀ names, (selectRecordAllowing p q ks).decision ≠ .tieBroken c.name names :=
  selectRecordAllowing_not_allowed_not_chosen hc hr hk hid ha hna fun d hd _ =>
    Assurance.Claim.sameRange_of_no_domain (hcs k hk) (hcs d hd)

/-- `selectRecordAllowing_unknown_not_chosen` for claims that state no range, with no
hypothesis on the supporting claims. -/
theorem selectRecordAllowing_unknown_not_chosen_of_no_domain {c : Candidate} (hc : c ∈ ks)
    {r : Assurance.AllowingRequirement} (hr : r ∈ p)
    (hreq : r.required = .proven ∨ r.required = .tested)
    (hcs : ∀ k ∈ c.claims, k.domain = none) {k : Assurance.Claim} (hk : k ∈ c.claims)
    (hid : (Selection.retarget c.subject r.toRequirement).Reads k)
    (hs : k.status = .unknown) :
    (∀ d, (selectRecordAllowing p q ks).decision ≠ .chosen c.name d) ∧
      ∀ names, (selectRecordAllowing p q ks).decision ≠ .tieBroken c.name names :=
  selectRecordAllowing_unknown_not_chosen hc hr hreq hk hid hs fun d hd _ =>
    Assurance.Claim.sameRange_of_no_domain (hcs k hk) (hcs d hd)

/-- The record does not depend on the order of the candidates. -/
theorem selectRecordAllowing_perm (hp : ks.Perm ks') :
    selectRecordAllowing p q ks = selectRecordAllowing p q ks' := by
  have hn := (hp.map (·.name)).nodup_iff
  have hs := (hp.map (·.subject)).nodup_iff
  rw [selectRecordAllowing_eq, selectRecordAllowing_eq]
  by_cases hc : (ks.map (·.name)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup
  · have hc' : (ks'.map (·.name)).Nodup ∧ ¬ (ks'.map (·.subject)).Nodup :=
      ⟨hn.1 hc.1, fun h => hc.2 (hs.2 h)⟩
    rw [ite_eq_left hc, ite_eq_left hc', sortNames_perm (hp.map (·.name)),
      sortNames_perm (hp.map (·.subject))]
  · have hc' : ¬ ((ks'.map (·.name)).Nodup ∧ ¬ (ks'.map (·.subject)).Nodup) :=
      fun h => hc ⟨hn.2 h.1, fun h' => h.2 (hs.1 h')⟩
    rw [ite_eq_right hc, ite_eq_right hc', select_perm (hp.map _)]

/-- `findByName` does not depend on the order of the candidates. -/
theorem findByName_perm (hp : ks.Perm ks') (n : String) :
    findByName ks n = findByName ks' n := by
  have hn := (hp.map (·.name)).nodup_iff
  unfold findByName
  by_cases hnd : (ks.map (·.name)).Nodup
  · rw [ite_eq_left hnd, ite_eq_left (hn.1 hnd)]
    cases h1 : ks.find? (·.name == n) with
    | none =>
      cases h2 : ks'.find? (·.name == n) with
      | none => rfl
      | some c' =>
        have hc' := hp.mem_iff.2 (List.mem_of_find?_eq_some h2)
        exact absurd (List.find?_some h2) (List.find?_eq_none.1 h1 c' hc')
    | some c =>
      cases h2 : ks'.find? (·.name == n) with
      | none =>
        have hc := hp.mem_iff.1 (List.mem_of_find?_eq_some h1)
        exact absurd (List.find?_some h1) (List.find?_eq_none.1 h2 c hc)
      | some c' =>
        have hc' := hp.mem_iff.2 (List.mem_of_find?_eq_some h2)
        have e1 := List.find?_some h1
        have e2 := List.find?_some h2
        simp only [beq_iff_eq] at e1 e2
        rw [eq_of_map_nodup hnd (List.mem_of_find?_eq_some h1) hc' (e1.trans e2.symm)]
  · rw [ite_eq_right hnd, ite_eq_right fun h => hnd (hn.2 h)]

/-- **The same request gives the same record, in every order of the candidates.** The whole
record of `selectWithAllowing`, with its exclusions, reasons, decision and adopted assumptions,
is the same for every permutation of the candidates. -/
theorem selectWithAllowing_perm (hp : ks.Perm ks') :
    selectWithAllowing p q ks = selectWithAllowing p q ks' := by
  rw [selectWithAllowing_eq p q ks, selectWithAllowing_eq p q ks']
  simp only [selectRecordAllowing_perm hp, findByName_perm hp]

/-- The record of `selectWithAllowing` is `selectRecordAllowing`. -/
theorem selectWithAllowing_record (p : Assurance.AllowingProfile) (q : Quality.Requirement)
    (ks : List Candidate) : (selectWithAllowing p q ks).record = selectRecordAllowing p q ks :=
  rfl

/-- With names distinct, `findByName` finds the candidate with the name. -/
theorem findByName_of_mem (hn : (ks.map (·.name)).Nodup) {c : Candidate} (hc : c ∈ ks) :
    findByName ks c.name = some c := by
  unfold findByName
  rw [ite_eq_left hn]
  cases h : ks.find? (·.name == c.name) with
  | none => exact absurd (by simp) (List.find?_eq_none.1 h c hc)
  | some c' =>
    have e := List.find?_some h
    simp only [beq_iff_eq] at e
    rw [eq_of_map_nodup hn (List.mem_of_find?_eq_some h) hc e]

/-- **The decided candidate and its assumptions are recorded.** When the decision names a
candidate, the record states that candidate's name with its adopted assumptions, and the
candidate has no reason to exclude it under the allowing profile. -/
theorem selectWithAllowing_adopted {n : String}
    (h : (selectWithAllowing p q ks).record.decision.decided = some n) :
    ∃ c ∈ ks, c.name = n ∧ exclusions q (c.factsAllowing p) = [] ∧
      (selectWithAllowing p q ks).adopted = some (n, c.adopted p) := by
  change (selectRecordAllowing p q ks).decision.decided = some n at h
  obtain ⟨hn, c, hc, rfl, he⟩ := selectRecordAllowing_decided h
  refine ⟨c, hc, rfl, he, ?_⟩
  show (selectRecordAllowing p q ks).decision.decided.bind _ = _
  rw [h]
  simp [findByName_of_mem hn hc]
  rfl

/-- **No assumption-conditioned guarantee is recorded as unconditional.** When the record
states the decided candidate with no adopted assumption, that candidate's claims meet the
requirements of the profile, without their allowed lists, under the plain `Assurance.check`. -/
theorem selectWithAllowing_unconditional {n : String}
    (h : (selectWithAllowing p q ks).adopted = some (n, [])) :
    ∃ c ∈ ks, c.name = n ∧
      Assurance.check c.claims (c.profile (p.map (·.toRequirement))) = .met := by
  have hd : (selectRecordAllowing p q ks).decision.decided = some n := by
    have h' : ((selectRecordAllowing p q ks).decision.decided.bind fun m =>
        (findByName ks m).map fun c => (m, c.adopted p)) = some (n, []) := h
    revert h'
    cases (selectRecordAllowing p q ks).decision.decided with
    | none => simp
    | some m =>
      simp only [Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq]
      rintro ⟨_, _, rfl, _⟩
      rfl
  obtain ⟨c, hc, rfl, he, hrec⟩ := selectWithAllowing_adopted hd
  rw [h] at hrec
  have hnil : c.adopted p = [] := (Prod.mk.inj (Option.some.inj hrec)).2.symm
  exact ⟨c, hc, rfl, Candidate.check_met_of_adopted_nil (meets_of_exclusions_nil he).2.2 hnil⟩

/-- **The reasons name the assumptions that are not allowed** (soundness). Each entry of the
refusals is that of a candidate that was given, and lists exactly the requirements that
`Assurance.checkAllowing` reports for it, each with `Assurance.Requirement.refusals`. The
converse, for distinct names and subjects, is `selectWithAllowing_refusals_complete`. -/
theorem selectWithAllowing_refusals {e : String ×
    List (Assurance.AllowingRequirement × List Assurance.Refusal)}
    (h : e ∈ (selectWithAllowing p q ks).refusals) :
    ∃ c ∈ ks, c.name = e.1 ∧ e.2 = c.refusals p ∧ e.2 ≠ [] := by
  obtain ⟨x, _, hx⟩ := List.mem_filterMap.1 h
  obtain ⟨c, hl, hc⟩ := Option.bind_eq_some_iff.1 hx
  unfold findByName at hl
  split at hl
  · obtain hmem := List.mem_of_find?_eq_some hl
    have hname := List.find?_some hl
    simp only [beq_iff_eq] at hname
    split at hc
    · cases hc
    · next rs hrs =>
      cases hc
      exact ⟨c, hmem, hname, hrs.symm, List.cons_ne_nil _ _⟩
  · cases hl

/-- **Every candidate refused on its evidence has its reasons recorded** (completeness). For
distinct names and subjects, a candidate whose claims do not meet the allowing profile has an
entry in the refusals, with its name and `Candidate.refusals`, which is not empty. -/
theorem selectWithAllowing_refusals_complete (hn : (ks.map (·.name)).Nodup)
    (hs : (ks.map (·.subject)).Nodup) {c : Candidate} (hc : c ∈ ks)
    (hunmet : (c.factsAllowing p).assurance ≠ .met) :
    (c.name, c.refusals p) ∈ (selectWithAllowing p q ks).refusals ∧ c.refusals p ≠ [] := by
  have hne : c.refusals p ≠ [] := by
    unfold Candidate.refusals
    rw [Ne, List.map_eq_nil_iff]
    exact fun h => hunmet (allowingVerdict_eq_met_iff.2 h)
  have hex : exclusions q (c.factsAllowing p) ≠ [] := fun he =>
    hunmet (Evidentc.Realization.meets_of_exclusions_nil he).2.2
  have hmem : (c.name, exclusions q (c.factsAllowing p)) ∈
      (selectRecordAllowing p q ks).excluded := by
    rw [selectRecordAllowing_select fun h => h.2 hs]
    exact (select_excluded (q := q) (cs := ks.map (Candidate.factsAllowing p))
      (by rw [factsAllowing_names]; exact hn)).2 ⟨_, List.mem_map_of_mem hc, rfl, hex⟩
  refine ⟨List.mem_filterMap.2 ⟨_, hmem, ?_⟩, hne⟩
  show (findByName ks c.name).bind _ = _
  rw [findByName_of_mem hn hc, Option.bind_some]
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
  have hx' : (Assurance.checkAllowing c.claims (c.allowingProfileWith
      (fun c => c.own.map fun r => { toRequirement := r }) p)).map
      (fun r => (r, r.toRequirement.refusals r.allowed c.claims)) = x :: xs := hx
  rw [hx', hx]

/-! ### One construction of what a candidate is asked -/

/-- **The same requirements on both paths.** Without their allowed lists, the requirements of
the allowing profile as it is asked of the candidate are those of the plain profile as it is
asked of the candidate (`Candidate.profile`), in the same order: the own requirements, then
the requirements of `p` with the candidate's subject put in. Allowing assumptions changes
only the allowed lists. -/
theorem Candidate.allowingProfile_requirements (p : Assurance.AllowingProfile) (c : Candidate) :
    (c.allowingProfile p).map (·.toRequirement) = c.profile (p.map (·.toRequirement)) := by
  unfold Candidate.allowingProfile Candidate.asked
  rw [Candidate.profile_eq, List.map_append, List.map_map, List.map_map, List.map_map]
  exact congrArg (· ++ _) (List.map_id' _)

/-- **Allowing assumptions removes no requirement.** Each requirement of the plain profile as
it is asked of the candidate, its own requirements included, is in the allowing profile as it
is asked of the candidate, with some allowed list. -/
theorem Candidate.mem_allowingProfile_of_mem_profile {c : Candidate}
    {r : Assurance.Requirement} (hr : r ∈ c.profile (p.map (·.toRequirement))) :
    ∃ a ∈ c.allowingProfile p, a.toRequirement = r := by
  rw [← Candidate.allowingProfile_requirements] at hr
  exact List.mem_map.1 hr

/-- **The own requirements come first, as written.** On the plain path, the own requirements
of the candidate are the beginning of its profile, whatever the profile `p` is: retargeting
the requirements of `p` does not reach them, so their subject is never replaced. -/
theorem Candidate.own_prefix_profile (p : Assurance.Profile) (c : Candidate) :
    c.own <+: c.profile p := by
  rw [Candidate.profile_eq]
  exact List.prefix_append _ _

/-- **The ranges asked are the ranges written.** The range of each requirement asked of the
candidate is the range of its own requirement or of the requirement of `p` it comes from:
putting in the subject does not widen it. -/
theorem Candidate.profile_domains (p : Assurance.Profile) (c : Candidate) :
    (c.profile p).map (·.domain) = c.own.map (·.domain) ++ p.map (·.domain) := by
  rw [Candidate.profile_eq, List.map_append, List.map_map]
  exact congrArg _ (List.map_congr_left fun r _ => (Selection.retarget_same c.subject r).2.2)

/-- **The levels asked are the levels written.** The level of each requirement asked of the
candidate is the level of its own requirement or of the requirement of `p` it comes from. -/
theorem Candidate.profile_required (p : Assurance.Profile) (c : Candidate) :
    (c.profile p).map (·.required) = c.own.map (·.required) ++ p.map (·.required) := by
  rw [Candidate.profile_eq, List.map_append, List.map_map]
  exact congrArg _ (List.map_congr_left fun r _ => (Selection.retarget_same c.subject r).2.1)

/-- The ranges asked on the allowing path are those written, whatever is allowed. -/
theorem Candidate.allowingProfile_domains (p : Assurance.AllowingProfile) (c : Candidate) :
    (c.allowingProfile p).map (·.domain) = c.own.map (·.domain) ++ p.map (·.domain) := by
  have h := congrArg (List.map (·.domain)) (Candidate.allowingProfile_requirements p c)
  simp only [List.map_map] at h
  rw [show (fun r : Assurance.AllowingRequirement => r.domain) =
      (fun r : Assurance.Requirement => r.domain) ∘ (·.toRequirement) from rfl, h,
    Candidate.profile_domains, List.map_map]

/-- **Allowing more assumptions does not lower a level.** The levels asked on the allowing
path are those written, whatever the allowed lists are. -/
theorem Candidate.allowingProfile_required (p : Assurance.AllowingProfile) (c : Candidate) :
    (c.allowingProfile p).map (·.required) = c.own.map (·.required) ++ p.map (·.required) := by
  have h := congrArg (List.map (·.required)) (Candidate.allowingProfile_requirements p c)
  simp only [List.map_map] at h
  rw [show (fun r : Assurance.AllowingRequirement => r.required) =
      (fun r : Assurance.Requirement => r.required) ∘ (·.toRequirement) from rfl, h,
    Candidate.profile_required, List.map_map]

/-- **Allowing does not make up for a level.** When the claims of the candidate meet the
allowing profile, every requirement of the plain profile as it is asked of the candidate, its
own requirements included, reaches its level on those claims
(`Assurance.Requirement.SatisfiedLevel`), whatever is allowed. -/
theorem Candidate.satisfiedLevel_of_factsAllowing_met {c : Candidate}
    (hmet : (c.factsAllowing p).assurance = .met) :
    ∀ r ∈ c.profile (p.map (·.toRequirement)), r.SatisfiedLevel c.claims := fun r hr => by
  obtain ⟨a, ha, rfl⟩ := Candidate.mem_allowingProfile_of_mem_profile hr
  exact (Assurance.checkAllowing_eq_nil_iff.1 (allowingVerdict_eq_met_iff.1 hmet) a ha
    ).satisfiedLevel

/-- **An own requirement is met with no assumption.** When the claims of the candidate meet
the allowing profile, they satisfy each own requirement under the plain check, whatever `p`
allows: the requirement that `Plan.check` puts on the same claims. -/
theorem Candidate.own_satisfied_of_factsAllowing_met {c : Candidate}
    (hmet : (c.factsAllowing p).assurance = .met) :
    ∀ r ∈ c.own, r.Satisfied c.claims := fun _ hr =>
  Assurance.Requirement.satisfied_iff_satisfiedAllowing_nil.2
    (Assurance.checkAllowing_eq_nil_iff.1 (allowingVerdict_eq_met_iff.1 hmet) _
      (Candidate.mem_allowingProfile_own hr))

/-- **An own requirement that is not met excludes, on the allowing path too.** A candidate
whose claims do not satisfy one of its own requirements under the plain check has a reason to
exclude it under every allowing profile, the empty one included. -/
theorem Candidate.excludedAllowing_of_own_unsatisfied {c : Candidate}
    {r : Assurance.Requirement} (hr : r ∈ c.own) (h : ¬ r.Satisfied c.claims) :
    exclusions q (c.factsAllowing p) ≠ [] := fun he =>
  h (Candidate.own_satisfied_of_factsAllowing_met
    (Evidentc.Realization.meets_of_exclusions_nil he).2.2 r hr)

/-- **Another subject's evidence does not serve, on the allowing path too.** When a requirement
among the candidate's own states the subject `s`, and no claim of the candidate with the id
of that requirement is about `s`, the candidate has a reason to exclude it, whatever the
allowing profile is and whatever it allows. -/
theorem Candidate.excludedAllowing_of_no_own_claim_about {c : Candidate}
    {r : Assurance.Requirement} (hr : r ∈ c.own) {s : String} (hs : r.subject = some s)
    (h : ∀ k ∈ c.claims, k.id = r.claim → k.subject ≠ some s) :
    exclusions q (c.factsAllowing p) ≠ [] :=
  Candidate.excludedAllowing_of_own_unsatisfied hr
    (Assurance.Requirement.not_satisfied_of_no_claim_about hs h)

/-- With the empty allowing profile, a candidate is asked its own requirements, with nothing
allowed. -/
theorem Candidate.allowingProfile_nil (c : Candidate) :
    c.allowingProfile [] = c.own.map fun r => { toRequirement := r } := by
  unfold Candidate.allowingProfile Candidate.asked
  rw [List.map_nil, List.append_nil]

/-! ### The one body, for every form of the own requirements -/

/-- **The strict entry is the strict case.** `selectWith` is the record of `selectWithAllowing`
with the profile read with no allowed assumption. -/
theorem selectWith_eq (p : Assurance.Profile) (q : Quality.Requirement) (ks : List Candidate) :
    selectWith p q ks = (selectWithAllowing (p.map fun r => { toRequirement := r }) q ks).record :=
  rfl

/-- The adopted assumptions of a candidate are the flat view of `adoptedBy`. -/
theorem Candidate.adopted_eq (p : Assurance.AllowingProfile) (c : Candidate) :
    c.adopted p = adoptedNames (adoptedBy c.claims (c.allowingProfile p)) :=
  rfl

section With

variable {own own' : Candidate → Assurance.AllowingProfile}

/-- The record of `selectWithAllowingWith` is `selectRecordWith`. -/
theorem selectWithAllowingWith_record (own : Candidate → Assurance.AllowingProfile)
    (p : Assurance.AllowingProfile) (q : Quality.Requirement) (ks : List Candidate) :
    (selectWithAllowingWith own p q ks).record = selectRecordWith own p q ks :=
  rfl

/-- The profile that the record of `selectRecordWith` states: none when an own requirement
allows a name (`allowsOwn`), and otherwise `recordProfile p`. -/
theorem selectRecordWith_profile (own : Candidate → Assurance.AllowingProfile)
    (p : Assurance.AllowingProfile) (q : Quality.Requirement) (ks : List Candidate) :
    (selectRecordWith own p q ks).profile =
      if allowsOwn own ks then none else recordProfile p := by
  unfold selectRecordWith
  dsimp only
  split <;> rfl

/-- The record depends on the own requirements of the candidates given only. -/
theorem selectRecordWith_congr (h : ∀ c ∈ ks, own c = own' c) :
    selectRecordWith own p q ks = selectRecordWith own' p q ks := by
  have ha : allowsOwn own ks = allowsOwn own' ks := by
    apply Bool.eq_iff_iff.2
    simp only [allowsOwn, List.any_eq_true]
    exact ⟨fun ⟨c, hc, hx⟩ => ⟨c, hc, by rw [← h c hc]; exact hx⟩,
      fun ⟨c, hc, hx⟩ => ⟨c, hc, by rw [h c hc]; exact hx⟩⟩
  have hm : (ks.map fun c =>
      ({ name := c.name, values := c.values,
         assurance := Selection.allowingVerdict c.claims (c.allowingProfileWith own p) } :
        Facts)) =
      ks.map fun c =>
      ({ name := c.name, values := c.values,
         assurance := Selection.allowingVerdict c.claims (c.allowingProfileWith own' p) } :
        Facts) :=
    List.map_congr_left fun c hc => by
      simp only [Selection.Candidate.allowingProfileWith, h c hc]
  unfold selectRecordWith
  rw [ha, hm]

/-- A decision of `selectRecordWith` other than `duplicateSubjects` is that of the comparison. -/
private theorem selectRecordWith_decision_select {dec : Decision}
    (hd : (selectRecordWith own p q ks).decision = dec)
    (hne : ∀ ss, dec ≠ .duplicateSubjects ss) :
    (select q (ks.map fun c =>
      ({ name := c.name, values := c.values,
         assurance := Selection.allowingVerdict c.claims (c.allowingProfileWith own p) } :
        Facts))).decision = dec := by
  unfold selectRecordWith at hd
  dsimp only at hd
  by_cases hc : (ks.map (·.name)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup
  · rw [ite_eq_left hc] at hd
    exact absurd hd.symm (hne _)
  · rw [ite_eq_right hc] at hd
    exact hd

/-- **The decided candidate of the one body.** The decided name is that of a candidate that was
given, whose claims meet what it is asked under `Assurance.checkAllowing`, and the names are
distinct. -/
theorem selectRecordWith_decided {n : String}
    (h : (selectRecordWith own p q ks).decision.decided = some n) :
    (ks.map (·.name)).Nodup ∧ ∃ c ∈ ks, c.name = n ∧
      Assurance.checkAllowing c.claims (c.allowingProfileWith own p) = [] := by
  have hnames : (ks.map fun c =>
      ({ name := c.name, values := c.values,
         assurance := Selection.allowingVerdict c.claims (c.allowingProfileWith own p) } :
        Facts)).map (·.name) = ks.map (·.name) := by
    rw [List.map_map]
    rfl
  have hnodup : ∀ {dec : Decision}, (selectRecordWith own p q ks).decision = dec →
      (∀ ns, dec ≠ .duplicateNames ns) → (∀ ss, dec ≠ .duplicateSubjects ss) →
      (ks.map (·.name)).Nodup := fun hd hne hne' => by
    have hs := select_duplicateNames_iff (q := q) (cs := ks.map fun c =>
      ({ name := c.name, values := c.values,
         assurance := Selection.allowingVerdict c.claims (c.allowingProfileWith own p) } :
        Facts)) (ns := repeated (sortNames (ks.map (·.name))))
    rw [hnames] at hs
    refine Classical.byContradiction fun hn => hne (repeated (sortNames (ks.map (·.name)))) ?_
    rw [← selectRecordWith_decision_select hd hne']
    exact hs.2 ⟨hn, rfl⟩
  have hmet : ∀ c ∈ ks, exclusions q
      ({ name := c.name, values := c.values,
         assurance := Selection.allowingVerdict c.claims (c.allowingProfileWith own p) } :
        Facts) = [] → Assurance.checkAllowing c.claims (c.allowingProfileWith own p) = [] :=
    fun _ _ he => allowingVerdict_eq_met_iff.1 (meets_of_exclusions_nil he).2.2
  cases hd : (selectRecordWith own p q ks).decision with
  | chosen n' d =>
    rw [hd] at h
    cases h
    obtain ⟨f, hf, hn, he⟩ :=
      select_chosen_mem (selectRecordWith_decision_select hd fun _ => Decision.noConfusion)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    exact ⟨hnodup hd (fun _ => Decision.noConfusion) (fun _ => Decision.noConfusion),
      c, hc, hn, hmet c hc he⟩
  | tieBroken n' names =>
    rw [hd] at h
    cases h
    obtain ⟨_, hmem, _, hall⟩ :=
      select_tieBroken (selectRecordWith_decision_select hd fun _ => Decision.noConfusion)
    obtain ⟨f, hf, hname, he⟩ := hall n hmem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    exact ⟨hnodup hd (fun _ => Decision.noConfusion) (fun _ => Decision.noConfusion),
      c, hc, hname, hmet c hc he⟩
  | _ => rw [hd] at h; cases h

/-- **The decided candidate and its assumptions are recorded, for every form of the own
requirements.** When the decision names a candidate, the record states that candidate's name
with the adopted assumptions of `adoptedBy` on what it is asked. -/
theorem selectWithAllowingWith_adopted {n : String}
    (h : (selectWithAllowingWith own p q ks).record.decision.decided = some n) :
    ∃ c ∈ ks, c.name = n ∧
      Assurance.checkAllowing c.claims (c.allowingProfileWith own p) = [] ∧
      (selectWithAllowingWith own p q ks).adopted =
        some (n, adoptedNames (adoptedBy c.claims (c.allowingProfileWith own p))) := by
  change (selectRecordWith own p q ks).decision.decided = some n at h
  obtain ⟨hn, c, hc, rfl, hm⟩ := selectRecordWith_decided h
  refine ⟨c, hc, rfl, hm, ?_⟩
  show (selectRecordWith own p q ks).decision.decided.bind _ = _
  rw [h]
  simp [findByName_of_mem hn hc]

end With

end Allowing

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

/-- A proven claim with the id `id`, about `subject`. -/
def provenAbout (subject id : String) : Assurance.Claim :=
  { proven id with subject := some subject }

/-- The subject of a candidate of the examples. It stands for what the path that builds
candidates computes, the site and the printed text of the generated code, and is shortened
here to the site and the name. -/
def code (name : String) : String := "rust: " ++ name

/-- What the examples require of the evidence: `realizes`, proven. It states no subject, so it
is asked of each candidate about the candidate's own subject. It is an input of the assurance
model, not of the selection. -/
def realizesProven : Assurance.Profile := [{ claim := "realizes", required := .proven }]

def direct : Candidate :=
  { name := "direct", subject := code "direct",
    values := [(maxError, 0), (divisions, 1), (inputBits, 29)],
    claims := [provenAbout (code "direct") "realizes"] }

def split : Candidate :=
  { name := "split", subject := code "split",
    values := [(maxError, 0), (divisions, 3), (inputBits, 32)],
    claims := [provenAbout (code "split") "realizes"] }

def fixed : Candidate :=
  { name := "fixed", subject := code "fixed",
    values := [(maxError, 2), (divisions, 0), (inputBits, 16)],
    claims := [provenAbout (code "fixed") "realizes"] }

/-- What `realizesProven` asks of the candidate with the name `name`, as an exclusion states
it when it fails. -/
def asked (name : String) : Assurance.Requirement :=
  { claim := "realizes", required := .proven, subject := some (code name) }

/-- `fixed` without its count of divisions. -/
def fixedUncounted : Candidate := { fixed with values := [(maxError, 2), (inputBits, 16)] }

/-- `split` with evidence from tests only. -/
def splitTested : Candidate :=
  { split with claims := [{ provenAbout (code "split") "realizes" with status := .tested }] }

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
      ("split", [.unmetAssurance [asked "split"]])],
    comparison := [], decision := .refused }

-- No claim at all: the assurance model's verdict is unmet, and the candidate is excluded.
#guard selectWith realizesProven accuracyFirst [{ direct with claims := [] }, split] ==
  { profile := some realizesProven, considered := ["direct", "split"],
    excluded := [("direct", [.unmetAssurance [asked "direct"]])],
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
    excluded := [("direct", [.unmetAssurance [asked "direct"]])],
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
  { direct with claims := [{ provenAbout (code "direct") "realizes" with status := first },
      { provenAbout (code "direct") "realizes" with status := second }] }

-- Two claims with one id: the assurance model reads both and the weaker decides, in either
-- order (`selectWith_claims_perm` is the theorem).
#guard selectWith realizesProven accuracyFirst [twoClaims .proven .tested, split] ==
  { profile := some realizesProven, considered := ["direct", "split"],
    excluded := [("direct", [.unmetAssurance [asked "direct"]])],
    comparison := [], decision := .chosen "split" none }
#guard selectWith realizesProven accuracyFirst [twoClaims .tested .proven, split] ==
  selectWith realizesProven accuracyFirst [twoClaims .proven .tested, split]

-- Two claims with one id that both meet the requirement do not exclude the candidate.
#guard (selectWith realizesProven accuracyFirst [twoClaims .proven .proven, split]).decision ==
  .chosen "direct" (some divisions)

/-! ### Examples of the selection with allowed assumptions -/

/-- The candidate `k` with one proven claim `realizes` about its own subject, that names the
assumptions `as`. -/
def withAssumptions (k : Candidate) (as : List String) : Candidate :=
  { k with claims := [{ provenAbout k.subject "realizes" with assumptions := as }] }

/-- `realizes`, proven, with the assumptions `allowed`. -/
def realizesAllowing (allowed : List String) : Assurance.AllowingProfile :=
  [{ claim := "realizes", required := .proven, allowed }]

/-- What `realizesAllowing allowed` asks of the candidate with the name `name`. -/
def askedAllowing (name : String) (allowed : List String) : Assurance.AllowingRequirement :=
  { asked name with allowed }

/-- `split`, whose proof rests on the named assumption `sqrtModel`. -/
def splitSqrt : Candidate := withAssumptions split ["sqrtModel"]

-- Nothing allowed, the default: the record is that of `selectWith` (`selectRecordAllowing_nil`
-- is the theorem). `split` is excluded, and the reasons name the assumption that is carried and
-- not allowed. `fixed` is chosen, and its guarantee rests on no assumption.
#guard (selectWithAllowing (realizesAllowing []) accuracyFirst [splitSqrt, fixed]).record ==
  selectWith realizesProven accuracyFirst [splitSqrt, fixed]
#guard selectWithAllowing (realizesAllowing []) accuracyFirst [splitSqrt, fixed] ==
  { profile := realizesAllowing [],
    record :=
      { profile := some realizesProven, considered := ["fixed", "split"],
        excluded := [("split", [.unmetAssurance [asked "split"]])], comparison := [],
        decision := .chosen "fixed" none },
    refusals := [("split", [(askedAllowing "split" [], [.assumptions ["sqrtModel"]])])],
    adopted := some ("fixed", []) }

-- `sqrtModel` allowed: `split` is admitted and, better on the error, chosen. The record states
-- that the guarantee rests on `sqrtModel`. The `Record` states no profile, since a profile
-- that allows an assumption has no place there (`selectRecordAllowing_profile_eq_none_iff`).
#guard selectWithAllowing (realizesAllowing ["sqrtModel"]) accuracyFirst [splitSqrt, fixed] ==
  { profile := realizesAllowing ["sqrtModel"],
    record :=
      { profile := none, considered := ["fixed", "split"],
        excluded := [], comparison := [{ metric := maxError, best := 0, kept := ["split"] }],
        decision := .chosen "split" (some maxError) },
    refusals := [], adopted := some ("split", ["sqrtModel"]) }

-- Negative control: another assumption allowed does not admit `split`, and the reasons name
-- the one that is missing.
#guard (selectWithAllowing (realizesAllowing ["other"]) accuracyFirst
    [splitSqrt, fixed]).refusals ==
  [("split", [(askedAllowing "split" ["other"], [.assumptions ["sqrtModel"]])])]
#guard (selectWithAllowing (realizesAllowing ["other"]) accuracyFirst
    [splitSqrt, fixed]).record.decision == .chosen "fixed" none

-- Negative control: a claim that rests on two assumptions, of which one is allowed, is refused,
-- with the other named.
#guard (selectWithAllowing (realizesAllowing ["sqrtModel"]) accuracyFirst
    [withAssumptions split ["sqrtModel", "noOverflow"], fixed]).refusals ==
  [("split", [(askedAllowing "split" ["sqrtModel"], [.assumptions ["noOverflow"]])])]

-- Negative control: allowing does not make up for evidence. A tested claim that names only
-- the allowed assumption is still below `proven`.
#guard (selectWithAllowing (realizesAllowing ["sqrtModel"]) accuracyFirst
    [{ splitSqrt with
        claims := [{ provenAbout (code "split") "realizes" with
          status := .tested, assumptions := ["sqrtModel"] }] }, fixed]).refusals ==
  [("split", [(askedAllowing "split" ["sqrtModel"], [.level .tested])])]

-- Negative control: an `assumed` claim carries its own id, and allowing that id does not raise
-- it to `proven`; a claim of status `unknown` is refused whatever is allowed.
#guard (selectWithAllowing (realizesAllowing ["realizes"]) accuracyFirst
    [{ split with claims := [{ provenAbout (code "split") "realizes" with status := .assumed }] },
      fixed]).record.decision == .chosen "fixed" none
#guard (selectWithAllowing (realizesAllowing ["sqrtModel"]) accuracyFirst
    [{ split with claims := [{ provenAbout (code "split") "realizes" with status := .unknown }] },
      fixed]).record.decision == .chosen "fixed" none

-- Negative control: an assumption allowed by one requirement is not allowed by another. The
-- claim `bounded` of `split` names `sqrtModel`, which only the requirement on `realizes`
-- allows; `fixed` has both claims without an assumption.
#guard (selectWithAllowing
    [{ claim := "realizes", required := .proven, allowed := ["sqrtModel"] },
      { claim := "bounded", required := .proven }] accuracyFirst
    [{ splitSqrt with claims := splitSqrt.claims ++
      [{ provenAbout (code "split") "bounded" with assumptions := ["sqrtModel"] }] },
      { fixed with claims := fixed.claims ++ [provenAbout (code "fixed") "bounded"] }]).record ==
  { profile := none, considered := ["fixed", "split"],
    excluded := [("split", [.unmetAssurance
      [{ claim := "bounded", required := .proven, subject := some (code "split") }]])],
    comparison := [], decision := .chosen "fixed" none }

-- A candidate without an assumption beside one with an allowed assumption: the one chosen is
-- recorded with no assumption, and the record is the same in every order of the candidates
-- (`selectWithAllowing_perm` is the theorem).
#guard (selectWithAllowing (realizesAllowing ["sqrtModel"]) accuracyFirst
    [direct, splitSqrt, fixed]).adopted == some ("direct", [])
#guard selectWithAllowing (realizesAllowing ["sqrtModel"]) accuracyFirst
    [fixed, splitSqrt, direct] ==
  selectWithAllowing (realizesAllowing ["sqrtModel"]) accuracyFirst [direct, splitSqrt, fixed]

-- A tie broken by a stated rule records the assumptions of the name that the rule chose.
#guard (selectWithAllowing (realizesAllowing ["sqrtModel"]) { accuracyOnly with tie := .leastName }
    [splitSqrt, withAssumptions direct ["sqrtModel"]]).adopted == some ("direct", ["sqrtModel"])

-- No decided candidate, no adopted assumption: the default tie rule refuses.
#guard (selectWithAllowing (realizesAllowing ["sqrtModel"]) accuracyOnly
    [splitSqrt, withAssumptions direct ["sqrtModel"]]).adopted == none

end Example

end Evidentc.Realization
