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

* `Selection.KeyOrder K`, a decidable total order on the keys, passed by the caller;
* `Selection.Candidate`, a candidate as it is given: its key, the subject that its claims
  must be about, its values and the claims at hand for it;
* `Selection.Facts`, what is known of one candidate: its key, its values, and the verdict of
  the assurance model on it, with `Selection.Facts.value?` and `Selection.Facts.Meets`.
  `Candidate.facts p` computes it with `Assurance.check` for the profile `p` as it is asked
  of the candidate (`Candidate.profile`);
* `Selection.Exclusion`, `Selection.Step`, `Selection.Decision` and `Selection.Record`, the
  result of a selection: the profile the verdicts were computed under, the candidates that
  were considered, each excluded candidate with its reasons, the comparison of the others
  objective by objective, and the decision;
* `Selection.Admitted p q`, a candidate together with the proof that the check under `p` and
  `q` gives no reason to exclude it, and `admitted p q cs`, the admitted candidates of `cs`.

**Keys and their order.** A candidate is identified by a key of a type `K` with decidable
equality, not by a free name. The module is generic in `K`: the key that the product path is
to use, the candidate identity (implementation, site, output language and convention), is
built by the offers, not here, and two of its parts are open: how an implementation is named
outside one elaboration (Q-i1) and how two lowered models are compared, by a decidable
equality or a digest of their printing (Q-i2). The order of the keys is an argument of
`selectWith`, a `Selection.KeyOrder K`, and not an instance: it puts the lists of the record in
order and, under the rule `leastName`, breaks a tie by the least key (`KeyOrder.least`), so
what decides a broken tie is the order the caller passed, and no instance search. For names,
`KeyOrder.string` is `≤` on strings, its least key is `List.min?`
(`KeyOrder.string_least`) and its order of a list is that of the names
(`sortKeys_string`), so a caller with names as keys gets the record it got before.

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

**Two candidates with one subject are refused.** When the keys are distinct and a subject is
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
`admitted p q cs` only when the keys and the subjects of `cs` are distinct: then it gives
exactly the candidates of `cs` that pass (`mem_admitted`, `exists_mem_admitted_iff`), and
otherwise it gives none (`admitted_eq_nil_of_duplicateKeys`,
`admitted_eq_nil_of_duplicateSubjects`), in the cases that `selectWith` refuses, since two
candidates with one subject could both be admitted on one claim. A list of `Admitted` values
built otherwise than by `admitted` is not checked for distinct subjects. The candidate that
`selectWith` chooses is one of the admitted candidates, as is every candidate of a broken tie
(`selectWith_chosen_admitted`, `selectWith_tieBroken_admitted`). No strategy is defined
here.

The order is fixed:

* the keys of the candidates must be distinct: candidates are told apart by their keys, so
  when a key is that of two candidates the decision is `duplicateKeys`, whatever their
  values, and nothing is evaluated or compared;
* then the subjects must be distinct: when a subject is that of two candidates the decision
  is `duplicateSubjects`, and nothing is evaluated or compared;
* the candidates are put in the order of their keys. Every list of the record is in that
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
   `Selection.Step` in the record, with the best value and the keys kept, so the record says
   where each survivor that was not chosen was dropped;
4. survivors that are equal on every objective are a tie. The requirement's tie rule decides:
   `refuse`, the default, gives the decision `tie` and no candidate; `leastName` gives
   `tieBroken`, with the least key and the keys that were tied;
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
key is the key of a candidate that was given, without any exclusion
(`selectWith_chosen_mem`); that candidate is not ambiguous, meets every hard constraint, and
its own claims meet the one profile, as it is asked of the candidate, by the verdict of
`Assurance.check` (`selectWith_chosen_meets`, from `Candidate.meets_of_exclusions_nil`),
with, for every requirement of the profile, a claim that supports it and is about the
candidate's own subject or about the subject that the requirement states
(`selectWith_chosen_supported`); a candidate whose claims do not meet the profile has a
reason to exclude it (`Candidate.excluded_of_unmet`, `Candidate.excluded_of_no_claim_about`),
and a candidate with a reason is neither chosen nor the key that a tie rule chose
(`selectWith_excluded_not_chosen`, `selectWith_other_subject_not_chosen`); on the first
objective, a chosen candidate has a value at least as good as that of every other candidate
without an exclusion (`selectWith_chosen_best_first`), and no other candidate without an
exclusion has its values on every objective (`selectWith_chosen_unique`); the only candidate
without an exclusion is chosen (`selectWith_chosen_of_only`); a decision `tieBroken` occurs
only under the rule `leastName`, its key is the least of the tied keys, and each tied key
is that of a candidate without a reason to exclude it (`selectWith_tieBroken`,
`selectWith_tieBroken_admitted`, `selectWith_tie_not_broken`); under the default rule, for
distinct keys and subjects, when every candidate without an exclusion has a value for every
objective and the objectives leave two of them or more (`bestCandidates`, by `keptBy`), the
decision is `tie` with exactly their keys (`selectWith_tie`), and they are equal on every
objective (`bestCandidates_equal`, `mem_bestCandidates`); like `admitted`, `bestCandidates`
gives none when a key or a subject occurs twice
(`bestCandidates_eq_nil_of_duplicateKeys`, `bestCandidates_eq_nil_of_duplicateSubjects`);
the decision is `refused` exactly when the keys and the subjects are distinct and every
candidate has a reason (`selectWith_refused_iff`), `duplicateKeys` exactly when a key
occurs twice (`selectWith_duplicateKeys_iff`), and `duplicateSubjects` exactly when the
keys are distinct and a subject occurs twice (`selectWith_duplicateSubjects_iff`); the
record lists
every candidate (`selectWith_considered`) and, for distinct keys and subjects, exactly the
candidates with a reason (`selectWith_excluded`); the record is the same for every
permutation of the candidates (`selectWith_perm`) and for every order of the claims of each
candidate (`selectWith_claims_perm`, from `Assurance.check_perm`).

The statements on the order of the candidates, the chosen key, its admissibility, the first
objective, the tie, the refusal, the duplicate keys, the keys considered and the exclusions
are each the statement of a private theorem about `select` (`select_perm`,
`select_chosen_mem`, `select_chosen_meets`, `select_chosen_best_first`, `select_tieBroken`,
`select_tie_not_broken`, `select_refused_iff`, `select_duplicateKeys_iff`,
`select_considered`, `select_excluded`, and `select_chosen_unique`, `select_tie`,
`select_chosen_of_only`), read for the verdicts that `Assurance.check` gives, with the
condition that the subjects are distinct for the refusal, the tie, the only candidate and
the exclusions. Also
proved, about the reasons: only a verdict `met` passes step 2
(`assuranceExclusions_eq_nil_iff`), and when a candidate's verdict is that of
`Assurance.check`, the reasons of step 2 are the same for every order of the claims it was
computed from (`assuranceExclusions_check_perm`).

Not proved here:

* that the keys of a broken tie are two or more, and that the candidates they stand for are equal
  on every objective. `selectWith_tieBroken` states that the chosen key is the least of the
  keys listed and that each is an admissible candidate, and no more. With no objective, every
  survivor is tied, and the rule `leastName` then chooses by the key alone (pinned below);
* the converse of `selectWith_tie`: that a decision `tie` occurs only with the keys of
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

Relative to the fourth version, where a candidate was identified by its name, a `String`:

* the types are generic in the key type `K`, with `[DecidableEq K]` where a key is compared:
  `Facts K`, `Candidate K`, `Step K`, `Decision K`, `Record K` and `Selection.Admitted K p q`,
  the field `name` is `key`, and `selectWith`, `bestCandidates` and `applyTie` take the order
  `o` explicitly. Every theorem is restated with them and keeps its conclusion;
* the decision `duplicateNames` is `duplicateKeys`, and so are the theorems on it
  (`selectWith_duplicateKeys_iff`, `admitted_eq_nil_of_duplicateKeys`,
  `bestCandidates_eq_nil_of_duplicateKeys`, `applyTie_duplicateKeys`), with the keys sorted by
  `sortKeys o` where the names were sorted by `sortNames`. `duplicateSubjects` is kept, with
  the subjects sorted as before: a subject is text, and the printer is not proved injective;
* `sortByName`, `mem_sortByName` and `sortByName_perm` are `sortByKey o`, `mem_sortByKey` and
  `sortByKey_perm`;
  The private `select_duplicateNames_iff`, `compareByObjectives_ne_duplicateNames`,
  `decideSurvivors_ne_duplicateNames`, `mem_survivors_sortByName` and `facts_names` are
  `select_duplicateKeys_iff`, `compareByObjectives_ne_duplicateKeys`,
  `decideSurvivors_ne_duplicateKeys`, `mem_survivors_sortByKey` and `facts_keys`;
* two conclusions changed: `selectWith_tieBroken` (and the private `select_tieBroken`)
  concludes `o.le n n' = true` where it concluded `n ≤ n'`, and `applyTie_tieBroken`
  concludes `o.least names = some n` where it concluded `names.min? = some n`. For
  `KeyOrder.string` they are the earlier statements, by `KeyOrder.string_le`
  (`KeyOrder.string.le a b = true ↔ a ≤ b`) and `KeyOrder.string_least`
  (`KeyOrder.string.least l = l.min?`); and `sortKeys_string` gives
  `sortKeys KeyOrder.string = sortNames` for `selectWith_duplicateKeys_iff`;
* new: `Selection.KeyOrder` with `KeyOrder.least`, `KeyOrder.string`,
  `KeyOrder.least_eq_some_iff`, `KeyOrder.least_eq_none_iff`, `KeyOrder.string_le`,
  `KeyOrder.string_least`, `KeyOrder.ofInjective`, and `sortKeys` with `sortKeys_perm` and
  `sortKeys_string`.
-/

namespace Evidentc.Realization

open Evident.Computation Evident.Verification
open Evident.Computation.Quality (Metric Bound TieRule)

namespace Selection

/-- **An order on the keys**, which the caller passes explicitly: a decidable total order. It
puts the lists of a record in order and breaks a tie under the rule `leastName`. It is an
argument and not an instance, so no instance search decides which candidate is chosen. -/
structure KeyOrder (K : Type) where
  /-- `le a b`: `a` comes before `b`, or is `b`. -/
  le : K → K → Bool
  trans : ∀ a b c, le a b = true → le b c = true → le a c = true
  total : ∀ a b, le a b = true ∨ le b a = true
  antisymm : ∀ a b, le a b = true → le b a = true → a = b

/-- The least element of a list in the order, `none` for the empty list. -/
def _root_.Evidentc.Realization.Internal.Selection.KeyOrder.least {K : Type} (o : KeyOrder K) :
    List K → Option K
  | [] => none
  | a :: l => some (l.foldl (fun x y => if o.le x y then x else y) a)

/-- The order of strings, `≤`: the order of the names before candidates had keys. -/
def KeyOrder.string : KeyOrder String where
  le a b := decide (a ≤ b)
  trans _ _ _ hab hbc :=
    decide_eq_true (Std.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  total a b := by rcases Std.le_total (a := a) (b := b) with h | h <;> simp [h]
  antisymm _ _ hab hba := Std.le_antisymm (of_decide_eq_true hab) (of_decide_eq_true hba)

/-- **The order read through an injective map**: `a` is before `b` when `f a` is before `f b`
in `o`. Antisymmetry needs `f` to be injective, which is the hypothesis. -/
def KeyOrder.ofInjective {K L : Type} (f : K → L) (hf : Function.Injective f) (o : KeyOrder L) :
    KeyOrder K where
  le a b := o.le (f a) (f b)
  trans a b c := o.trans (f a) (f b) (f c)
  total a b := o.total (f a) (f b)
  antisymm a b hab hba := hf (o.antisymm (f a) (f b) hab hba)

variable {K : Type}

/-- What is known of one candidate. -/
structure Facts (K : Type) where
  /-- The key of the candidate: what identifies it. -/
  key : K
  /-- The known values, one entry for a metric. -/
  values : List (Metric × Nat)
  /-- The verdict of the assurance model on the evidence for this candidate. -/
  assurance : Assurance.Verdict
  deriving Repr

/-- The value of the metric, when it is known: that of its first entry. -/
def Facts.value? (c : Facts K) (m : Metric) : Option Nat :=
  (c.values.find? (·.1 == m)).map (·.2)

/-- The candidate has a value for the bound's metric, and the value is within the bound. -/
def Facts.Meets (c : Facts K) (b : Bound) : Prop :=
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
candidates still compared, and the keys of those that have it. The candidates compared at
this step and not in `kept` were dropped here. -/
structure Step (K : Type) where
  metric : Metric
  best : Nat
  kept : List K
  deriving DecidableEq, Repr

/-- The outcome of a selection. -/
inductive Decision (K : Type) where
  /-- One candidate, and the objective that separated it from the others (`none` when it was
  the only admissible candidate). -/
  | chosen (key : K) (decidedBy : Option Metric)
  /-- The candidates `keys` are equal on every objective, and the requirement's tie rule
  `leastName` chose `key`. -/
  | tieBroken (key : K) (keys : List K)
  /-- These candidates are equal on every objective, and no candidate is chosen. -/
  | tie (keys : List K)
  /-- The objective `m` had to be consulted, and one of these candidates has no value for it. -/
  | undetermined (keys : List K) (m : Metric)
  /-- These keys are each the key of two candidates or more, so a key would not say which
  candidate is meant. -/
  | duplicateKeys (keys : List K)
  /-- The keys are distinct, and these subjects are each the subject of two candidates or
  more, so a claim about one of them would count for each of those candidates. -/
  | duplicateSubjects (subjects : List String)
  /-- No candidate is admissible. -/
  | refused
  deriving DecidableEq, Repr

/-- A candidate as it is given to `selectWith`: its key, the subject that its claims must be
about, its values and the claims at hand for it. The verdict is not a field: `selectWith`
computes it. -/
structure Candidate (K : Type) where
  /-- The key of the candidate: what identifies it. -/
  key : K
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
  deriving Repr

/-- The requirement `r`, asked about `subject` when it states no subject. A requirement that
states a subject is returned as it is written. -/
def retarget (subject : String) (r : Assurance.Requirement) : Assurance.Requirement :=
  match r.subject with
  | none => { r with subject := some subject }
  | some _ => r

/-- The profile `p` as it is asked of the candidate: each requirement that states no subject is
about the candidate's own subject, and the others are as written. -/
def Candidate.profile (p : Assurance.Profile) (c : Candidate K) : Assurance.Profile :=
  p.map (retarget c.subject)

/-- What is known of a candidate under the profile `p`: its key, its values, and the verdict
of `Assurance.check` on its claims for `p` as it is asked of the candidate
(`Candidate.profile`). -/
def Candidate.facts (p : Assurance.Profile) (c : Candidate K) : Facts K :=
  { key := c.key, values := c.values, assurance := Assurance.check c.claims (c.profile p) }

/-- The record of a selection: the profile the verdicts were computed under, when the
selection computed them, the keys of every candidate that was considered, each
excluded candidate with its reasons, the steps of the comparison of the others in the order
they were taken, and the decision. Every list is in the order of the keys. -/
structure Record (K : Type) where
  /-- The assurance profile under which every candidate's verdict was computed, as it was
  given: `selectWith` states it (`selectWith_profile`), and asks each requirement without a
  subject about the candidate's own (`Candidate.profile`). It is `none` only in the value of
  the private comparison `select`, which is given the verdicts, and in a record written by
  hand. -/
  profile : Option Assurance.Profile
  considered : List K
  excluded : List (K × List Exclusion)
  comparison : List (Step K)
  decision : Decision K
  deriving DecidableEq, Repr

end Selection

open Selection (KeyOrder Facts Candidate Exclusion Step Decision Record)

variable {K : Type} {o : KeyOrder K}

/-- The fold of `KeyOrder.least` gives an element of the list or the start, before every one
of them. -/
private theorem KeyOrder.foldl_least (o : KeyOrder K) :
    ∀ (l : List K) (a : K),
      (l.foldl (fun x y => if o.le x y then x else y) a = a ∨
        l.foldl (fun x y => if o.le x y then x else y) a ∈ l) ∧
      o.le (l.foldl (fun x y => if o.le x y then x else y) a) a = true ∧
      ∀ m ∈ l, o.le (l.foldl (fun x y => if o.le x y then x else y) a) m = true
  | [], a => ⟨.inl rfl, (o.total a a).elim id id, fun _ h => by cases h⟩
  | b :: l, a => by
    simp only [List.foldl_cons]
    by_cases hab : o.le a b = true
    · simp only [hab, ↓reduceIte]
      obtain ⟨hm, hle, hall⟩ := KeyOrder.foldl_least o l a
      refine ⟨hm.elim .inl fun h => .inr (List.mem_cons_of_mem _ h), hle, fun m hm' => ?_⟩
      rcases List.mem_cons.1 hm' with rfl | hm'
      · exact o.trans _ _ _ hle hab
      · exact hall m hm'
    · simp only [hab, Bool.false_eq_true, ↓reduceIte]
      have hba : o.le b a = true := (o.total a b).resolve_left hab
      obtain ⟨hm, hle, hall⟩ := KeyOrder.foldl_least o l b
      refine ⟨.inr (hm.elim (fun h => by rw [h]; exact List.mem_cons_self ..)
        fun h => List.mem_cons_of_mem _ h), o.trans _ _ _ hle hba, fun m hm' => ?_⟩
      rcases List.mem_cons.1 hm' with rfl | hm'
      · exact hle
      · exact hall m hm'

/-- **The least key**: it is in the list and before every key of the list, and it is the only
such key. -/
private theorem KeyOrder.least_eq_some_iff {l : List K} {n : K} :
    Internal.Selection.KeyOrder.least o l = some n ↔
      n ∈ l ∧ ∀ m ∈ l, o.le n m = true := by
  cases l with
  | nil => simp [Internal.Selection.KeyOrder.least]
  | cons a l =>
    obtain ⟨hm, hle, hall⟩ := KeyOrder.foldl_least o l a
    simp only [Internal.Selection.KeyOrder.least, Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨hm.elim (fun h => by rw [h]; exact List.mem_cons_self ..)
        fun h => List.mem_cons_of_mem _ h,
        fun m hm' => ?_⟩
      rcases List.mem_cons.1 hm' with rfl | hm'
      · exact hle
      · exact hall m hm'
    · rintro ⟨hn, hn'⟩
      have hr : l.foldl (fun x y => if o.le x y then x else y) a ∈ a :: l :=
        hm.elim (fun h => by rw [h]; exact List.mem_cons_self ..) fun h => List.mem_cons_of_mem _ h
      have hrle : o.le (l.foldl (fun x y => if o.le x y then x else y) a) n = true := by
        rcases List.mem_cons.1 hn with rfl | hn
        · exact hle
        · exact hall n hn
      exact o.antisymm _ _ hrle (hn' _ hr)

/-- The least key of a list exists exactly when the list is not empty. -/
private theorem KeyOrder.least_eq_none_iff {l : List K} :
    Internal.Selection.KeyOrder.least o l = none ↔ l = [] := by
  cases l <;> simp [Internal.Selection.KeyOrder.least]

/-- **For names, the order of the keys is `≤`.** -/
theorem KeyOrder.string_le (a b : String) : KeyOrder.string.le a b = true ↔ a ≤ b := by
  simp [KeyOrder.string]

/-- **For names, the least key is the least name** (`List.min?`, the rule `leastName` before
candidates had keys). -/
theorem KeyOrder.string_least (l : List String) :
    Internal.Selection.KeyOrder.least KeyOrder.string l = l.min? := by
  cases l with
  | nil => rfl
  | cons a l =>
    simp only [Internal.Selection.KeyOrder.least, List.min?, Option.some.injEq]
    congr
    funext x y
    simp [KeyOrder.string, min]

/-- The elements that occur twice or more, each once, in the order of their first
occurrence. -/
def repeated {α : Type} [BEq α] (l : List α) : List α :=
  (l.filter fun a => l.count a > 1).eraseDups

/-- Step 0: the metrics the candidate lists twice. -/
def ambiguities (c : Facts K) : List Exclusion :=
  (repeated (c.values.map (·.1))).map .ambiguousValue

/-- Step 1: the reasons from the hard constraints, in their order. -/
def hardExclusions (q : Quality.Requirement) (c : Facts K) : List Exclusion :=
  q.hard.filterMap fun b =>
    match c.value? b.metric with
    | none => some (.missing b.metric)
    | some v => if b.admits v then none else some (.violates b v)

/-- Step 2: the reason from the assurance model's verdict. The verdict is read, not
computed: every verdict `unmet` gives a reason, also one that states no failing
requirement. -/
def assuranceExclusions (c : Facts K) : List Exclusion :=
  match c.assurance with
  | .met => []
  | .unmet failing => [.unmetAssurance failing]

/-- The reasons to exclude a candidate: those of the first of the steps 0, 1 and 2 that has
any. -/
def exclusions (q : Quality.Requirement) (c : Facts K) : List Exclusion :=
  match ambiguities c with
  | [] =>
    match hardExclusions q c with
    | [] => assuranceExclusions c
    | reasons => reasons
  | reasons => reasons

/-- The candidates without a reason to exclude them. -/
private def survivors (q : Quality.Requirement) (cs : List (Facts K)) : List (Facts K) :=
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
private def compareByObjectives : List Metric → List (Facts K) → List (Step K) × Decision K
  | [], s => ([], .tie (s.map (·.key)))
  | m :: ms, s =>
    if s.all (fun c => (c.value? m).isSome) then
      let b := best m (s.filterMap (·.value? m))
      let kept := s.filter fun c => c.value? m == some b
      let step : Step K := { metric := m, best := b, kept := kept.map (·.key) }
      match kept with
      | [c] => ([step], .chosen c.key (some m))
      | _ => (step :: (compareByObjectives ms kept).1, (compareByObjectives ms kept).2)
    else ([], .undetermined (s.map (·.key)) m)

/-- Steps 3 and 5 on the survivors. -/
private def decideSurvivors (objectives : List Metric) :
    List (Facts K) → List (Step K) × Decision K
  | [] => ([], .refused)
  | [c] => ([], .chosen c.key none)
  | s => compareByObjectives objectives s

/-- The candidates that the objectives leave: each objective in turn keeps the candidates with
its best value. It is the comparison of step 3 without its record and without its early end,
and the statements about a tie are made with it. -/
def keptBy : List Metric → List (Facts K) → List (Facts K)
  | [], s => s
  | m :: ms, s =>
    keptBy ms (s.filter fun c => c.value? m == some (best m (s.filterMap (·.value? m))))

/-- Step 4: the tie rule. Only a tie is changed, and only by a rule other than `refuse`. -/
def applyTie (o : KeyOrder K) : TieRule → Decision K → Decision K
  | .leastName, .tie names =>
    ((Internal.Selection.KeyOrder.least o names).map fun n => Decision.tieBroken n names).getD
      (.tie names)
  | _, d => d

namespace Internal

/-- The candidates in the order of their keys. -/
def sortByKey (o : KeyOrder K) (cs : List (Facts K)) : List (Facts K) :=
  cs.mergeSort fun a b => o.le a.key b.key

/-- Keys in order. -/
def sortKeys (o : KeyOrder K) (keys : List K) : List K :=
  keys.mergeSort o.le

end Internal

/-- Strings in order: the subjects of the candidates. -/
def sortNames (names : List String) : List String :=
  names.mergeSort fun a b => decide (a ≤ b)

/-- For names, the keys are put in the order of the names. -/
theorem sortKeys_string (l : List String) : Internal.sortKeys KeyOrder.string l = sortNames l := rfl

/-- The selection on candidates with distinct keys, in the order of their keys. -/
private def selectSorted (o : KeyOrder K) (q : Quality.Requirement) (cs : List (Facts K)) :
    Record K where
  profile := none
  considered := cs.map (·.key)
  excluded := (cs.map fun c => (c.key, exclusions q c)).filter fun e => !e.2.isEmpty
  comparison := (decideSurvivors q.objectives (survivors q cs)).1
  decision := applyTie o q.tie (decideSurvivors q.objectives (survivors q cs)).2

/-- The comparison on verdicts that are given. It is private: the verdict of a candidate
(`Facts.assurance`) is whatever the caller wrote, nothing here says which claims or which
profile it was computed from, or that it was computed at all, and a hand-written `met` passes
step 2. The record says so by `profile := none`. The public entry, which computes the
verdicts from claims under one profile, is `selectWith`. -/
private def select [DecidableEq K] (o : KeyOrder K) (q : Quality.Requirement)
    (cs : List (Facts K)) : Record K :=
  if (cs.map (·.key)).Nodup then selectSorted o q (Internal.sortByKey o cs)
  else
    { profile := none, considered := Internal.sortKeys o (cs.map (·.key)), excluded := [],
      comparison := [],
      decision := .duplicateKeys (repeated (Internal.sortKeys o (cs.map (·.key)))) }

/-- **The selection, with the evidence judged by the assurance model under one profile.** The
profile `p` is given once, for all candidates. The verdict of each candidate is that of
`Evident.Verification.Assurance.check` on the candidate's own claims for `p`, where each
requirement that states no subject is asked about the candidate's own subject
(`Candidate.facts`, `Candidate.profile`), and no other verdict enters. The record states the
profile. When the keys are distinct and a subject is that of two candidates, the decision is
`duplicateSubjects` and nothing is evaluated: such candidates could share a claim. This
function reads no claim and compares no status: it calls the assurance model and the private
comparison `select`. -/
def selectWith [DecidableEq K] (o : KeyOrder K) (p : Assurance.Profile) (q : Quality.Requirement)
    (cs : List (Candidate K)) :
    (Record K) :=
  if (cs.map (·.key)).Nodup ∧ ¬ (cs.map (·.subject)).Nodup then
    { profile := some p, considered := Internal.sortKeys o (cs.map (·.key)), excluded := [],
      comparison := [],
      decision := .duplicateSubjects (repeated (sortNames (cs.map (·.subject)))) }
  else { select o q (cs.map (Candidate.facts p)) with profile := some p }

/-- The candidates without a reason to exclude them that the objectives leave, in the order
of their keys, when the keys and the subjects of `ks` are distinct: those among which
`selectWith` has to decide. None otherwise, in exactly the cases that `selectWith` refuses
with `duplicateKeys` or `duplicateSubjects` and evaluates nothing, as for `admitted`:
candidates with one subject could hold one claim about it, and it would count for each of
them. -/
def bestCandidates [DecidableEq K] (o : KeyOrder K) (p : Assurance.Profile)
    (q : Quality.Requirement)
    (ks : List (Candidate K)) :
    List (Facts K) :=
  if (ks.map (·.key)).Nodup ∧ (ks.map (·.subject)).Nodup then
    keptBy q.objectives
      ((Internal.sortByKey o (ks.map (Candidate.facts p))).filter fun c => (exclusions q c).isEmpty)
  else []

/-! ## Theorems -/

/-- **Only `met` passes.** A candidate has no reason from step 2 exactly when the assurance
model's verdict on it is `met`. -/
theorem assuranceExclusions_eq_nil_iff {c : Facts K} :
    assuranceExclusions c = [] ↔ c.assurance = .met := by
  unfold assuranceExclusions
  split <;> simp [*]

/-- When the verdict of a candidate is that of `Assurance.check`, the reasons of step 2 do
not depend on the order of the claims it was computed from. -/
theorem assuranceExclusions_check_perm {claims claims' : List Assurance.Claim}
    (h : claims.Perm claims') (p : Assurance.Profile) (c : Facts K) :
    assuranceExclusions { c with assurance := Assurance.check claims p } =
      assuranceExclusions { c with assurance := Assurance.check claims' p } := by
  rw [Assurance.check_perm h]

/-- `c` is at least as good as `c'` on `m`, both with a value. -/
def AtLeastAsGood (m : Metric) (c c' : Facts K) : Prop :=
  ∃ v v', c.value? m = some v ∧ c'.value? m = some v' ∧ m.NoWorse v v'

private theorem compareByObjectives_chosen_mem :
    ∀ (ms : List Metric) (s : List (Facts K)) {n : K} {d : Option Metric},
      (compareByObjectives ms s).2 = .chosen n d → ∃ c ∈ s, c.key = n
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
    ∀ (ms : List Metric) (s : List (Facts K)), (compareByObjectives ms s).2 ≠ .refused
  | [], _ => by simp [compareByObjectives]
  | m :: ms, s => by
    simp only [compareByObjectives]
    split
    · split
      · simp
      · exact compareByObjectives_ne_refused ms _
    · simp

private theorem compareByObjectives_ne_duplicateKeys :
    ∀ (ms : List Metric) (s : List (Facts K)) (ns : List K),
      (compareByObjectives ms s).2 ≠ .duplicateKeys ns
  | [], _, _ => by simp [compareByObjectives]
  | m :: ms, s, ns => by
    simp only [compareByObjectives]
    split
    · split
      · simp
      · exact compareByObjectives_ne_duplicateKeys ms _ ns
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
    {s : List (Facts K)} {n : K} {d : Option Metric}
    (h : (compareByObjectives (m :: ms) s).2 = .chosen n d) :
    ∃ c ∈ s, c.key = n ∧ ∀ c' ∈ s, AtLeastAsGood m c c' := by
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

private theorem decideSurvivors_chosen_mem {ms : List Metric} {s : List (Facts K)} {n : K}
    {d : Option Metric} (h : (decideSurvivors ms s).2 = .chosen n d) : ∃ c ∈ s, c.key = n := by
  unfold decideSurvivors at h
  split at h
  · cases h
  · next c => cases h; exact ⟨c, List.mem_singleton_self c, rfl⟩
  · exact compareByObjectives_chosen_mem ms s h

private theorem decideSurvivors_refused_iff {ms : List Metric} {s : List (Facts K)} :
    (decideSurvivors ms s).2 = .refused ↔ s = [] := by
  unfold decideSurvivors
  split
  · simp
  · simp
  · next h _ => simpa [compareByObjectives_ne_refused] using h

private theorem decideSurvivors_ne_duplicateKeys (ms : List Metric) (s : List (Facts K))
    (ns : List K) : (decideSurvivors ms s).2 ≠ .duplicateKeys ns := by
  unfold decideSurvivors
  split
  · simp
  · simp
  · exact compareByObjectives_ne_duplicateKeys ms s ns

private theorem compareByObjectives_ne_duplicateSubjects :
    ∀ (ms : List Metric) (s : List (Facts K)) (ss : List String),
      (compareByObjectives ms s).2 ≠ .duplicateSubjects ss
  | [], _, _ => by simp [compareByObjectives]
  | m :: ms, s, ss => by
    simp only [compareByObjectives]
    split
    · split
      · simp
      · exact compareByObjectives_ne_duplicateSubjects ms _ ss
    · simp

private theorem decideSurvivors_ne_duplicateSubjects (ms : List Metric) (s : List (Facts K))
    (ss : List String) : (decideSurvivors ms s).2 ≠ .duplicateSubjects ss := by
  unfold decideSurvivors
  split
  · simp
  · simp
  · exact compareByObjectives_ne_duplicateSubjects ms s ss

private theorem compareByObjectives_ne_tieBroken :
    ∀ (ms : List Metric) (s : List (Facts K)) (n : K) (ns : List K),
      (compareByObjectives ms s).2 ≠ .tieBroken n ns
  | [], _, _, _ => by simp [compareByObjectives]
  | m :: ms, s, n, ns => by
    simp only [compareByObjectives]
    split
    · split
      · simp
      · exact compareByObjectives_ne_tieBroken ms _ n ns
    · simp

/-- The keys of a tie are keys of candidates compared. -/
private theorem compareByObjectives_tie_mem :
    ∀ (ms : List Metric) (s : List (Facts K)) {names : List K},
      (compareByObjectives ms s).2 = .tie names → ∀ n ∈ names, ∃ c ∈ s, c.key = n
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

private theorem decideSurvivors_ne_tieBroken (ms : List Metric) (s : List (Facts K)) (n : K)
    (ns : List K) : (decideSurvivors ms s).2 ≠ .tieBroken n ns := by
  unfold decideSurvivors
  split
  · simp
  · simp
  · exact compareByObjectives_ne_tieBroken ms s n ns

private theorem decideSurvivors_tie_mem {ms : List Metric} {s : List (Facts K)} {names : List K}
    (h : (decideSurvivors ms s).2 = .tie names) : ∀ n ∈ names, ∃ c ∈ s, c.key = n := by
  unfold decideSurvivors at h
  split at h
  · cases h
  · cases h
  · exact compareByObjectives_tie_mem ms s h

/-! ### The candidates that the objectives leave -/

theorem keptBy_nil : ∀ ms : List Metric, keptBy ms ([] : List (Facts K)) = []
  | [] => rfl
  | _ :: ms => by simpa [keptBy] using keptBy_nil ms

/-- The candidates left are among those compared. -/
theorem mem_of_mem_keptBy :
    ∀ (ms : List Metric) {s : List (Facts K)} {c : Facts K}, c ∈ keptBy ms s → c ∈ s
  | [], _, _, h => h
  | _ :: ms, _, _, h => (List.mem_filter.1 (mem_of_mem_keptBy ms h)).1

/-- **The candidates left are equal on every objective.** -/
theorem keptBy_equal :
    ∀ (ms : List Metric) {s : List (Facts K)} {c c' : Facts K},
      c ∈ keptBy ms s → c' ∈ keptBy ms s →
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
    ∀ (ms : List Metric) (c : Facts K), (∀ m ∈ ms, (c.value? m).isSome) →
      keptBy ms [c] = [c]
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
    ∀ (ms : List Metric) (s : List (Facts K)),
      (∀ m ∈ ms, ∀ c ∈ s, (c.value? m).isSome) →
      (∀ c, keptBy ms s ≠ [c]) →
      (compareByObjectives ms s).2 = .tie ((keptBy ms s).map (·.key))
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
    ∀ (ms : List Metric) (s : List (Facts K)) {n : K} {d : Option Metric},
      (compareByObjectives ms s).2 = .chosen n d →
      ∃ c ∈ s, c.key = n ∧ ∀ c' ∈ s, (∀ m ∈ ms, c'.value? m = c.value? m) → c' = c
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

theorem applyTie_refuse (d : Decision K) : applyTie o .refuse d = d := by
  cases d <;> rfl

theorem applyTie_of_chosen (t : TieRule) (n : K) (m : Option Metric) :
    applyTie o t (.chosen n m) = .chosen n m := by
  cases t <;> rfl

theorem applyTie_chosen {t : TieRule} {d : Decision K} {n : K} {m : Option Metric}
    (h : applyTie o t d = .chosen n m) : d = .chosen n m := by
  unfold applyTie at h
  split at h
  · next names => cases hm : Internal.Selection.KeyOrder.least o names <;> simp [hm] at h
  · exact h

theorem applyTie_refused_iff {t : TieRule} {d : Decision K} :
    applyTie o t d = .refused ↔ d = .refused := by
  unfold applyTie
  split
  · next names => cases hm : Internal.Selection.KeyOrder.least o names <;> simp
  · exact Iff.rfl

theorem applyTie_duplicateKeys {t : TieRule} {d : Decision K} {ns : List K}
    (h : applyTie o t d = .duplicateKeys ns) : d = .duplicateKeys ns := by
  unfold applyTie at h
  split at h
  · next names => cases hm : Internal.Selection.KeyOrder.least o names <;> simp [hm] at h
  · exact h

theorem applyTie_duplicateSubjects {t : TieRule} {d : Decision K} {ss : List String}
    (h : applyTie o t d = .duplicateSubjects ss) : d = .duplicateSubjects ss := by
  unfold applyTie at h
  split at h
  · next names => cases hm : Internal.Selection.KeyOrder.least o names <;> simp [hm] at h
  · exact h

/-- A decision `tieBroken` comes from a tie, under the rule `leastName`, with the least of
the tied keys. -/
theorem applyTie_tieBroken {t : TieRule} {d : Decision K} {n : K} {names : List K}
    (hd : ∀ n ns, d ≠ .tieBroken n ns) (h : applyTie o t d = .tieBroken n names) :
    t = .leastName ∧ d = .tie names ∧ Internal.Selection.KeyOrder.least o names = some n := by
  unfold applyTie at h
  split at h
  · next ns =>
    cases hm : Internal.Selection.KeyOrder.least o ns with
    | none => simp [hm] at h
    | some k =>
      simp only [hm, Option.map_some, Option.getD_some, Decision.tieBroken.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, hm⟩
  · exact absurd h (hd _ _)

/-! ### The order of the keys -/

/-- The candidates in the order of their keys are the candidates. -/
private theorem mem_sortByKey {cs : List (Facts K)} {c : Facts K} :
    c ∈ Internal.sortByKey o cs ↔ c ∈ cs :=
  (List.mergeSort_perm cs _).mem_iff

private theorem mem_survivors_sortByKey {q : Quality.Requirement} {cs : List (Facts K)}
    {c : Facts K} :
    c ∈ survivors q (Internal.sortByKey o cs) ↔ c ∈ survivors q cs := by
  simp only [survivors, List.mem_filter, mem_sortByKey]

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

/-- Candidates with distinct keys have one order by key, whatever order they are given in. -/
private theorem sortByKey_perm {cs cs' : List (Facts K)} (hp : cs.Perm cs')
    (hn : (cs.map (·.key)).Nodup) : Internal.sortByKey o cs = Internal.sortByKey o cs' := by
  have hle : ∀ l : List (Facts K),
      (Internal.sortByKey o l).Pairwise fun a b => o.le a.key b.key = true := fun l =>
    List.pairwise_mergeSort (le := fun a b => o.le a.key b.key)
      (fun a b c hab hbc => o.trans a.key b.key c.key hab hbc)
      (fun a b => by rcases o.total a.key b.key with h | h <;> simp [h]) l
  refine List.Perm.eq_of_pairwise (fun a b ha hb hab hba => ?_) (hle cs) (hle cs')
    ((List.mergeSort_perm cs _).trans (hp.trans (List.mergeSort_perm cs' _).symm))
  exact eq_of_map_nodup hn (mem_sortByKey.1 ha) (hp.mem_iff.2 (mem_sortByKey.1 hb))
    (o.antisymm _ _ hab hba)

/-- Keys have one order, whatever order they are given in. -/
private theorem sortKeys_perm (o : KeyOrder K) {l l' : List K} (hp : l.Perm l') :
    Internal.sortKeys o l = Internal.sortKeys o l' := by
  have hle : ∀ l : List K, (Internal.sortKeys o l).Pairwise fun a b => o.le a b = true :=
    fun l => List.pairwise_mergeSort (le := o.le)
      (fun a b c hab hbc => o.trans a b c hab hbc)
      (fun a b => by rcases o.total a b with h | h <;> simp [h]) l
  exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba => o.antisymm _ _ hab hba)
    (hle l) (hle l')
    ((List.mergeSort_perm l _).trans (hp.trans (List.mergeSort_perm l' _).symm))

/-- Strings have one order, whatever order they are given in. -/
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

variable [DecidableEq K] {q : Quality.Requirement} {cs cs' : List (Facts K)}

/-- **The order of the candidates does not matter.** The record, with its lists, its steps
and its decision, is the same for every permutation of the candidates. -/
private theorem select_perm (hp : cs.Perm cs') : select o q cs = select o q cs' := by
  have hnames := hp.map (fun c : Facts K => c.key)
  unfold select
  by_cases hn : (cs.map (·.key)).Nodup
  · have hn' := hnames.nodup_iff.1 hn
    simp only [hn, hn', ↓reduceIte, sortByKey_perm hp hn]
  · have hn' : ¬ (cs'.map (·.key)).Nodup := fun h => hn (hnames.nodup_iff.2 h)
    simp only [hn, hn', ↓reduceIte, sortKeys_perm o hnames]

private theorem select_decision_of_nodup (hn : (cs.map (·.key)).Nodup) :
    (select o q cs).decision =
      applyTie o q.tie
        (decideSurvivors q.objectives (survivors q (Internal.sortByKey o cs))).2 := by
  unfold select
  split
  · rfl
  · contradiction

private theorem select_decision_of_not_nodup (hn : ¬ (cs.map (·.key)).Nodup) :
    (select o q cs).decision =
      .duplicateKeys (repeated (Internal.sortKeys o (cs.map (·.key)))) := by
  unfold select
  split
  · contradiction
  · rfl

/-- **No fallback.** A chosen key is the key of a candidate that was given, and that
candidate has no reason to be excluded. -/
private theorem select_chosen_mem {n : K} {d : Option Metric}
    (h : (select o q cs).decision = .chosen n d) :
    ∃ c ∈ cs, c.key = n ∧ exclusions q c = [] := by
  by_cases hn : (cs.map (·.key)).Nodup
  · rw [select_decision_of_nodup hn] at h
    obtain ⟨c, hc, hcn⟩ := decideSurvivors_chosen_mem (applyTie_chosen h)
    obtain ⟨hmem, he⟩ := List.mem_filter.1 (mem_survivors_sortByKey.1 hc)
    exact ⟨c, hmem, hcn, List.isEmpty_iff.1 he⟩
  · rw [select_decision_of_not_nodup hn] at h
    cases h

omit [DecidableEq K] in
/-- A candidate without a reason is not ambiguous, meets every hard constraint with a value
that is present, and the assurance model's verdict on it is `met`. -/
theorem meets_of_exclusions_nil {c : Facts K} (h : exclusions q c = []) :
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
private theorem select_chosen_meets {n : K} {d : Option Metric}
    (h : (select o q cs).decision = .chosen n d) :
    ∃ c ∈ cs, c.key = n ∧ ambiguities c = [] ∧ (∀ b ∈ q.hard, c.Meets b) ∧
      c.assurance = .met := by
  obtain ⟨c, hc, hn, he⟩ := select_chosen_mem h
  exact ⟨c, hc, hn, meets_of_exclusions_nil he⟩

/-- **A chosen candidate is best on the first objective.** Every other survivor has a value
for it, and that value is not better. Strictness and the later objectives are not stated. -/
private theorem select_chosen_best_first {n : K} {d : Option Metric} {m : Metric}
    {ms : List Metric} (hq : q.objectives = m :: ms)
    (h : (select o q cs).decision = .chosen n d) :
    ∃ c ∈ survivors q cs, c.key = n ∧
      ∀ c' ∈ survivors q cs, c' = c ∨ AtLeastAsGood m c c' := by
  by_cases hn : (cs.map (·.key)).Nodup
  · rw [select_decision_of_nodup hn] at h
    have h := applyTie_chosen h
    unfold decideSurvivors at h
    split at h
    · cases h
    · next c hs =>
      cases h
      refine ⟨c, (mem_survivors_sortByKey (o := o)).1 (hs ▸ List.mem_singleton_self c), rfl,
        fun c' hc' => .inl ?_⟩
      have hc' := (mem_survivors_sortByKey (o := o)).2 hc'
      rw [hs] at hc'
      exact List.mem_singleton.1 hc'
    · rw [hq] at h
      obtain ⟨c, hc, hcn, hbest⟩ := compareByObjectives_chosen_best_first h
      exact ⟨c, (mem_survivors_sortByKey (o := o)).1 hc, hcn,
        fun c' hc' => .inr (hbest c' (mem_survivors_sortByKey.2 hc'))⟩
  · rw [select_decision_of_not_nodup hn] at h
    cases h

/-- **A tie is broken only by a stated rule.** A decision `tieBroken` occurs only when the
requirement states the rule `leastName`. Its key is one of the tied keys and the least of
them, and each tied key is the key of a candidate that was given, without any reason to be
excluded. -/
private theorem select_tieBroken {n : K} {names : List K}
    (h : (select o q cs).decision = .tieBroken n names) :
    q.tie = .leastName ∧ n ∈ names ∧ (∀ n' ∈ names, o.le n n' = true) ∧
      ∀ n' ∈ names, ∃ c ∈ cs, c.key = n' ∧ exclusions q c = [] := by
  by_cases hn : (cs.map (·.key)).Nodup
  · rw [select_decision_of_nodup hn] at h
    obtain ⟨ht, hd, hmin⟩ := applyTie_tieBroken (decideSurvivors_ne_tieBroken _ _) h
    obtain ⟨hmem, hle⟩ := KeyOrder.least_eq_some_iff.1 hmin
    refine ⟨ht, hmem, hle, fun n' hn' => ?_⟩
    obtain ⟨c, hc, hcn⟩ := decideSurvivors_tie_mem hd n' hn'
    obtain ⟨hm, he⟩ := List.mem_filter.1 (mem_survivors_sortByKey.1 hc)
    exact ⟨c, hm, hcn, List.isEmpty_iff.1 he⟩
  · rw [select_decision_of_not_nodup hn] at h
    cases h

/-- **A tie is refused by default.** Under the rule `refuse`, which a requirement has unless
it states another, no decision is `tieBroken`. -/
private theorem select_tie_not_broken (ht : q.tie = .refuse) (n : K) (names : List K) :
    (select o q cs).decision ≠ .tieBroken n names := fun h => by
  have := (select_tieBroken h).1
  rw [ht] at this
  cases this

/-- **A chosen candidate is not tied.** No other survivor has its values on every
objective. -/
private theorem select_chosen_unique {n : K} {d : Option Metric}
    (h : (select o q cs).decision = .chosen n d) :
    ∃ c ∈ survivors q cs, c.key = n ∧
      ∀ c' ∈ survivors q cs, (∀ m ∈ q.objectives, c'.value? m = c.value? m) → c' = c := by
  by_cases hn : (cs.map (·.key)).Nodup
  · rw [select_decision_of_nodup hn] at h
    have h := applyTie_chosen h
    unfold decideSurvivors at h
    split at h
    · cases h
    · next c hs =>
      cases h
      refine ⟨c, (mem_survivors_sortByKey (o := o)).1 (hs ▸ List.mem_singleton_self c), rfl,
        fun c' hc' _ => ?_⟩
      have hc' := (mem_survivors_sortByKey (o := o)).2 hc'
      rw [hs] at hc'
      exact List.mem_singleton.1 hc'
    · obtain ⟨c, hc, hcn, hu⟩ := compareByObjectives_chosen_unique _ _ h
      exact ⟨c, (mem_survivors_sortByKey (o := o)).1 hc, hcn,
        fun c' hc' he => hu c' (mem_survivors_sortByKey.2 hc') he⟩
  · rw [select_decision_of_not_nodup hn] at h
    cases h

/-- **A tie is the decision, by default.** Under the rule `refuse`, when every survivor has a
value for every objective and the objectives leave two survivors or more, the decision is
the tie of those they leave. -/
private theorem select_tie (hn : (cs.map (·.key)).Nodup) (ht : q.tie = .refuse)
    (hv : ∀ c ∈ survivors q cs, ∀ m ∈ q.objectives, (c.value? m).isSome)
    (hk : 2 ≤ (keptBy q.objectives (survivors q (Internal.sortByKey o cs))).length) :
    (select o q cs).decision =
      .tie ((keptBy q.objectives (survivors q (Internal.sortByKey o cs))).map (·.key)) := by
  have hv' : ∀ m ∈ q.objectives, ∀ c ∈ survivors q (Internal.sortByKey o cs),
      (c.value? m).isSome :=
    fun m hm c hc => hv c (mem_survivors_sortByKey.1 hc) m hm
  rw [select_decision_of_nodup hn, ht, applyTie_refuse]
  generalize survivors q (Internal.sortByKey o cs) = s at hk hv' ⊢
  have hne : ∀ c, keptBy q.objectives s ≠ [c] := fun c hc => by
    rw [hc] at hk
    simp at hk
  unfold decideSurvivors
  split
  · rw [keptBy_nil] at hk
    exact absurd hk (by simp)
  · next c =>
    exact absurd (keptBy_singleton _ c fun m hm => hv' m hm c (List.mem_singleton_self c))
      (hne c)
  · exact compareByObjectives_tie_of_kept _ _ hv' hne

/-- **The only survivor is chosen**, without a comparison. -/
private theorem select_chosen_of_only (hn : (cs.map (·.key)).Nodup) {c : Facts K}
    (hc : c ∈ survivors q cs) (ho : ∀ c' ∈ survivors q cs, c' = c) :
    (select o q cs).decision = .chosen c.key none := by
  have hs : survivors q (Internal.sortByKey o cs) = [c] := by
    refine eq_singleton_of_nodup ?_ (mem_survivors_sortByKey.2 hc)
      fun y hy => ho y (mem_survivors_sortByKey.1 hy)
    have hnames : ((Internal.sortByKey o cs).map (·.key)).Nodup :=
      ((List.mergeSort_perm cs _).map (·.key)).nodup_iff.2 hn
    have hnd : (Internal.sortByKey o cs).Nodup :=
      List.Pairwise.of_map (S := (· ≠ ·)) (·.key)
        (fun _ _ (h : _ ≠ _) hab => h (congrArg Facts.key hab)) hnames
    exact hnd.sublist List.filter_sublist
  rw [select_decision_of_nodup hn, hs]
  exact applyTie_of_chosen _ _ _

/-- **When the selection refuses.** Exactly when the keys are distinct and no candidate
survives. -/
private theorem select_refused_iff :
    (select o q cs).decision = .refused ↔ (cs.map (·.key)).Nodup ∧ survivors q cs = [] := by
  have hnil : survivors q (Internal.sortByKey o cs) = [] ↔ survivors q cs = [] := by
    simp only [List.eq_nil_iff_forall_not_mem, mem_survivors_sortByKey]
  by_cases hn : (cs.map (·.key)).Nodup
  · rw [select_decision_of_nodup hn, applyTie_refused_iff, decideSurvivors_refused_iff, hnil]
    exact ⟨fun h => ⟨hn, h⟩, fun h => h.2⟩
  · rw [select_decision_of_not_nodup hn]
    simp [hn]

/-- **When the keys are not distinct.** The decision is `duplicateKeys`, with the keys that
occur twice or more, in their order, exactly when a key is that of two candidates. -/
private theorem select_duplicateKeys_iff {ns : List K} :
    (select o q cs).decision = .duplicateKeys ns ↔
      ¬ (cs.map (·.key)).Nodup ∧ ns = repeated (Internal.sortKeys o (cs.map (·.key))) := by
  by_cases hn : (cs.map (·.key)).Nodup
  · rw [select_decision_of_nodup hn]
    exact ⟨fun h => absurd (applyTie_duplicateKeys h) (decideSurvivors_ne_duplicateKeys _ _ _),
      fun h => absurd hn h.1⟩
  · rw [select_decision_of_not_nodup hn]
    simp [hn, eq_comm]

/-- The comparison on facts, which have no subject, never gives `duplicateSubjects`. -/
private theorem select_ne_duplicateSubjects (ss : List String) :
    (select o q cs).decision ≠ .duplicateSubjects ss := by
  by_cases hn : (cs.map (·.key)).Nodup
  · rw [select_decision_of_nodup hn]
    exact fun h => decideSurvivors_ne_duplicateSubjects _ _ _ (applyTie_duplicateSubjects h)
  · rw [select_decision_of_not_nodup hn]
    exact (fun h => nomatch h)

/-- The record keys every candidate, as many times as it was given. -/
private theorem select_considered (q : Quality.Requirement) (cs : List (Facts K)) :
    (select o q cs).considered.Perm (cs.map (·.key)) := by
  unfold select
  split
  · exact (List.mergeSort_perm cs _).map _
  · exact List.mergeSort_perm _ _

/-- For distinct keys, the record excludes exactly the candidates with a reason, each with
the reasons of the first step that excludes it. -/
private theorem select_excluded (hn : (cs.map (·.key)).Nodup) {e : K × List Exclusion} :
    e ∈ (select o q cs).excluded ↔
      ∃ c ∈ cs, e = (c.key, exclusions q c) ∧ exclusions q c ≠ [] := by
  have hx : (select o q cs).excluded =
      ((Internal.sortByKey o cs).map fun c => (c.key, exclusions q c)).filter
        fun e => !e.2.isEmpty := by
    unfold select
    split
    · rfl
    · contradiction
  simp only [hx, List.mem_filter, List.mem_map, mem_sortByKey]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, he⟩
    exact ⟨c, hc, rfl, by simpa using he⟩
  · rintro ⟨c, hc, rfl, he⟩
    exact ⟨⟨c, hc, rfl⟩, by simpa using he⟩

/-! ### The selection with the evidence judged under one profile -/

variable {p : Assurance.Profile} {ks ks' : List (Candidate K)}

omit [DecidableEq K] in
/-- The keys of the facts are the keys of the candidates. -/
private theorem facts_keys (p : Assurance.Profile) (ks : List (Candidate K)) :
    (ks.map (Candidate.facts p)).map (·.key) = ks.map (·.key) := by
  rw [List.map_map]
  rfl

/-- Unless the keys are distinct and a subject is repeated, `selectWith` is the comparison on
the verdicts that it computes. -/
private theorem selectWith_select
    (h : ¬ ((ks.map (·.key)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup)) :
    selectWith o p q ks = { select o q (ks.map (Candidate.facts p)) with profile := some p } := by
  unfold selectWith
  rw [ite_eq_right h]

/-- A decision of `selectWith` other than `duplicateSubjects` is that of the comparison. -/
private theorem selectWith_decision_select {dec : Decision K}
    (hd : (selectWith o p q ks).decision = dec) (hne : ∀ ss, dec ≠ .duplicateSubjects ss) :
    (select o q (ks.map (Candidate.facts p))).decision = dec := by
  unfold selectWith at hd
  by_cases hc : (ks.map (·.key)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup
  · rw [ite_eq_left hc] at hd
    exact absurd hd.symm (hne _)
  · rw [ite_eq_right hc] at hd
    exact hd

/-- The record states the profile that the verdicts were computed under. -/
theorem selectWith_profile (p : Assurance.Profile) (q : Quality.Requirement)
    (ks : List (Candidate K)) : (selectWith o p q ks).profile = some p := by
  unfold selectWith
  split <;> rfl

/-- `select` states no profile. -/
private theorem select_profile (q : Quality.Requirement) (cs : List (Facts K)) :
    (select o q cs).profile = none := by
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

omit [DecidableEq K] in
/-- A candidate without a reason under the profile `p` is not ambiguous, meets every hard
constraint with a value that is present, and its claims meet `p` as it is asked of the
candidate, by the verdict of `Assurance.check`. -/
theorem Candidate.meets_of_exclusions_nil {c : Candidate K}
    (h : exclusions q (c.facts p) = []) :
    ambiguities (c.facts p) = [] ∧ (∀ b ∈ q.hard, (c.facts p).Meets b) ∧
      Assurance.check c.claims (c.profile p) = .met :=
  Evidentc.Realization.meets_of_exclusions_nil h

/-- **No fallback.** A key chosen by `selectWith` is the key of a candidate that was given,
and that candidate has no reason to be excluded under the profile. -/
theorem selectWith_chosen_mem {n : K} {d : Option Metric}
    (h : (selectWith o p q ks).decision = .chosen n d) :
    ∃ c ∈ ks, c.key = n ∧ exclusions q (c.facts p) = [] := by
  have h' : (select o q (ks.map (Candidate.facts p))).decision = .chosen n d :=
    selectWith_decision_select h fun _ => (fun h => nomatch h)
  obtain ⟨f, hf, hn, he⟩ := select_chosen_mem h'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
  exact ⟨c, hc, hn, he⟩

/-- **A chosen candidate is admissible, and its claims meet the one profile.** A candidate
chosen by `selectWith` is not ambiguous, meets every hard constraint, and its own claims meet
the profile `p` as it is asked of the candidate, by the verdict of `Assurance.check`. -/
theorem selectWith_chosen_meets {n : K} {d : Option Metric}
    (h : (selectWith o p q ks).decision = .chosen n d) :
    ∃ c ∈ ks, c.key = n ∧ ambiguities (c.facts p) = [] ∧
      (∀ b ∈ q.hard, (c.facts p).Meets b) ∧
      Assurance.check c.claims (c.profile p) = .met := by
  obtain ⟨c, hc, hn, he⟩ := selectWith_chosen_mem h
  exact ⟨c, hc, hn, Candidate.meets_of_exclusions_nil he⟩

/-- **A tie is broken only by a stated rule.** A decision `tieBroken` occurs only when the
requirement states the rule `leastName`. Its key is one of the tied keys and the least of
them, and each tied key is the key of a candidate that was given, without any reason to be
excluded under the profile: not ambiguous, within every hard constraint, and with claims that
meet the profile (`Candidate.meets_of_exclusions_nil`). -/
theorem selectWith_tieBroken {n : K} {names : List K}
    (h : (selectWith o p q ks).decision = .tieBroken n names) :
    q.tie = .leastName ∧ n ∈ names ∧ (∀ n' ∈ names, o.le n n' = true) ∧
      ∀ n' ∈ names, ∃ c ∈ ks, c.key = n' ∧ exclusions q (c.facts p) = [] := by
  have h' : (select o q (ks.map (Candidate.facts p))).decision = .tieBroken n names :=
    selectWith_decision_select h fun _ => (fun h => nomatch h)
  obtain ⟨ht, hmem, hle, hall⟩ := select_tieBroken h'
  refine ⟨ht, hmem, hle, fun n' hn' => ?_⟩
  obtain ⟨f, hf, hfn, he⟩ := hall n' hn'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
  exact ⟨c, hc, hfn, he⟩

/-- **The order of the candidates does not matter.** -/
theorem selectWith_perm (hp : ks.Perm ks') : selectWith o p q ks = selectWith o p q ks' := by
  have hn := (hp.map (·.key)).nodup_iff
  have hs := (hp.map (·.subject)).nodup_iff
  unfold selectWith
  by_cases hc : (ks.map (·.key)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup
  · have hc' : (ks'.map (·.key)).Nodup ∧ ¬ (ks'.map (·.subject)).Nodup :=
      ⟨hn.1 hc.1, fun h => hc.2 (hs.2 h)⟩
    rw [ite_eq_left hc, ite_eq_left hc', sortKeys_perm o (hp.map (·.key)),
      sortNames_perm (hp.map (·.subject))]
  · have hc' : ¬ ((ks'.map (·.key)).Nodup ∧ ¬ (ks'.map (·.subject)).Nodup) :=
      fun h => hc ⟨hn.2 h.1, fun h' => h.2 (hs.1 h')⟩
    rw [ite_eq_right hc, ite_eq_right hc', select_perm (hp.map _)]

omit [DecidableEq K] in
/-- What is known of a candidate does not depend on the order of its claims
(`Assurance.check_perm`). -/
theorem Candidate.facts_claims_perm {c c' : Candidate K} (hn : c.key = c'.key)
    (hs : c.subject = c'.subject) (hv : c.values = c'.values) (hc : c.claims.Perm c'.claims) :
    c.facts p = c'.facts p := by
  unfold Candidate.facts Candidate.profile
  rw [hn, hs, hv, Assurance.check_perm hc]

/-- **The order of a candidate's claims does not matter.** Reordering the claims of each
candidate, by any `f` that keeps the key, the subject and the values of a candidate and
permutes its claims, gives the same record. -/
theorem selectWith_claims_perm (f : Candidate K → Candidate K)
    (h : ∀ c ∈ ks, (f c).key = c.key ∧ (f c).subject = c.subject ∧
      (f c).values = c.values ∧ (f c).claims.Perm c.claims) :
    selectWith o p q (ks.map f) = selectWith o p q ks := by
  have hmap : (ks.map f).map (Candidate.facts p) = ks.map (Candidate.facts p) := by
    rw [List.map_map]
    exact List.map_congr_left fun c hc =>
      Candidate.facts_claims_perm (h c hc).1 (h c hc).2.1 (h c hc).2.2.1 (h c hc).2.2.2
  have hn : (ks.map f).map (·.key) = ks.map (·.key) := by
    rw [List.map_map]
    exact List.map_congr_left fun c hc => (h c hc).1
  have hs : (ks.map f).map (·.subject) = ks.map (·.subject) := by
    rw [List.map_map]
    exact List.map_congr_left fun c hc => (h c hc).2.1
  unfold selectWith
  rw [hn, hs, hmap]

/-! ### The private theorems, for the verdicts of the assurance model -/

/-- **A tie is refused by default.** Under the rule `refuse`, which a requirement has unless
it states another, no decision of `selectWith` is `tieBroken`. -/
theorem selectWith_tie_not_broken (ht : q.tie = .refuse) (n : K) (names : List K) :
    (selectWith o p q ks).decision ≠ .tieBroken n names := fun h =>
  select_tie_not_broken (o := o) (cs := ks.map (Candidate.facts p)) ht n names
    (selectWith_decision_select h fun _ => (fun h => nomatch h))

/-- **A chosen candidate is best on the first objective.** Every other candidate without a
reason to exclude it has a value for it, and that value is not better. Strictness and the
later objectives are not stated. -/
theorem selectWith_chosen_best_first {n : K} {d : Option Metric} {m : Metric}
    {ms : List Metric} (hq : q.objectives = m :: ms)
    (h : (selectWith o p q ks).decision = .chosen n d) :
    ∃ c ∈ ks, c.key = n ∧ exclusions q (c.facts p) = [] ∧
      ∀ c' ∈ ks, exclusions q (c'.facts p) = [] →
        c'.facts p = c.facts p ∨ AtLeastAsGood m (c.facts p) (c'.facts p) := by
  have h' : (select o q (ks.map (Candidate.facts p))).decision = .chosen n d :=
    selectWith_decision_select h fun _ => (fun h => nomatch h)
  obtain ⟨f, hf, hn, hbest⟩ := select_chosen_best_first hq h'
  obtain ⟨hfm, hfe⟩ := List.mem_filter.1 hf
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hfm
  exact ⟨c, hc, hn, List.isEmpty_iff.1 hfe, fun c' hc' he' =>
    hbest _ (List.mem_filter.2 ⟨List.mem_map_of_mem hc', List.isEmpty_iff.2 he'⟩)⟩

/-- The keys are distinct whenever the decision is not `duplicateKeys`. -/
private theorem selectWith_nodup {dec : Decision K} (hd : (selectWith o p q ks).decision = dec)
    (hne : ∀ ns, dec ≠ .duplicateKeys ns) : (ks.map (·.key)).Nodup := by
  have h := select_duplicateKeys_iff (o := o) (q := q) (cs := ks.map (Candidate.facts p))
    (ns := repeated (Internal.sortKeys o (ks.map (·.key))))
  rw [facts_keys] at h
  refine Classical.byContradiction fun hn =>
    hne (repeated (Internal.sortKeys o (ks.map (·.key)))) ?_
  rw [← hd, selectWith_select fun hc => hn hc.1]
  exact h.2 ⟨hn, rfl⟩

omit [DecidableEq K] in
/-- The facts of the survivors are those of the candidates without a reason. -/
private theorem mem_survivors_facts {f : Facts K} :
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
theorem selectWith_chosen_unique {n : K} {d : Option Metric}
    (h : (selectWith o p q ks).decision = .chosen n d) :
    ∃ c ∈ ks, c.key = n ∧ exclusions q (c.facts p) = [] ∧
      ∀ c' ∈ ks, exclusions q (c'.facts p) = [] →
        (∀ m ∈ q.objectives, (c'.facts p).value? m = (c.facts p).value? m) → c' = c := by
  have h' : (select o q (ks.map (Candidate.facts p))).decision = .chosen n d :=
    selectWith_decision_select h fun _ => (fun h => nomatch h)
  obtain ⟨f, hf, hn, hu⟩ := select_chosen_unique h'
  obtain ⟨c, hc, rfl, he⟩ := mem_survivors_facts.1 hf
  refine ⟨c, hc, hn, he, fun c' hc' he' heq => ?_⟩
  have hfacts := hu _ (mem_survivors_facts.2 ⟨c', hc', rfl, he'⟩) heq
  exact eq_of_map_nodup (selectWith_nodup h fun _ => (fun h => nomatch h)) hc' hc
    (congrArg Facts.key hfacts)

/-- No candidate is in `bestCandidates` for a list in which a key is that of two
candidates. -/
theorem bestCandidates_eq_nil_of_duplicateKeys (h : ¬ (ks.map (·.key)).Nodup) :
    bestCandidates o p q ks = [] := by
  unfold bestCandidates
  rw [ite_eq_right fun hc => h hc.1]

/-- **No candidate is in `bestCandidates` for a list in which a subject is that of two
candidates**, so one claim cannot make two of them best. -/
theorem bestCandidates_eq_nil_of_duplicateSubjects (h : ¬ (ks.map (·.subject)).Nodup) :
    bestCandidates o p q ks = [] := by
  unfold bestCandidates
  rw [ite_eq_right fun hc => h hc.2]

/-- For distinct keys and subjects, `bestCandidates` is the list that the objectives leave
of the candidates without a reason to exclude them, in the order of their keys. -/
private theorem bestCandidates_of_nodup (hn : (ks.map (·.key)).Nodup)
    (hs : (ks.map (·.subject)).Nodup) :
    bestCandidates o p q ks =
      keptBy q.objectives (survivors q (Internal.sortByKey o (ks.map (Candidate.facts p)))) := by
  unfold bestCandidates
  rw [ite_eq_left ⟨hn, hs⟩]
  rfl

/-- The candidates of `bestCandidates` are candidates that were given, without a reason to
exclude them. -/
theorem mem_bestCandidates {f : Facts K} (h : f ∈ bestCandidates o p q ks) :
    ∃ c ∈ ks, c.facts p = f ∧ exclusions q (c.facts p) = [] := by
  unfold bestCandidates at h
  split at h
  · obtain ⟨hm, he⟩ := List.mem_filter.1 (mem_of_mem_keptBy _ h)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (mem_sortByKey.1 hm)
    exact ⟨c, hc, rfl, List.isEmpty_iff.1 he⟩
  · simp at h

/-- The candidates of `bestCandidates` are equal on every objective. -/
theorem bestCandidates_equal {f f' : Facts K} (h : f ∈ bestCandidates o p q ks)
    (h' : f' ∈ bestCandidates o p q ks) : ∀ m ∈ q.objectives, f.value? m = f'.value? m := by
  unfold bestCandidates at h h'
  split at h
  · rw [ite_eq_left ‹_›] at h'
    exact keptBy_equal _ h h'
  · simp at h

/-- **A tie is the decision, by default.** Under the rule `refuse`, which a requirement has
unless it states another, for distinct keys and distinct subjects: when every candidate
without a reason to exclude it has a value for every objective, and the objectives leave two
of them or more, the decision is `tie` with the keys of exactly those they leave, and no
candidate is chosen. -/
theorem selectWith_tie (hn : (ks.map (·.key)).Nodup) (hs : (ks.map (·.subject)).Nodup)
    (ht : q.tie = .refuse)
    (hv : ∀ c ∈ ks, exclusions q (c.facts p) = [] →
      ∀ m ∈ q.objectives, ((c.facts p).value? m).isSome)
    (hk : 2 ≤ (bestCandidates o p q ks).length) :
    (selectWith o p q ks).decision = .tie ((bestCandidates o p q ks).map (·.key)) := by
  rw [bestCandidates_of_nodup hn hs] at hk ⊢
  rw [selectWith_select fun hc => hc.2 hs]
  exact select_tie (o := o) (cs := ks.map (Candidate.facts p)) (by rw [facts_keys]; exact hn) ht
    (fun f hf m hm => by
      obtain ⟨c, hc, rfl, he⟩ := mem_survivors_facts.1 hf
      exact hv c hc he m hm) hk

/-- **The only candidate without a reason is chosen**, for distinct keys and distinct
subjects, without a comparison, whatever the tie rule. -/
theorem selectWith_chosen_of_only (hn : (ks.map (·.key)).Nodup)
    (hs : (ks.map (·.subject)).Nodup) {c : Candidate K} (hc : c ∈ ks)
    (he : exclusions q (c.facts p) = [])
    (ho : ∀ c' ∈ ks, c' ≠ c → exclusions q (c'.facts p) ≠ []) :
    (selectWith o p q ks).decision = .chosen c.key none := by
  rw [selectWith_select fun hc => hc.2 hs]
  exact select_chosen_of_only (o := o) (cs := ks.map (Candidate.facts p))
    (by rw [facts_keys]; exact hn)
    (mem_survivors_facts.2 ⟨c, hc, rfl, he⟩) fun f hf => by
      obtain ⟨c', hc', rfl, he'⟩ := mem_survivors_facts.1 hf
      rw [Classical.byContradiction fun hne => ho c' hc' hne he']

/-- **When the selection refuses.** Exactly when the keys are distinct, the subjects are
distinct, and every candidate has a reason to exclude it. -/
theorem selectWith_refused_iff :
    (selectWith o p q ks).decision = .refused ↔
      (ks.map (·.key)).Nodup ∧ (ks.map (·.subject)).Nodup ∧
        ∀ c ∈ ks, exclusions q (c.facts p) ≠ [] := by
  by_cases hc : (ks.map (·.key)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup
  · unfold selectWith
    rw [ite_eq_left hc]
    exact ⟨(fun h => nomatch h), fun h => absurd h.2.1 hc.2⟩
  · have h := select_refused_iff (o := o) (q := q) (cs := ks.map (Candidate.facts p))
    rw [facts_keys] at h
    rw [selectWith_select hc]
    refine h.trans
      ⟨fun ⟨hn, hsv⟩ => ⟨hn, Classical.byContradiction fun hs => hc ⟨hn, hs⟩, ?_⟩,
        fun ⟨hn, _, hall⟩ => ⟨hn, ?_⟩⟩
    · simp only [survivors, List.filter_eq_nil_iff, List.mem_map, List.isEmpty_iff] at hsv
      exact fun c hc => hsv _ ⟨c, hc, rfl⟩
    · simp only [survivors, List.filter_eq_nil_iff, List.mem_map, List.isEmpty_iff]
      rintro _ ⟨c, hc, rfl⟩
      exact hall c hc

/-- **When the keys are not distinct.** The decision is `duplicateKeys`, with the keys that
occur twice or more, in their order, exactly when a key is that of two candidates. -/
theorem selectWith_duplicateKeys_iff {ns : List K} :
    (selectWith o p q ks).decision = .duplicateKeys ns ↔
      ¬ (ks.map (·.key)).Nodup ∧ ns = repeated (Internal.sortKeys o (ks.map (·.key))) := by
  by_cases hc : (ks.map (·.key)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup
  · unfold selectWith
    rw [ite_eq_left hc]
    exact ⟨(fun h => nomatch h), fun h => absurd hc.1 h.1⟩
  · have h :=
      select_duplicateKeys_iff (o := o) (q := q) (cs := ks.map (Candidate.facts p)) (ns := ns)
    rw [facts_keys] at h
    rw [selectWith_select hc]
    exact h

/-- **When a subject is that of two candidates.** For distinct keys, the decision is
`duplicateSubjects`, with the subjects that occur twice or more, in their order, exactly when
a subject is that of two candidates. Such candidates could hold one claim about that subject,
and it would count for each of them, so nothing is evaluated. -/
theorem selectWith_duplicateSubjects_iff {ss : List String} :
    (selectWith o p q ks).decision = .duplicateSubjects ss ↔
      (ks.map (·.key)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup ∧
        ss = repeated (sortNames (ks.map (·.subject))) := by
  by_cases hc : (ks.map (·.key)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup
  · unfold selectWith
    rw [ite_eq_left hc]
    simp only [Decision.duplicateSubjects.injEq]
    exact ⟨fun h => ⟨hc.1, hc.2, h.symm⟩, fun h => h.2.2.symm⟩
  · rw [selectWith_select hc]
    exact ⟨fun h => absurd h (select_ne_duplicateSubjects ss),
      fun h => absurd ⟨h.1, h.2.1⟩ hc⟩

/-- The record keys every candidate, as many times as it was given. -/
theorem selectWith_considered (p : Assurance.Profile) (q : Quality.Requirement)
    (ks : List (Candidate K)) : (selectWith o p q ks).considered.Perm (ks.map (·.key)) := by
  by_cases hc : (ks.map (·.key)).Nodup ∧ ¬ (ks.map (·.subject)).Nodup
  · unfold selectWith
    rw [ite_eq_left hc]
    exact List.mergeSort_perm _ _
  · have h := select_considered (o := o) q (ks.map (Candidate.facts p))
    rw [facts_keys] at h
    rw [selectWith_select hc]
    exact h

/-- For distinct keys and distinct subjects, the record excludes exactly the candidates with
a reason, each with the reasons of the first step that excludes it. -/
theorem selectWith_excluded (hn : (ks.map (·.key)).Nodup) (hs : (ks.map (·.subject)).Nodup)
    {e : K × List Exclusion} :
    e ∈ (selectWith o p q ks).excluded ↔
      ∃ c ∈ ks, e = (c.key, exclusions q (c.facts p)) ∧ exclusions q (c.facts p) ≠ [] := by
  rw [selectWith_select fun hc => hc.2 hs]
  have h := select_excluded (o := o) (q := q) (cs := ks.map (Candidate.facts p))
    (by rw [facts_keys]; exact hn) (e := e)
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨f, hf, he, hne⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    exact ⟨c, hc, he, hne⟩
  · rintro ⟨c, hc, he, hne⟩
    exact ⟨_, List.mem_map_of_mem hc, he, hne⟩

/-! ### What the evidence of a candidate is about -/

omit [DecidableEq K] in
/-- A candidate whose claims do not meet the profile as it is asked of the candidate, by the
verdict of `Assurance.check`, has a reason to exclude it. The reason is that of the first
step that excludes it, so it is the verdict's only when the candidate is not ambiguous and
within the hard constraints. -/
theorem Candidate.excluded_of_unmet {c : Candidate K}
    (h : Assurance.check c.claims (c.profile p) ≠ .met) : exclusions q (c.facts p) ≠ [] :=
  fun he => h (Candidate.meets_of_exclusions_nil he).2.2

omit [DecidableEq K] in
/-- **A claim about another subject does not count for a candidate.** When the profile has a
requirement that states no subject, and no claim of the candidate with the id of that
requirement is about the candidate's own subject, the candidate has a reason to exclude it.
The claims may be about any other subject, that of another candidate among them, or about
none. -/
theorem Candidate.excluded_of_no_claim_about {c : Candidate K} {r : Assurance.Requirement}
    (hr : r ∈ p) (hs : r.subject = none)
    (h : ∀ k ∈ c.claims, k.id = r.claim → k.subject ≠ some c.subject) :
    exclusions q (c.facts p) ≠ [] :=
  Candidate.excluded_of_unmet fun hmet =>
    Assurance.Requirement.not_satisfied_of_no_claim_about
      (r := Selection.retarget c.subject r) (s := c.subject)
      (by rw [Selection.retarget_of_none _ hs])
      (by rw [(Selection.retarget_same c.subject r).1]; exact h)
      (Assurance.check_met_iff.1 hmet _ (List.mem_map_of_mem hr))

/-- **A candidate with a reason to exclude it is never selected**, whatever the other
candidates are: its key is not chosen, and is not the key that a tie rule chose. -/
theorem selectWith_excluded_not_chosen {c : Candidate K} (hc : c ∈ ks)
    (he : exclusions q (c.facts p) ≠ []) :
    (∀ d, (selectWith o p q ks).decision ≠ .chosen c.key d) ∧
      ∀ names, (selectWith o p q ks).decision ≠ .tieBroken c.key names := by
  have same : ∀ c' ∈ ks, c'.key = c.key → exclusions q (c'.facts p) = [] →
      (ks.map (·.key)).Nodup → False := fun c' hc' hname he' hn =>
    he (eq_of_map_nodup hn hc' hc hname ▸ he')
  constructor
  · intro d h
    obtain ⟨c', hc', hname, he'⟩ := selectWith_chosen_mem h
    exact same c' hc' hname he' (selectWith_nodup h fun _ => (fun h => nomatch h))
  · intro names h
    have h' : (select o q (ks.map (Candidate.facts p))).decision = .tieBroken c.key names :=
      selectWith_decision_select h fun _ => (fun h => nomatch h)
    obtain ⟨_, hmem, _, hall⟩ := select_tieBroken h'
    obtain ⟨f, hf, hname, he'⟩ := hall _ hmem
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hf
    exact same c' hc' hname he' (selectWith_nodup h fun _ => (fun h => nomatch h))

/-- **A candidate whose claims are about another subject is never selected**, whatever the
other candidates are, under a profile with a requirement that states no subject: its key is
not chosen, and is not the key that a tie rule chose. -/
theorem selectWith_other_subject_not_chosen {c : Candidate K} (hc : c ∈ ks)
    {r : Assurance.Requirement} (hr : r ∈ p) (hs : r.subject = none)
    (h : ∀ k ∈ c.claims, k.id = r.claim → k.subject ≠ some c.subject) :
    (∀ d, (selectWith o p q ks).decision ≠ .chosen c.key d) ∧
      ∀ names, (selectWith o p q ks).decision ≠ .tieBroken c.key names :=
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
theorem selectWith_chosen_supported {n : K} {d : Option Metric}
    (h : (selectWith o p q ks).decision = .chosen n d) :
    ∃ c ∈ ks, c.key = n ∧ ∀ r ∈ p, ∃ k ∈ c.claims,
      (Selection.retarget c.subject r).Supports k ∧ r.required ≤ k.status ∧ k.carried = [] ∧
      ((r.subject = none ∧ k.subject = some c.subject) ∨
        ∃ s, r.subject = some s ∧ k.subject = some s) := by
  obtain ⟨c, hc, hn, _, _, hmet⟩ := selectWith_chosen_meets h
  refine ⟨c, hc, hn, fun r hr => ?_⟩
  obtain ⟨⟨k, hk, hsup, ⟨hlevel, hcarried⟩, _⟩, _⟩ :=
    Assurance.check_met_iff.1 hmet _ (List.mem_map_of_mem hr)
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
structure Selection.Admitted (K : Type) (p : Assurance.Profile) (q : Quality.Requirement) where
  candidate : Candidate K
  /-- The check under `p` and `q` gives no reason to exclude the candidate. -/
  admitted : exclusions q (candidate.facts p) = []

/-- The candidates of `ks` that pass the check under `p` and `q`, in the order given, when the
keys and the subjects of `ks` are distinct; none otherwise, in exactly the cases that
`selectWith` refuses with `duplicateKeys` or `duplicateSubjects`: candidates with one subject
could hold one claim about it, and it would count for each of them. -/
def admitted (p : Assurance.Profile) (q : Quality.Requirement) (ks : List (Candidate K)) :
    List (Selection.Admitted K p q) :=
  if (ks.map (·.key)).Nodup ∧ (ks.map (·.subject)).Nodup then
    ks.filterMap fun c => if h : exclusions q (c.facts p) = [] then some ⟨c, h⟩ else none
  else []

omit [DecidableEq K] in
/-- An admitted candidate is not ambiguous, meets every hard constraint with a value that is
present, and its own claims meet the profile as it is asked of the candidate, by the verdict
of `Assurance.check`. -/
theorem Selection.Admitted.meets (a : Selection.Admitted K p q) :
    ambiguities (a.candidate.facts p) = [] ∧ (∀ b ∈ q.hard, (a.candidate.facts p).Meets b) ∧
      Assurance.check a.candidate.claims (a.candidate.profile p) = .met :=
  Candidate.meets_of_exclusions_nil a.admitted

/-- No candidate is admitted from a list in which a key is that of two candidates. -/
theorem admitted_eq_nil_of_duplicateKeys (h : ¬ (ks.map (·.key)).Nodup) :
    admitted p q ks = [] := by
  unfold admitted
  rw [ite_eq_right fun hc => h hc.1]

/-- **No candidate is admitted from a list in which a subject is that of two candidates**, so
a strategy over the admitted candidates cannot let one claim count for two of them. -/
theorem admitted_eq_nil_of_duplicateSubjects (h : ¬ (ks.map (·.subject)).Nodup) :
    admitted p q ks = [] := by
  unfold admitted
  rw [ite_eq_right fun hc => h hc.2]

/-- For distinct keys and subjects, the admitted candidates of `ks` are exactly the admitted
candidates that are in `ks`. -/
theorem mem_admitted (hn : (ks.map (·.key)).Nodup) (hs : (ks.map (·.subject)).Nodup)
    {a : Selection.Admitted K p q} : a ∈ admitted p q ks ↔ a.candidate ∈ ks := by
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

/-- For distinct keys and subjects, a candidate is that of an admitted candidate exactly when
it is in `ks` and has no reason to exclude it. -/
theorem exists_mem_admitted_iff (hn : (ks.map (·.key)).Nodup)
    (hs : (ks.map (·.subject)).Nodup) {c : Candidate K} :
    (∃ a ∈ admitted p q ks, a.candidate = c) ↔
      c ∈ ks ∧ exclusions q (c.facts p) = [] := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(mem_admitted hn hs).1 ha, a.admitted⟩
  · rintro ⟨hc, he⟩
    exact ⟨⟨c, he⟩, (mem_admitted hn hs).2 hc, rfl⟩

/-- The subjects are distinct whenever the keys are and the decision is not
`duplicateSubjects`. -/
private theorem selectWith_subjects_nodup {dec : Decision K}
    (hd : (selectWith o p q ks).decision = dec) (hne : ∀ ss, dec ≠ .duplicateSubjects ss)
    (hn : (ks.map (·.key)).Nodup) : (ks.map (·.subject)).Nodup :=
  Classical.byContradiction fun hs =>
    hne _ (hd ▸ selectWith_duplicateSubjects_iff.2 ⟨hn, hs, rfl⟩)

/-- The candidate that `selectWith` chooses is one of the admitted candidates. -/
theorem selectWith_chosen_admitted {n : K} {d : Option Metric}
    (h : (selectWith o p q ks).decision = .chosen n d) :
    ∃ a ∈ admitted p q ks, a.candidate.key = n := by
  obtain ⟨c, hc, hn, he⟩ := selectWith_chosen_mem h
  have hnd := selectWith_nodup h fun _ => (fun h => nomatch h)
  have hsd := selectWith_subjects_nodup h (fun _ => (fun h => nomatch h)) hnd
  exact ⟨⟨c, he⟩, (mem_admitted hnd hsd).2 hc, hn⟩

/-- Each key of a broken tie is the key of an admitted candidate, as is the key that the
rule chose. -/
theorem selectWith_tieBroken_admitted {n : K} {names : List K}
    (h : (selectWith o p q ks).decision = .tieBroken n names) :
    ∀ n' ∈ names, ∃ a ∈ admitted p q ks, a.candidate.key = n' := fun n' hn' => by
  obtain ⟨c, hc, hname, he⟩ := (selectWith_tieBroken h).2.2.2 n' hn'
  have hnd := selectWith_nodup h fun _ => (fun h => nomatch h)
  have hsd := selectWith_subjects_nodup h (fun _ => (fun h => nomatch h)) hnd
  exact ⟨⟨c, he⟩, (mem_admitted hnd hsd).2 hc, hname⟩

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

def direct : Candidate String :=
  { key := "direct", subject := code "direct",
    values := [(maxError, 0), (divisions, 1), (inputBits, 29)],
    claims := [provenAbout (code "direct") "realizes"] }

def split : Candidate String :=
  { key := "split", subject := code "split",
    values := [(maxError, 0), (divisions, 3), (inputBits, 32)],
    claims := [provenAbout (code "split") "realizes"] }

def fixed : Candidate String :=
  { key := "fixed", subject := code "fixed",
    values := [(maxError, 2), (divisions, 0), (inputBits, 16)],
    claims := [provenAbout (code "fixed") "realizes"] }

/-- What `realizesProven` asks of the candidate with the name `name`, as an exclusion states
it when it fails. -/
def asked (name : String) : Assurance.Requirement :=
  { claim := "realizes", required := .proven, subject := some (code name) }

/-- `fixed` without its count of divisions. -/
def fixedUncounted : Candidate String := { fixed with values := [(maxError, 2), (inputBits, 16)] }

/-- `split` with evidence from tests only. -/
def splitTested : Candidate String :=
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
#guard selectWith .string realizesProven accuracyFirst [direct, split, fixed] ==
  { profile := some realizesProven, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := maxError, best := 0, kept := ["direct", "split"] },
      { metric := divisions, best := 1, kept := ["direct"] }],
    decision := .chosen "direct" (some divisions) }

-- Fewest divisions first, with an error of at most 2.
#guard selectWith .string realizesProven fewestDivisionsFirst [direct, split, fixed] ==
  { profile := some realizesProven, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := divisions, best := 0, kept := ["fixed"] }],
    decision := .chosen "fixed" (some divisions) }

-- The order of the candidates does not decide, and does not change the record
-- (`select_perm` is the theorem).
#guard selectWith .string realizesProven accuracyFirst [fixed, split, direct] ==
  selectWith .string realizesProven accuracyFirst [direct, split, fixed]
#guard selectWith .string realizesProven fewestDivisionsFirst [split, fixed, direct] ==
  selectWith .string realizesProven fewestDivisionsFirst [direct, split, fixed]

-- The error alone does not separate `direct` and `split`. No rule is stated: no candidate.
#guard selectWith .string realizesProven accuracyOnly [direct, split, fixed] ==
  { profile := some realizesProven, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := maxError, best := 0, kept := ["direct", "split"] }],
    decision := .tie ["direct", "split"] }
#guard selectWith .string realizesProven accuracyOnly [split, fixed, direct] ==
  selectWith .string realizesProven accuracyOnly [direct, split, fixed]

-- The same tie under a stated rule: the least name, with the names that were tied.
#guard selectWith .string realizesProven { accuracyOnly with tie := .leastName }
    [split, fixed, direct] ==
  { profile := some realizesProven, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := maxError, best := 0, kept := ["direct", "split"] }],
    decision := .tieBroken "direct" ["direct", "split"] }

-- A stated rule changes nothing where the objectives separate the candidates.
#guard selectWith .string realizesProven { accuracyFirst with tie := .leastName }
    [direct, split, fixed] ==
  selectWith .string realizesProven accuracyFirst [direct, split, fixed]

-- An objective that occurs twice separates nothing the second time: still a tie.
#guard selectWith .string realizesProven { accuracyOnly with objectives := [maxError, maxError] }
    [direct, split, fixed] ==
  { profile := some realizesProven, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := maxError, best := 0, kept := ["direct", "split"] },
      { metric := maxError, best := 0, kept := ["direct", "split"] }],
    decision := .tie ["direct", "split"] }

-- A hard constraint that occurs twice excludes as it does once, with a reason for each.
#guard (selectWith .string realizesProven
    { exactOnly with hard := exactOnly.hard ++ exactOnly.hard }
    [direct, split, fixed]).decision ==
    (selectWith .string realizesProven exactOnly [direct, split, fixed]).decision

-- A survivor without a value for a consulted objective. The rule for ties does not decide it.
#guard (selectWith .string realizesProven fewestDivisionsFirst
    [direct, split, fixedUncounted]).decision ==
  .undetermined ["direct", "fixed", "split"] divisions
#guard (selectWith .string realizesProven { fewestDivisionsFirst with tie := .leastName }
    [direct, split, fixedUncounted]).decision ==
  .undetermined ["direct", "fixed", "split"] divisions

-- Where more is better, the largest value is the best, and a bound is a lower bound.
#guard selectWith .string realizesProven widestFirst [direct, split, fixed] ==
  { profile := some realizesProven, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [{ metric := inputBits, best := 32, kept := ["split"] }],
    decision := .chosen "split" (some inputBits) }
#guard selectWith .string realizesProven atLeast30Bits [direct, split, fixed] ==
  { profile := some realizesProven, considered := ["direct", "fixed", "split"],
    excluded := [("direct", [.violates { metric := inputBits, limit := 30 } 29]),
      ("fixed", [.violates { metric := inputBits, limit := 30 } 16])],
    comparison := [], decision := .chosen "split" none }

-- A hard constraint excludes with the actual value, and the others are still compared.
#guard selectWith .string realizesProven exactOnly [direct, split, fixed] ==
  { profile := some realizesProven, considered := ["direct", "fixed", "split"],
    excluded := [("fixed", [.violates { metric := maxError, limit := 0 } 2])],
    comparison := [{ metric := divisions, best := 1, kept := ["direct"] }],
    decision := .chosen "direct" (some divisions) }

-- A candidate without a value for a bounded metric is excluded, not passed.
#guard selectWith .string realizesProven exactOnly
    [{ direct with values := [(divisions, 1)] }, split] ==
  { profile := some realizesProven, considered := ["direct", "split"],
    excluded := [("direct", [.missing maxError])],
    comparison := [], decision := .chosen "split" none }

-- Every candidate excluded: refused. `fixed` is excluded at step 1 and `split` at step 2,
-- by the verdict of the assurance model on a claim that is tested where proven is required.
#guard selectWith .string realizesProven exactOnly [fixed, splitTested] ==
  { profile := some realizesProven, considered := ["fixed", "split"],
    excluded := [("fixed", [.violates { metric := maxError, limit := 0 } 2]),
      ("split", [.unmetAssurance [asked "split"]])],
    comparison := [], decision := .refused }

-- No claim at all: the assurance model's verdict is unmet, and the candidate is excluded.
#guard selectWith .string realizesProven accuracyFirst [{ direct with claims := [] }, split] ==
  { profile := some realizesProven, considered := ["direct", "split"],
    excluded := [("direct", [.unmetAssurance [asked "direct"]])],
    comparison := [], decision := .chosen "split" none }

-- Why `select` is private: its verdicts are the caller's word. A hand-written `met` for
-- a candidate with no claim at all is chosen by `select`, and the record states no profile.
-- Outside this module the call does not elaborate (`Evidentc.Realization.SelectControls`).
#guard select .string accuracyFirst
    [{ key := "direct", values := direct.values, assurance := .met }] ==
  { profile := none, considered := ["direct"], excluded := [], comparison := [],
    decision := .chosen "direct" none }

-- The same candidate through `selectWith`, with no claim and a profile that requires one,
-- is refused, and the record states the profile.
#guard selectWith .string realizesProven accuracyFirst [{ direct with claims := [] }] ==
  { profile := some realizesProven, considered := ["direct"],
    excluded := [("direct", [.unmetAssurance [asked "direct"]])],
    comparison := [], decision := .refused }

-- An empty profile requires nothing, and the record says that nothing was required.
#guard selectWith .string [] accuracyFirst [{ direct with claims := [] }] ==
  { profile := some [], considered := ["direct"], excluded := [], comparison := [],
    decision := .chosen "direct" none }

-- For `select`, a verdict `unmet` that states no failing requirement excludes as well: only
-- `met` passes. `Assurance.check` never returns it, so no call of `selectWith` gives it.
#guard select .string accuracyFirst [{ direct.facts realizesProven with assurance := .unmet [] },
    split.facts realizesProven] ==
  { profile := none, considered := ["direct", "split"],
    excluded := [("direct", [.unmetAssurance []])],
    comparison := [], decision := .chosen "split" none }

-- Limits of the tie rule, stated. With no objective and the rule `leastName`, the choice is
-- by the name alone, and the record says that a tie was broken.
#guard selectWith .string realizesProven { hard := [], objectives := [], tie := .leastName }
    [split, fixed, direct] ==
  { profile := some realizesProven, considered := ["direct", "fixed", "split"], excluded := [],
    comparison := [], decision := .tieBroken "direct" ["direct", "fixed", "split"] }

-- A single survivor is chosen without any comparison, also when it has no value for an
-- objective: `fixedUncounted` has no count of divisions.
#guard selectWith .string realizesProven fewestDivisionsFirst [fixedUncounted] ==
  { profile := some realizesProven, considered := ["fixed"], excluded := [], comparison := [],
    decision := .chosen "fixed" none }

-- Two candidates with one name: nothing is evaluated or compared, whatever their values,
-- in every order.
#guard selectWith .string realizesProven accuracyFirst
    [direct, { split with key := "direct" }, fixed] ==
  { profile := some realizesProven, considered := ["direct", "direct", "fixed"], excluded := [],
    comparison := [], decision := .duplicateKeys ["direct"] }
#guard selectWith .string realizesProven accuracyFirst
    [fixed, { split with key := "direct" }, direct] ==
  selectWith .string realizesProven accuracyFirst [direct, { split with key := "direct" }, fixed]

/-- `direct` with two entries for the error, in the order given. -/
def twoErrors (first second : Nat) : Candidate String :=
  { direct with values := [(maxError, first), (maxError, second), (divisions, 1)] }

-- A metric listed twice excludes the candidate, in either order of its entries: the first
-- entry would pass the bound in one order and violate it in the other.
#guard selectWith .string realizesProven exactOnly [twoErrors 0 9, split] ==
  { profile := some realizesProven, considered := ["direct", "split"],
    excluded := [("direct", [.ambiguousValue maxError])],
    comparison := [], decision := .chosen "split" none }
#guard selectWith .string realizesProven exactOnly [twoErrors 9 0, split] ==
  selectWith .string realizesProven exactOnly [twoErrors 0 9, split]

/-- `direct` with two claims of one id, in the order given. -/
def twoClaims (first second : Assurance.Status) : Candidate String :=
  { direct with claims := [{ provenAbout (code "direct") "realizes" with status := first },
      { provenAbout (code "direct") "realizes" with status := second }] }

-- Two claims with one id: the assurance model reads both and the weaker decides, in either
-- order (`selectWith_claims_perm` is the theorem).
#guard selectWith .string realizesProven accuracyFirst [twoClaims .proven .tested, split] ==
  { profile := some realizesProven, considered := ["direct", "split"],
    excluded := [("direct", [.unmetAssurance [asked "direct"]])],
    comparison := [], decision := .chosen "split" none }
#guard selectWith .string realizesProven accuracyFirst [twoClaims .tested .proven, split] ==
  selectWith .string realizesProven accuracyFirst [twoClaims .proven .tested, split]

-- Two claims with one id that both meet the requirement do not exclude the candidate.
#guard (selectWith .string realizesProven accuracyFirst
    [twoClaims .proven .proven, split]).decision ==
  .chosen "direct" (some divisions)

end Example

end Evidentc.Realization
