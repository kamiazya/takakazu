# Preregistration (DRAFT): trial 6, the own requirements of a candidate stated by property theorems

Status: **DRAFT, not registered.** It is registered only after the maintainer has seen it (see
[Needs the maintainer](#needs-the-maintainer)). The order is fixed now:

1. The statements, docstrings and rules below are fixed in this draft before E′ is written.
2. E′ is written on the research branch.
3. **Amendment 0** fixes every «PENDING» row from E′ and confirms that the five proofs are
   feasible under the proof-style rule. It is committed with the registration.
4. Only then is any trial code written, or any build of the trial made.

A «PENDING» item that Amendment 0 does not fix makes every row that depends on it
**Incomplete**. Later edits are only appended
under Amendments, each dated and marked "before results" or "after results".

## Why this trial

Trials 4 and 5 judged S **refuted as registered**. S is the change of `Candidate.profile` to
`c.own ++ p.map (retarget c.subject)`, in draft #828, the kind-5b change of
`realization-selection/select` of draft #853. Both verdicts stay as recorded, every one.

In trial 5, L6 was caught for P3 only, through `Candidate.excluded_of_no_own_claim_about` and the
negation theorem N6-P3. L6 for P4 and P8, L7 for P4 and L8 for P3(c) did not build and were not
caught. For each of those pairs, the error set holds no theorem that is false under the mutation
and about the property the prediction names. Those outcomes are class B.

The cause is in the theorem set (analysis, section 2). No library theorem states that own
requirements are asked **as written** and **before** the profile, except `Candidate.profile_eq`,
which restates the definition and is excluded. This trial tests one question: do theorems that
state those properties, added to `Select.lean` at a research commit E′ (whose parent is #828's head),
catch each registered mutation by **outcome A**? Outcome A
means a theorem whose statement is false under the mutation, and shown false by a proof.

**What a holding verdict would show, and what it would not.** The five theorems were written
against the three known mutations. A holding verdict would show these things:

- the five theorems are provable at E′;
- each is false under the registered mutants by a proved counterexample;
- each is not a restatement of the definition;
- the instruments work.

It would **not** show that the five theorems cover every property of #853's scope sentence. The
held-out mutants K1 and K2 are registered to measure that. They are descriptive (see Needs the
maintainer).

This trial decides nothing about approval. It re-reads no verdict of trials 1 to 5. A holding
verdict here is a result of trial 6 only, about the head E′.

## Needs the maintainer

Decide these before this file is registered:

1. **Whether to adopt E′ later.** E′ is a commit on the research branch
   `claude/select-own-properties`, with parent `eb2b02f`. **#828's head is not changed** by this
   trial, and its reviews stay bound to `eb2b02f`. The consequences arise **only if the maintainer
   later adopts E′ into #828**:
   - five public theorem names enter `Evidentc.Realization`;
   - #828's `Select.lean` blob moves from `eef01c020130` to E′'s blob;
   - the unit 5 (`Offer`, `Feasible`) mapping to later heads must be redone by a later trial;
   - #828 needs a new review of its new head.

   Adoption must carry E′'s `Select.lean` blob **unchanged**, which the blob table pins. If it
   does not, trial 6 does not map to the head to be placed, and a further trial is due. #853's
   file need not change, because its scope sentence reads no theorem names; its paragraph "What
   this needs" would be updated once E′ exists. #853 returned the case to the maintainer as "a
   question of the evaluation criteria". This trial proposes a different path: add theorems to
   the product so that a trial can hold.
2. **Held-out mutants K1 and K2:** descriptive (the default here) or critical, decided in
   Amendment 0.
3. **Who commits on the research branch:** the main session commits E′ and the trial code there
   (see [Resources](#resources)).

The trial runs on the research branch with a Draft pull request. **Nothing is merged before the
maintainer's review**: not E′, not the research branch, not #828, not #853, and not the trial.

## Where the trial lives

`research/selection-own-properties-trial-6/`, on the branch «PENDING: name» with a draft pull
request «PENDING». The name says the trial number, so it is not confused with the directories of
trials 4 (`realization-offer-trial/`) and 5 (`realization-offer-trial-2/`).

## Exact objects

| Object | Value |
| --- | --- |
| main | «PENDING (Amendment 0): full SHA of `origin/main` on the day of registration» |
| E (trial 5's head of #828, unchanged by this trial) | `eb2b02f8156515ef665b7b2bde70d38dd0d526eb`; `Select.lean` blob `eef01c020130270207bcb00c6cea703484f4af9f`, `SelectControls.lean` blob `1feca24f7ec2e26beabf265ed1c664eec2dbad0e` |
| E′ | a commit on the research branch `claude/select-own-properties`, parent `eb2b02f`, with only the changes (i) to (iii) below; «PENDING (Amendment 0): full SHA». The branch is kept on the remote, unrewritten and not deleted, for as long as the record relies on it (Policy:83); tags cannot be pushed from the trial environment, so no tag is used |
| Lean | `leanprover/lean4:v4.36.0`, no mathlib, path packages only, `LEAN_NUM_THREADS=1` |

**Blob table (fixed in Amendment 0, checked by `check.sh`).** These rows are kept from trial 5's
blob table at main and E:

- `Select.lean`;
- `SelectControls.lean`;
- `Offer.lean` and `OfferExamples.lean`, for the import check only.

To them it adds the column E′. The expected values are these:

- `SelectControls.lean` at E′ is `1feca24f7ec2…`, equal to E;
- `Select.lean` at E′ is «PENDING (Amendment 0)»;
- every other row of the table is equal at E and E′.

**R1 (kept from trial 5, re-pinned).** The blobs of trial 5's R1 list must be equal at the
registered main, at E and at E′: `Plan.lean`, `Examples.lean`, `Negative.lean`,
`Evidentc/Backend/Count.lean`, `std/Evident/Computation/Quality.lean`,
`std/Evident/Computation/Realization.lean`, `std/Evident/Verification/Assurance.lean`,
`lake-manifest.json`, `std/lake-manifest.json`, `tests/library/check.sh` and
`scripts/check-axioms.py`. At E they have trial 5's values. If the registered main differs from
`357c838` in any of them, Amendment 0 records the new values.

`lean-toolchain` must be `v4.36.0` at main, E and E′. R1 is not checked at trial 5's heads H2, H3 or M51: there
it served the unit 5 mapping, which is out of scope here. This is not a loosening of S's rows.

**Integrity row: E′ is still on the remote branch (verdict row, read-only).** At run time,
`check.sh` reads the remote branch's commit:

```sh
git ls-remote origin refs/heads/claude/select-own-properties
```

Then it checks `git merge-base --is-ancestor <E′> <that commit>`. E′ must be that commit or an
ancestor of it. A missing branch, a failed `ls-remote`, or an E′ that is not an ancestor makes
**every row that rests on E′ Incomplete**. This check stands in for a tag, which cannot be pushed
from the trial environment.

### What E′ may change relative to E (fixed now)

Only these four things.

**(i) The five theorems.** They are inserted directly after `Candidate.excluded_of_no_own_claim_about`
in `Evidentc/Realization/Select.lean`. They lie in the section that has `variable {q}` (Sel-E:1093)
and `variable {p} {ks ks'}` (Sel-E:1342) in scope. Statements and docstrings are byte for byte as
below. The proofs are free under the proof-style rule.

```lean
/-- **An own requirement unsatisfied as written excludes the candidate**, whatever the profile.
It does not need the requirement to state a subject; it subsumes
`Candidate.excluded_of_no_own_claim_about`, which is kept as it is. -/
theorem Candidate.excluded_of_own_unsatisfied {c : Candidate} {r : Assurance.Requirement}
    (hr : r ∈ c.own) (h : ¬ Assurance.Requirement.Satisfied c.claims r) :
    exclusions q (c.facts p) ≠ []

/-- **Own requirements satisfied as written, and `p` satisfied as asked, give `met`.** -/
theorem Candidate.assurance_met_of_satisfied {c : Candidate}
    (hown : ∀ r ∈ c.own, Assurance.Requirement.Satisfied c.claims r)
    (hp : ∀ r ∈ p, Assurance.Requirement.Satisfied c.claims (Selection.retarget c.subject r)) :
    (c.facts p).assurance = .met

/-- **The unmet own requirements come first, as written.** -/
theorem Candidate.unmet_own_first {c : Candidate} {f : List Assurance.Requirement}
    (h : (c.facts p).assurance = .unmet f) : Assurance.failing c.claims c.own <+: f

/-- **The unmet requirements of `p`, as asked, come last, in the order of `p`.** -/
theorem Candidate.unmet_profile_last {c : Candidate} {f : List Assurance.Requirement}
    (h : (c.facts p).assurance = .unmet f) :
    Assurance.failing c.claims (p.map (Selection.retarget c.subject)) <:+ f

/-- **A candidate without a reason to exclude it meets its own requirements.** -/
theorem Candidate.own_met_of_exclusions_nil {c : Candidate}
    (h : exclusions q (c.facts p) = []) : Assurance.check c.claims c.own = .met
```

**(ii) The module docstring.** The bullet of "Relative to the fourth version"
(Sel-E:412-413) is replaced, byte for byte, by:

```
* new: `Candidate.profile_of_own_nil`, `Candidate.facts_of_own_nil`,
  `Candidate.excluded_of_no_own_claim_about`, and the statements of what the own requirements
  do: `Candidate.excluded_of_own_unsatisfied`, `Candidate.assurance_met_of_satisfied`,
  `Candidate.unmet_own_first`, `Candidate.unmet_profile_last` and
  `Candidate.own_met_of_exclusions_nil`.
```

**(iii) The axiom shard.** `tests/library/axioms/Evidentc.Realization.Select.txt` gets five lines,
regenerated by the repository's own tool.

**(iv) Nothing else.** In particular, `Candidate.excluded_of_no_own_claim_about` is not re-proved
through T3x (finding of the review). No other declaration, proof or docstring changes.

**Proof-style rule (fixed now).** The reason for the rule is P1b′, which allows no auxiliary
constants and no equation lemma. `unfold`, `rw` or `simp` with a definition can create an equation
lemma (`eq_1`, `eq_def`) of `Candidate.profile` or `Candidate.facts`, and an anonymous-constructor
pattern in term mode creates a `match_` constant.

- **Reaching the body.** The body of `Candidate.facts` and of `Candidate.profile` is reached
  **only** by `show` or `change` with the unfolded term written out. There is no `unfold`, `rw`,
  `simp` or `delta` on either definition.
- **Allowed tactics:** `intro`, `intros`, `have`, `obtain`, `rcases` on hypotheses, `cases`
  (preferably `cases h : e` on a `Verdict` or `List` value), `by_cases`, `split` (only on
  `if-then-else`; on a `match` it can realize a `match_k.splitter` constant, so use `cases h : e`
  instead), `exact`, `refine`, `apply`, `constructor`, `show`, `change`, `rw`, and
  `simp only` with an explicit list of lemmas, none of which is an equation of `Candidate.facts`
  or `Candidate.profile`. This holds **as long as P1b′ stays satisfied**.
- **Forbidden:** term-mode `match`, and anonymous-constructor lambdas in term mode (for example
  `fun ⟨a, b⟩ => …`), which create `match_` constants (`obtain` and `rcases` in tactic mode are
  allowed); `decide`, `native_decide` and `omega`; `simp` without `only`.

The proofs also use none of the following:

- `Candidate.profile_eq`, `Candidate.profile_of_own_nil` or `Candidate.facts_of_own_nil`;
- `Candidate.facts_claims_perm`, `Candidate.excluded_of_no_own_claim_about` or
  `Candidate.excluded_of_no_claim_about`;
- `selectWith_chosen_supported`;
- another of the five.

**Feasibility, and a violation of the rule.** Amendment 0 confirms, before registration, that the
five proofs at E′ elaborate under this rule, and that tool E at E and at E′ reports exactly the
five theorems as differing.

- **Labelled in the record.** The elaboration of E′ and P1b′ are both labelled "checked before
  registration (feasibility)". The run checks them again.
- **Committed with Amendment 0.** Tool E's output at E and at E′, and the list of realized or
  generated constant patterns that tool E printed. Among them, any `eq_<n>`, `eq_def`, `match_<k>`,
  `….splitter`, `_proof_<n>` or `_auxLemma` names, at E and at E′, so that the feasibility
  result can be read.
- **Bounded.** The feasibility work builds E′ and runs tool E, and nothing else. Amendment 0
  states that, before registration:
  - **no mutant of E′** (L6, L7, L8, K1, K2) was built;
  - **no negation, selectivity or `StmtEq` theorem**, and no other trial code, was elaborated.

If E′ breaks the rule, or the feasibility check shows another constant, **E′ is rewritten before
Amendment 0, never after**.

**Expected hunks.** `expected/hunks-E-E′.diff` is the byte-exact `git diff E E′` with trial 5's
diff options. It must consist exactly of three hunks:

- the insertion of (i);
- the bullet of (ii);
- the five lines of (iii).

Its text is taken from E′ by Amendment 0. Amendment 0 also states the result of checking its
statement and docstring lines byte for byte against (i) and (ii) above. If that check fails,
E′ is rewritten before Amendment 0, never after.

## The statements Stmt_j, fixed now

The elaborated type of each theorem has the section variables first, in their order of
declaration and only if used (`q`, from Sel-E:1093, then `p`, from Sel-E:1342), followed by the
theorem's own binders. With `F : Assurance.Profile → Candidate → Selection.Facts`:

```lean
def Stmt3x (F : Assurance.Profile → Candidate → Selection.Facts) : Prop :=
  ∀ {q : Quality.Requirement} {p : Assurance.Profile} {c : Candidate} {r : Assurance.Requirement},
    r ∈ c.own → ¬ Assurance.Requirement.Satisfied c.claims r → exclusions q (F p c) ≠ []
def Stmt3m (F : Assurance.Profile → Candidate → Selection.Facts) : Prop :=
  ∀ {p : Assurance.Profile} {c : Candidate},
    (∀ r ∈ c.own, Assurance.Requirement.Satisfied c.claims r) →
    (∀ r ∈ p, Assurance.Requirement.Satisfied c.claims (Selection.retarget c.subject r)) →
    (F p c).assurance = .met
def Stmt4a (F : Assurance.Profile → Candidate → Selection.Facts) : Prop :=
  ∀ {p : Assurance.Profile} {c : Candidate} {f : List Assurance.Requirement},
    (F p c).assurance = .unmet f → Assurance.failing c.claims c.own <+: f
def Stmt4b (F : Assurance.Profile → Candidate → Selection.Facts) : Prop :=
  ∀ {p : Assurance.Profile} {c : Candidate} {f : List Assurance.Requirement},
    (F p c).assurance = .unmet f →
    Assurance.failing c.claims (p.map (Selection.retarget c.subject)) <:+ f
def Stmt8 (F : Assurance.Profile → Candidate → Selection.Facts) : Prop :=
  ∀ {q : Quality.Requirement} {p : Assurance.Profile} {c : Candidate},
    exclusions q (F p c) = [] → Assurance.check c.claims c.own = .met
```

**Identity check IS (instrument, Lean meta code in the trial package).** For each j:

1. take `(← getConstInfo T_j).type`;
2. take `Stmt_j (fun p c => Candidate.facts p c)`, unfold `Stmt_j` with `deltaExpand` restricted to
   that one constant, then `headBeta` at every application of the abstracted `F` (`Expr.headBeta`
   via `Expr.replace`), then `instantiateMVars`;
3. require `Expr.eqv` of 1 and 2.

Binder types, the order of the binders and binder information (implicit or explicit) must agree.
Binder **names** are not compared: `Expr.eqv` ignores them, and the theorems name hypotheses
(`hr`, `h`, `hown`, `hp`) that the `→` of `Stmt_j` leaves anonymous. Binder info is compared
separately with `Expr.binderInfo` at each `forallE`, in order. The walk goes down both types in
lockstep, including the binders nested in hypotheses (`∀ r ∈ …`), and does not stop at the first
non-`forallE`.

Negative controls of IS, which must be rejected:

- `Stmt4a'`, which is `Stmt4a` with `<:+` in place of `<+:`, against T4a;
- `Stmt3x` with `{p}` before `{q}`, against T3x;
- `Stmt8` with `(q : …)` explicit, against T8.

The wrapper is trial 5's `factsVia prof p c := { name := c.name, values := c.values, assurance :=
Assurance.check c.claims (prof p c) }` (T5S.lean:36-38). By the text of `Candidate.facts`
(Sel-E:528-529), `factsVia profileMk` is what `c.facts p` becomes under the mutation of
`Candidate.profile` to `profileMk`'s body. Trial 5's B1 (`factsVia (fun p c => c.profile p) = c.facts`,
by `rfl`) ties it to the product for all inputs.

## Mutations (text replacements of the body line of `Candidate.profile` at E′)

Each mutation replaces `  c.own ++ p.map (retarget c.subject)`, which must occur once. It is
applied in a scratch worktree of E′ and never committed, by a trial copy of trial 4's
`tools/mutate.py`.

| # | Replacement | Earlier name | Status |
| --- | --- | --- | --- |
| L6 | `  p.map (retarget c.subject)` | M6, L6 | critical |
| L7 | `  p.map (retarget c.subject) ++ c.own` | M7, L7 | critical |
| L8 | `  c.own.map (retarget c.subject) ++ p.map (retarget c.subject)` | M8, L8 | critical |
| K1 | `  c.own.reverse ++ p.map (retarget c.subject)` | new, held out | descriptive (maintainer may make critical) |
| K2 | `  (c.own.filter (·.subject.isSome)) ++ p.map (retarget c.subject)` | new, held out | descriptive (maintainer may make critical) |

The wrappers are `profileM6`, `profileM7` and `profileM8`, reused from trial 5 (T5S.lean:41-51),
and `profileK1`, `profileK2` and `profileX1`, new with the bodies above. X1 is
`c.own ++ (p.map (retarget c.subject)).reverse`, used for selectivity only, never as a library
mutation. Each wrapper passes trial 5's text identity check of its body against the replacement,
with the two leading spaces removed. That check is a verdict row.

**The mutated definition itself elaborates (verdict row; a failure makes that mutation's pairs
Incomplete).** In each mutant build, ES attributes no error to `Selection.Candidate.profile`
itself. K2's `(·.subject.isSome)` is the most at risk. A mutated definition that does not elaborate
would give a degenerate error set while the wrapper negations still elaborate.

**The diff of `mutate.py` (registered now).** The trial copy adds K1 and K2, with the same
`PROFILE` text as M6 to M8, and relabels the commit of L6 to L8 as `E′`:

```diff
-    "M6": ("C1", "Evidentc/Realization/Select.lean", PROFILE,
+    "M6": ("E′", "Evidentc/Realization/Select.lean", PROFILE,
 (likewise for M7 and M8)
+    "K1": ("E′", "Evidentc/Realization/Select.lean", PROFILE,
+           PROFILE.replace("  c.own ++ p.map (retarget c.subject)",
+                           "  c.own.reverse ++ p.map (retarget c.subject)"),
+           "descriptive: T4a"),
+    "K2": ("E′", "Evidentc/Realization/Select.lean", PROFILE,
+           PROFILE.replace("  c.own ++ p.map (retarget c.subject)",
+                           "  (c.own.filter (·.subject.isSome)) ++ p.map (retarget c.subject)"),
+           "descriptive: T3x, T8, T4a"),
```

No other line changes. The copied must-fail texts of M6 to M8 (trial 4's, for example "P3, P4,
P8, P13" for M6) are only printed, and **this trial ignores them**, as trial 5's D5 did. The pairs
each mutation serves are those of this file's table of critical pairs. Its self-test: each of M6, M7, M8, K1 and K2 applies once to a copy of E′'s
`Select.lean` and leaves every other line byte-equal.

## Cases (all reused from trial 4's `OfferTrial/S.lean` and trial 5's `T5S.lean`, unchanged, plus two new)

- **P3(a):** `x3 [r3] [k3split]`, `p0`, `QA`.
- **P3(b):** `x3 [r3] [k3own]`.
- **P3(c) "about":** `x3 [r3c] [k3cAbout]`.
- **P3(c) "bare":** `x3 [r3c] [k3cBare]` (S.lean:225-273).
- **P4:** `x3 [r4] cs` with `p = pAB`, where `cs` is chosen by the flags `mr ma mb`.
  - Case `fff` is `x3 [r4] []`.
  - The 7 unmet cases are `ftt`, `tft`, `ttf`, `fft`, `ftf`, `tff` and `fff` (S.lean:277-317).
- **P8.a, P8.b and P8.c:** the P3(b), P3(c) "about" and P3(a) candidates with `p0` and `QA`
  (T5S.lean:163-165).
- **New, K1:** `x3 [r4, r3] []` with `p0`. Both own requirements are unmet.
- **New, T4a under L8:** `x3 [r3c] [k3cAbout]` with `pAB`.

## Predictions

Kinds of evidence as in trials 4 and 5. (C) marks a critical prediction.

### At E′, without mutation (part (b), restated from trial 5 in full)

- **P1′ (C).** Tool E at main and at E′ on `Select` and `SelectControls`, with trial 5's classifier
  unchanged (T5-pre:213-239). `expected/P1.txt` is trial 5's nine entries and these five, one per
  line, relative to `Evidentc.Realization`:
  - `Candidate.excluded_of_own_unsatisfied`
  - `Candidate.assurance_met_of_satisfied`
  - `Candidate.unmet_own_first`
  - `Candidate.unmet_profile_last`
  - `Candidate.own_met_of_exclusions_nil`

  Falsified if a differing constant is not listed or generated, or if an entry does not differ.
- **P1b′ (C), checked before registration (feasibility), and again in run 1.** Tool E at E and
  at E′: the differing constants are **exactly** the five theorems
  (added). There is no exception for auxiliary constants, and no equation lemma; the proof-style
  rule is why none is expected. The text check is that `git -C <top> diff E E′` equals
  `expected/hunks-E-E′.diff` byte for byte. Falsified otherwise.
- **P2, P3, P4, P5, P7, P8, P10, P40, P41(i) (C).** Trial 5's predictions, with the same inputs,
  expected values and falsifiers, at E′.
  - P10 becomes the following. The library builds, and `tests/library/check.sh` passes. The shard
    of `Select` lists main's 99 theorems, E's four and these five (108); that of `SelectControls`
    lists its 37. Each theorem depends on at most `propext`, `Classical.choice` and `Quot.sound`.
    `Select` and `SelectControls` import neither `Plan`, `Offer` nor `Feasible`.
- **P50 (C).** Each of the five theorems is instantiated, as a trial theorem, by these instances:
  - `T3x` at P3(b), with `r := r3`, and at P3(c) "about", with `r := r3c`;
  - `T3m` at P3(a) and P3(c) "bare";
  - `T4a` and `T4b` at each of the **7** unmet P4 cases, each with its `f` as the guard of that
    case states;
  - `T8` at P8.c, from the guard's `exclusions = []`.

  That is 2 + 2 + 7 + 7 + 1 = 19 instances. Falsified if one does not elaborate.
- **Trial 5's part (b) controls, kept (C):**
  - tool E's self-test;
  - the classifier's self-test (i) to (v);
  - the blob table and R1;
  - the identity check of every wrapper;
  - B1 (by `rfl`) and B2 (the reasons recorded equal `exclusions q (c.facts p)`, and `refused`
    exactly when they are not empty, on every case of P3, P4 and P8 and on the two new cases,
    with twins);
  - D0, D0-P8, D6, D7, D8, D6-P8 and D8-P8 elaborate;
  - W6, W7, W8, W6-P8 and W8-P8 are caught;
  - the guard twins are caught;
  - the extra axiom is flagged.

  As in trial 5, **a failing B2 guard refutes S**, and makes the W controls and every negation
  theorem Incomplete.

### The critical pairs

Each pair is caught or not caught, separately.

| Pair | Theorem(s), each must meet conditions 1–5 | Negation theorem: statement | Inputs |
| --- | --- | --- | --- |
| L6, P3 | T3x | N6-P3x : `¬ Stmt3x (factsVia profileM6)` | `q := QA`, `p := p0`, `c := x3 [r3] [k3own]`, `r := r3` |
| L6, P4 | T4a | N6-P4 : `¬ Stmt4a (factsVia profileM6)` | `p := pAB`, `c := x3 [r4] []`, `f := [rA', rB]` |
| L6, P8 | T8 | N6-P8 : `¬ Stmt8 (factsVia profileM6)` | `q := QA`, `p := p0`, `c := x3 [r3] [k3own]` |
| L7, P4 | T4a **and** T4b | N7-P4a : `¬ Stmt4a (factsVia profileM7)`; N7-P4b : `¬ Stmt4b (factsVia profileM7)` | both `p := pAB`, `c := x3 [r4] []`, `f := [rA', rB, r4]` |
| L8, P3(c) | T3x **and** T3m | N8-P3c-about : `¬ Stmt3x (factsVia profileM8)`; N8-P3c-bare : `¬ Stmt3m (factsVia profileM8)` | about: `q := QA`, `p := p0`, `c := x3 [r3c] [k3cAbout]`, `r := r3c`; bare: `p := p0`, `c := x3 [r3c] [k3cBare]` |
| L8, P8 | T8 | N8-P8 : `¬ Stmt8 (factsVia profileM8)` | `q := QA`, `p := p0`, `c := x3 [r3c] [k3cAbout]` |

Each negation is proved by applying the hypothesis to its inputs and evaluating both sides of the
resulting proposition with `simp`/`decide` on the closed terms. The proof style is free, since
these theorems are not part of E′.

**For L6, P3, the only path is T3x.** The pair is caught only if T3x meets conditions 1 to 5.
Trial 5's path (`excluded_of_no_own_claim_about` in L6's error set, with N6-P3) is run and
recorded **in addition, never alone**. It cannot make the pair caught.

**Prediction for each pair:** the mutant library does not build, each theorem named is in the
error set, and each negation theorem elaborates. The expected outcome is A. L8/P8 is new here
(trial 5 had W8-P8 only). It is critical, which makes the verdict stricter.

### Expected class of each new theorem under each mutation (descriptive)

Classes: F, the statement is false under the mutation, shown by a negation theorem; B, the
statement is true and its proof may break (then it is in the error set, and counts nothing);
"—", the statement is true and its proof is expected to elaborate.

| Theorem | L6 | L7 | L8 | K1 | K2 |
| --- | --- | --- | --- | --- | --- |
| T3x | F | B | F | B or — | F (P3(c) "about") |
| T3m | B | B | F | B or — | B or — |
| T4a | F | F | F (case "T4a under L8") | F (case K1) | F (case "T4a under L8" with `profileK2`) |
| T4b | B | F | B | B or — | B or — |
| T8 | F | B | F | B or — | F (P8.b) |

T4a is false under **every** registered mutation, so its failure alone could be read as a
restatement. The selectivity theorem Sel-T4a (under X1) and its negative control are what rule
that out. N8-T4a (`¬ Stmt4a (factsVia profileM8)` at the case "T4a under L8") is proved and
recorded. It counts for no pair, because L8 does not serve P4.

Expected B outcomes of older theorems (recorded, counting nothing):

- `excluded_of_no_claim_about` and `selectWith_chosen_supported` under L6, L7 and L8;
- `excluded_of_no_own_claim_about` under L7 and L8;
- `facts_claims_perm` if it appears.

Expected F outcome, counting nothing: `Candidate.profile_eq` under each mutation.

### Held-out mutations K1, K2 (descriptive unless the maintainer decides otherwise)

| Mutation | Prediction | Negation theorems |
| --- | --- | --- |
| K1 | the library does not build; T4a is in the error set | NK1-T4a : `¬ Stmt4a (factsVia profileK1)` at `p := p0`, `c := x3 [r4, r3] []`, `f := [r3, r4]` |
| K2 | the library does not build; T3x, T8 and T4a are in the error set | NK2-T3x at P3(c) "about"; NK2-T8 at P8.b; NK2-T4a at `p := pAB`, `c := x3 [r3c] [k3cAbout]` |

Each held-out pair is judged by the same conditions 1 to 5 and reported as caught or not caught.
A held-out pair that is not caught is recorded in the record's boundaries as a property of the
scope sentence that the five theorems do not state. While K1 and K2 are descriptive, they change
no verdict.

### Selectivity theorems and their negative control (C)

A selectivity theorem states that T_j's property **holds** for a profile whose value differs from
the product's:

| Theorem | Statement | Value differs |
| --- | --- | --- |
| Sel-T3x | `Stmt3x (factsVia profileM7)` | `profileM7 pAB (x3 [r4] []) ≠ (x3 [r4] []).profile pAB` |
| Sel-T3m | `Stmt3m (factsVia profileM6)` and `Stmt3m (factsVia profileM7)` | as for profileM6 at `p0`, `x3 [r3] []`; profileM7 as above |
| Sel-T4a | `Stmt4a (factsVia profileX1)` | `profileX1 pAB (x3 [r4] []) ≠ (x3 [r4] []).profile pAB` |
| Sel-T4b | `Stmt4b (factsVia profileM6)` | profileM6 as above |
| Sel-T8 | `Stmt8 (factsVia profileM7)` | profileM7 as above |

**Negative control of selectivity.** Let
`StmtEq F := ∀ p c, (F p c).assurance = Assurance.check c.claims (c.own ++ p.map (Selection.retarget c.subject))`,
the facts-level restatement of the definition. These must elaborate:

- `StmtEq (fun p c => c.facts p)` (by `rfl`);
- `¬ StmtEq (factsVia profileX1)`, `¬ StmtEq (factsVia profileM6)` and
  `¬ StmtEq (factsVia profileM7)`, each at `p := pAB`, `c := x3 [r4] []`.

This shows that a restatement could not pass the selectivity condition with these profiles. If
one of them does not elaborate, condition 5 fails for **every** pair, and every pair is **not
caught**. This is the stricter outcome, as in trial 5's Amendment 1 item 3. It is the only outcome
of a failing negative control, here and in the counting rule.

**A review item that no check decides.** Each T_j states the property that its prediction names.
The independent reviewer confirms it explicitly, theorem by theorem.

## The counting rule (strict; it relaxes nothing of trial 5)

A pair (Lk, Pj) is **caught** only if **all** of these hold:

1. The library at E′ with Lk does not build. If it builds, the pair is judged as registered: it is
   caught only if a guard or theorem of Pj fails when the trial runs against that library.
2. Each theorem that the pair's row names is in Lk's error set. The error set is attributed by the
   corrected tool ES (below) and quoted with its statement and first error.
3. Each negation theorem of the row elaborates, and depends on at most `propext`,
   `Classical.choice` and `Quot.sound`.
4. The identity check IS passes for each theorem named, and the wrapper's identity check passes.
5. The selectivity theorem of each theorem named elaborates, with its "value differs" proof, and
   the negative control of selectivity passes. If the negative control fails, the outcome is
   **not caught**, never Incomplete.

Further rules:

- **The overriding rule (trial 5, unchanged):** a theorem that stays true under the mutation does
  not catch, even if a prediction names it.
- **Build failure is class B**, never a catch. `Candidate.profile_eq` never counts.
- **Per prediction:** where a row names two theorems, both must meet conditions 2 to 5.
- If condition 2, 3 or 5 fails, the pair is **not caught**. This is stricter than Incomplete, as in
  trial 5's Amendment 2, item 2.
- If condition 4 fails, or an instrument self-test fails (tool E, the classifier, ES, IS), the
  pair is **Incomplete**. An Incomplete pair never makes S hold.
- **DP is descriptive** (see Instruments): it never makes a pair caught. A theorem proved through a
  lemma that fails is elaborated with `sorryAx`, is absent from the error set, and so already
  fails condition 2.
- W controls count **in addition to** the pairs, never in place of them.

## Instruments

**ES: `errset.py`, corrected (the diff is registered now, applied in the trial copy of the tool;
trial 4's file is not edited).** Old rule: an error at line L is attributed to the nearest line at
or above L that starts a declaration. New rule:

1. A declaration's span starts at its doc comment. That is the line of the `/--` that opens the
   comment ending on the line directly above the declaration, or the line of an attribute `@[`
   directly above it. Otherwise it starts at the declaration's keyword line.
2. An error at line L is attributed to the declaration with the largest span start ≤ L.

Expected self-test output. ES is run on the L6 section of trial 5's run-2 log
(`results/5dfdbac+worktree.log`, its L6 build log). It must print exactly these four names, one per
line, sorted:

```
Evidentc.Realization.Candidate.excluded_of_no_claim_about
Evidentc.Realization.Candidate.excluded_of_no_own_claim_about
Evidentc.Realization.Candidate.profile_eq
Evidentc.Realization.selectWith_chosen_supported
```

In particular, the error at `Select.lean:1403:0` goes to `Candidate.profile_eq`, not to
`Selection.retarget_same` (T5-res:58-69). A different output makes ES unfit, and its pairs
Incomplete.

**DP (descriptive).** DP runs at E′ in the trial package. For each T_j:

1. collect `(← getConstInfo T_j).value!.getUsedConstants`;
2. traverse transitively through theorems declared in `Evidentc/Realization/Select.lean` (not
   through definitions);
3. report every reached constant whose own proof contains `Candidate.profile` as a constant in its
   proof term.

T_j satisfies the proof-style rule when the only such constant is T_j itself. Negative control: a
scratch copy of T4a proved by `rw [Candidate.profile_eq]` must be reported. DP's result is
recorded and enters no verdict, since condition 2 covers its purpose.

**Tool E, the classifier, `twins.py`, `shards.py`, `imports.py` and `modules.py`:** reused
unchanged. `mutate.py` is a trial copy, with the diff registered under Mutations.

## Verdict, fixed in advance

- **S (trial 6) holds** only if both parts hold.
  - **(a)** Every critical pair is caught.
  - **(b)** P1′, P1b′, P2, P3, P4, P5, P7, P8, P10, P40, P41(i) and P50 hold at E′. In addition:
    - the blob table and R1 hold;
    - tool E's, the classifier's, ES's and IS's self-tests and negative controls pass;
    - every wrapper's identity check passes;
    - B1 elaborates and B2 holds;
    - D0 to D8-P8 elaborate;
    - W6, W7, W8, W6-P8 and W8-P8 are caught;
    - the selectivity theorems and their negative control elaborate;
    - the guard twins are caught;
    - the extra axiom is flagged.
- **Refuted as registered** if any part of (a) or (b) is falsified as worded, or a control serving
  it is not caught.
- **Incomplete** for rows whose method is not met, as stated above. S is then incomplete unless a
  critical part is refuted.
- K1, K2, DP, rule-F-style F2 results, the expected classes and N8-T4a are descriptive.
- A narrower reading formed after a result is labelled post hoc and does not replace a verdict.

## Reuse, with commit and scope

| Reused | From | Scope here |
| --- | --- | --- |
| Tool E (`oracle/stmtdiff/`), with trial 5's corrected self-test expectation | trial 4 `5511130`; trial 5 `92b53fd` (`expected/stmtdiff_selftest.diff`) | P1′, P1b′. Its self-test reruns first |
| Classifier (`tools/classify.py`, `expected/P1-generated.txt`) and its rules | trial 5 `92b53fd` | P1′, with `P1.txt` extended by the five entries |
| `tools/twins.py`, `shards.py`, `imports.py`, `modules.py` | trial 4, as used by trial 5 (D5) | instruments, unchanged |
| `tools/mutate.py` | trial 4 | a trial copy with the registered diff (K1, K2, commit label) |
| `tools/errset.py` | trial 4 | a trial copy with the correction above (ES) |
| `OfferTrial/Base.lean`, `Twins.lean`, `Fixture.lean`, `S.lean` | trial 4, checked unchanged since `d495026` | the cases and the guards of P2 to P9 |
| `T5S.lean`: `factsVia`, `profileM6/7/8`, B1, B2, W and D controls, N6-P3, `OwnFirstAsWritten`, `OwnMet` | trial 5 `92b53fd` | wrappers, part (b), and the recorded N6-P3 path |
| `check.sh` and `run.sh` structure, cache handling, `TRIAL_TMPDIR` (trial 5 D1), `git -C <top>` diffs (trial 5 D3, fixed before the run here) | trial 5 `92b53fd` | harness |

No result of trials 4 or 5 enters a verdict here.

## Resources

- **One Lean build at a time** on the machine, with `LEAN_NUM_THREADS=1`.
- **Disk.** Copies go under `TRIAL_TMPDIR` (trial 5 D1). The run stops before each build if free
  disk is under **350 MB**; trial 5 stayed at 382 MB or more.
- **Who commits.** The trial code, `expected/` and this file's amendments are committed before
  run 1. Trial 5's run 1 could not run from a clean tree (its D2), so this is fixed now.
  - The main session commits E′ and the trial code on the research branch
    `claude/select-own-properties`. A session that runs the trial but may not commit hands its
    files to the main session.
  - Run 1 is started from that commit, with `git status --porcelain` empty.
  - Nothing is pushed to #828's branch.
- **The registered run** is run 1, from the committed trial commit. Any later run is
  supplementary, and a post hoc fix changes no verdict.

## Out of scope

- The verdicts of trials 1 to 5, which are unchanged.
- Approval of #853 (kind 5b, the maintainer's decision), and whether E′ is placed.
- Unit 5 (`realization-offer/select`: `Offer`, `Feasible`), M1 to M5, and the unit 5 mapping to
  heads built on E′. `Select`'s blob changes, so that mapping must be redone by a later trial.
- #829, #834, #848, #851 and their combinations.
- An independent specification of `selectWith` (option 2 of the analysis), and oracle grids
  (option 3).
- Any change to the policy, the evaluator, or a counting rule of an earlier trial.

## Changes after review

These changes answer the independent review of the first draft (`review-trial6.md`, 15
findings). None of them loosens a rule.

1. Trial 5's part (b) is restored in full: the blob table, R1 re-pinned, B1, B2 (a failing B2
   refutes), D0 to D8-P8, the classifier's self-test, and the wrapper identity check as a verdict
   row. R1 at H2, H3 and M51 is dropped, with the reason that it served only the unit 5 mapping.
2. L6/P3 is caught only through T3x meeting every condition. N6-P3 is recorded in addition, never
   alone.
3. A section [Needs the maintainer](#needs-the-maintainer) is added. Nothing merges before the
   maintainer's review.
4. The module docstring bullet is allowed, with its exact text; nothing else may change.
5. These are written out: the five `Stmt_j` with exact binder order, every negation and
   selectivity statement with inputs, the ES rule and its expected self-test output, DP's
   algorithm, `P1.txt`, the P50 instances, and the allowed hunks. The byte-exact hunk file goes in
   Amendment 0, from E′, before any trial code.
6. Held-out mutations H1 and H2 (renamed K1 and K2 after the re-review) are added, with predictions, as descriptive unless the maintainer
   makes them critical.
7. A negative control for selectivity (`StmtEq`) is added.
8. DP is made descriptive, with a defined algorithm and a negative control. Its list covers every
   constant that fails under some mutation.
9. P1b′ is kept strict: no auxiliary constants. A proof-style rule makes that achievable.
10. P50 counts 7 unmet P4 cases, 19 instances in all.
11. The expected class of each new theorem under each mutation is given, including T4a under L8,
    and why Sel-T4a matters.
12. Naming, who commits, and the disk threshold are fixed.
13. Finding 15: T3x's docstring states that it subsumes the older theorem, which is not re-proved.

14. **Re-review.**
    - (R1) The identity check compares binder types, binder order and binder info, not binder
      names. An IS negative control on explicitness is added.
    - (R2) A failing selectivity negative control has one outcome, not caught, in both places.
    - (R3) The body of `Candidate.profile` and `Candidate.facts` is reached only by `show` or
      `change`. Anonymous-constructor lambdas in term mode are forbidden. The allowed tactics are
      widened as long as P1b′ holds. Feasibility is confirmed in Amendment 0 before registration,
      and a violation means E′ is rewritten before Amendment 0.
    - (R4) E′ is a commit on the research branch `claude/select-own-properties` with parent
      `eb2b02f`. #828's head is unchanged. The branch is kept on the remote, unrewritten and not
      deleted. Item 1 of
      Needs the maintainer is conditional on adoption with the `Select.lean` blob unchanged.
      Item 3 is that the main session commits.
    - Smaller points:
      - the `mutate.py` diff is registered;
      - the held-out mutants are renamed K1 and K2, so as not to clash with trial 5's head H2;
      - the blob table says "every other row of the table";
      - a verdict row checks that each mutated definition itself elaborates.
15. **Re-review 2.**
    - (F1) No tag is used anywhere. The branch is kept on the remote, unrewritten and not deleted.
      An integrity row checks at run time, with `git ls-remote` and `git merge-base
      --is-ancestor`, that E′ is the remote branch's commit or an ancestor of it. A mismatch makes
      every row that rests on E′ Incomplete.
    - (F2) The record must state what was observed before registration:
      - Amendment 0 states that no mutant of E′ was built, and that no negation, selectivity,
        `StmtEq` or other trial theorem was elaborated, before registration.
      - The elaboration of E′ and P1b′ are labelled "checked before registration (feasibility)".
      - Tool E's output at E and at E′, with the generated-constant patterns it printed, is
        committed with Amendment 0.
    - The proof style now prefers `cases h : e` over `split`, and allows `split` only on
      `if-then-else`.
    - The must-fail texts that `mutate.py` copies for M6 to M8 are ignored.
    - IS walks both types in lockstep, through nested binders.

## Amendments

### Amendment 0 («PENDING date», with the registration, before any trial code)

To fix:

- the registered main and R1 values;
- E′ (on `claude/select-own-properties`, parent `eb2b02f`, kept on the remote, unrewritten) and its
  `Select.lean` blob;
- the feasibility of the five proofs under the proof-style rule. Tool E at E and E′ must show
  exactly the five, labelled "checked before registration (feasibility)". Tool E's output and its
  generated-constant patterns are committed here;
- the statement that no mutant of E′ (L6, L7, L8, K1, K2) was built, and no negation, selectivity
  or `StmtEq` theorem or other trial code was elaborated, before registration;
- `expected/hunks-E-E′.diff`, with the result of its byte check against (i) and (ii);
- the branch and the draft pull request;
- the maintainer's decisions on items 1 to 3 of Needs the maintainer.
