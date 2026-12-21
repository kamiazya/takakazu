# Preregistration (DRAFT): trial 6, the own requirements of a candidate stated by property theorems

Status: **DRAFT, not registered.** It is registered only after the maintainer has seen it (see
[Needs the maintainer](#needs-the-maintainer)). The order is fixed now:

1. The statements, docstrings and rules below are fixed in this draft before E′ is written.
2. E′ is written on the research branch.
3. **Amendment 0** fixes every «PENDING» row from E′, confirms that the five proofs are
   feasible under the proof-style rule, and confirms that the two definitions of the
   specification `profileSpec` elaborate. It is committed with the registration.
4. Only then is any trial code written, or any build of the trial made, **except
   `OfferTrial/T6Spec.lean`, elaborated as definitions only** before registration (see
   [Feasibility](#what-e-may-change-relative-to-e-fixed-now) and Amendment 0).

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

**The maintainer's conditions.** The maintainer approved registering and running trial 6 on
these conditions, which this file follows:

- the refutations of trials 4 and 5 are kept;
- no criterion is loosened;
- a mutation that makes a statement false is told apart from one that only breaks a proof;
- the theorems are designed as a **correspondence between an independent specification and the
  implementation**;
- the trial is preregistered, reviewed independently, run, and its results reviewed again.

The fourth condition is met by a specification `profileSpec`, written in the trial directory from
the documented words of `Candidate.profile` (see [The specification](#the-specification-profilespec-fixed-now)).
The five theorems are each shown to hold for the facts built from `profileSpec` (soundness), and a
trial theorem COR states that `Candidate.profile` equals `profileSpec` at E′. COR is recorded
apart from the pairs and makes no pair caught.

**What a holding verdict would show, and what it would not.** The five theorems were written
against the three known mutations. A holding verdict would show these things:

- the five theorems are provable at E′;
- each holds for the independent specification `profileSpec` (soundness rows);
- `Candidate.profile` at E′ equals `profileSpec` on every input (COR);
- each is false under the registered mutants by a proved counterexample;
- each is not a restatement of the definition;
- the instruments work.

It would **not** show that the five theorems cover every property of #853's scope sentence, nor
that they together determine `Candidate.profile`: they do not (see
[What the five do not state](#what-the-five-do-not-state-a-boundary)). The held-out mutants K1,
K2 and K3 are registered to measure that. They are descriptive (see Needs the maintainer).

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
2. **Held-out mutants K1, K2 and K3:** descriptive (the default here) or critical, decided in
   Amendment 0. K3 is expected to be caught by none of the five (see its row); making it critical
   would therefore be expected to refute S.
3. **Who commits on the research branch:** the main session commits E′ and the trial code there
   (see [Resources](#resources)).

The trial runs on the research branch with a Draft pull request. **Nothing is merged before the
maintainer's review**: not E′, not the research branch, not #828, not #853, and not the trial.

## Where the trial lives

`research/selection-own-properties-trial-6/`, on the branch `claude/select-own-properties` with the draft pull
request #863. The name says the trial number, so it is not confused with the directories of
trials 4 (`realization-offer-trial/`) and 5 (`realization-offer-trial-2/`).

## Exact objects

| Object | Value |
| --- | --- |
| main | `e810e5fdea59cacabd15fd3dce3c9fbca098f7b6` (Amendment 0) |
| E (trial 5's head of #828, unchanged by this trial) | `eb2b02f8156515ef665b7b2bde70d38dd0d526eb`; `Select.lean` blob `eef01c020130270207bcb00c6cea703484f4af9f`, `SelectControls.lean` blob `1feca24f7ec2e26beabf265ed1c664eec2dbad0e` |
| E′ | a commit on the research branch `claude/select-own-properties`, parent `eb2b02f`, with only the changes (i) to (iii) below; `b64ae728afa2c8b8702df9f1d35c2fee06b2f264` (Amendment 0). The branch is kept on the remote, unrewritten and not deleted, for as long as the record relies on it (Policy:83); tags cannot be pushed from the trial environment, so no tag is used |
| Lean | `leanprover/lean4:v4.36.0`, no mathlib, path packages only, `LEAN_NUM_THREADS=1` |

**Blob table (fixed in Amendment 0, checked by `check.sh`).** These rows are kept from trial 5's
blob table at main and E:

- `Select.lean`;
- `SelectControls.lean`;
- `Offer.lean` and `OfferExamples.lean`, for the import check only.

To them it adds the column E′. The expected values are these:

- `SelectControls.lean` at E′ is `1feca24f7ec2…`, equal to E;
- `Select.lean` at E′ is `aac7d40736077505544d78e54fdfa58970e12d9c` (Amendment 0);
- every other row of the table is equal at E and E′.

A further row, for the trial commit only, pins the specification: the blob of the trial file
`OfferTrial/T6Spec.lean` (see [The specification](#the-specification-profilespec-fixed-now)) is
`8e65d9a943ae1f61461129b7ef51e5ef6186456e` (Amendment 0). `check.sh` checks it at run time; a mismatch makes every row
that uses `profileSpec` Incomplete.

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

- **Labelled in the record.** The elaboration of E′, P1b′ and the elaboration of
  `OfferTrial/T6Spec.lean` are each labelled "checked before registration (feasibility)". The run
  checks them again.
- **Committed with Amendment 0.** Tool E's output at E and at E′, and the list of realized or
  generated constant patterns that tool E printed. Among them, any `eq_<n>`, `eq_def`, `match_<k>`,
  `….splitter`, `_proof_<n>` or `_auxLemma` names, at E and at E′, so that the feasibility
  result can be read.
- **Bounded.** The feasibility work builds E′, runs tool E, and elaborates the file
  `OfferTrial/T6Spec.lean` (the two definitions of `profileSpec` and its imports, nothing else),
  and nothing else. Amendment 0 states that, before registration:
  - **no mutant of E′** (L6, L7, L8, K1, K2, K3) was built;
  - **no negation, selectivity, `StmtEq`, soundness or correspondence theorem** (COR, NCOR-k),
    and no other trial code beyond `OfferTrial/T6Spec.lean`, was elaborated;
  - `profileSpec` was elaborated only as a definition: no `#eval`, `#reduce`, `example` or
    theorem about it was run, so its feasibility says nothing about any row's outcome.

If E′ breaks the rule, or the feasibility check shows another constant, **E′ is rewritten before
Amendment 0, never after**. If `OfferTrial/T6Spec.lean` does not elaborate, only a correction of
its Lean syntax is allowed before Amendment 0 (the words of its docstring and the recursion it
states do not change), and the corrected text is recorded there beside the text below. **Any
such correction is re-reviewed by the independent reviewer before registration**; without that
review the file is not registered, and the trial is not.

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

## The specification `profileSpec`, fixed now

**Why.** The five statements are separate properties. Together they do **not** determine
`Candidate.profile` (see [the boundary](#what-the-five-do-not-state-a-boundary)), so they are not
a specification. The maintainer's condition asks for a correspondence between an independent
specification and the implementation. The specification is written here, in the trial
directory and **not** in `Select.lean`, from the documented words of `Candidate.profile`
(the docstring at Sel-E:519-521: "the candidate's own requirements (`Candidate.own`), as
written, then the requirements of `p`, each that states no subject about the candidate's own
subject, and the others as written"). It is
written by structural recursion and `foldr`, not by copying the body `c.own ++ p.map (retarget
c.subject)`: it uses neither `++`, `List.map` nor `Selection.retarget`.

**The file `OfferTrial/T6Spec.lean`** holds only these two definitions, byte for byte as below,
and the imports and `open` lines that name resolution needs. It imports
`Evident.Verification.Assurance` and **not** `Evidentc.Realization.Select`, so it cannot read the
implementation. Its blob hash is pinned by Amendment 0.

```lean
namespace Trial6

/-- Each requirement of `p`, in its order, asked about `s`: a requirement that states no
subject is given the subject `s`; one that states a subject keeps it. -/
def askedOf (s : String) : Assurance.Profile → Assurance.Profile
  | [] => []
  | r :: rs => { r with subject := some (r.subject.getD s) } :: askedOf s rs

/-- The profile asked of a candidate whose own requirements are `own` and whose subject is
`s`: `own` as written, then each element of `p`, those without a subject retargeted to `s`. -/
def profileSpec (own p : Assurance.Profile) (s : String) : Assurance.Profile :=
  own.foldr (fun r acc => r :: acc) (Trial6.askedOf s p)

end Trial6
```

The facts built from the specification are
`factsSpec := factsVia (fun p c => Trial6.profileSpec c.own p c.subject)`.

Independence of `profileSpec` is a reviewer's judgement, which no check enforces (analysis,
option 2). The independent reviewer confirms explicitly that it is written from the words and is
not a rewriting of the body.

The name is always written `Trial6.askedOf`, never `askedOf`: trial 4's
`OfferTrial.askedOf : String → Candidate → Requirement` (S.lean:188) exists, and an unqualified
name could resolve to it. The only unqualified use is the recursive call inside its own
definition, in a file that does not import `OfferTrial`.

**What COR protects, and what it does not.** The independence is nominal. `foldr (fun r acc =>
r :: acc)` onto a list is append, and `some (r.subject.getD s)` restates `retarget`. Since the
docstring of `Candidate.profile` describes its body exactly, any faithful specification of the
words is extensionally the body. COR therefore protects against the documented words and the body
**drifting apart**, not against an error that the docstring shares with the body. The record
states this.

### Soundness rows (part (b), critical)

For each j, the trial theorem **Spec-T_j : `Stmt_j factsSpec`** elaborates. That is five rows:
Spec-T3x, Spec-T3m, Spec-T4a, Spec-T4b and Spec-T8. They show that each of the five states a
property that the specification has, so that none of them states more than the documented words.

Their proofs are free in style, but use **no theorem, trial or library, whose type or proof
mentions** COR, any of the five theorems T_j, `Candidate.profile` or `Candidate.facts`, so that
they reach the specification without the implementation. Among the theorems this excludes are
B1, `StmtEq (fun p c => c.facts p)`, the P50 instances, any helper lemma about or through COR,
and any theorem of `Select.lean` that mentions `Candidate.profile` or `Candidate.facts`. They also
use no wrapper of a mutant.

**SC, the closure check of the soundness rows (verdict row, Lean meta code in the trial
package).** For each Spec-T_j:

1. collect `(← getConstInfo Spec-T_j).value!.getUsedConstants`, and the constants of its type;
2. traverse transitively through **every** theorem and definition reached, trial and library
   alike, collecting the constants of each one's type and value (so a trial definition that wraps
   `Candidate.facts` cannot hide it). The
   walk includes generated theorems and auxiliary constants (`_proof_<n>`, `_auxLemma`,
   `eq_<n>`, `eq_def`, `match_<k>` and their splitters) as theorems;
3. report every reached constant that is COR, one of the five T_j, `Candidate.profile`,
   `Candidate.facts` or `sorryAx`.

SC walks the value of every reached theorem and definition. Axioms (with `sorryAx` reported as in
3.), inductive types, constructors, recursors and quotient primitives have no value to walk and are
leaves. A reached constant that is unknown to the environment, or a reached theorem or opaque
constant whose value cannot be read, makes SC **unfit** for that Spec-T_j: SC never skips a
constant silently, and prints each such constant.

Spec-T_j meets its rule only if SC reports nothing for it. A report **falsifies** that soundness
row (part (b)). **Negative controls of SC**, both of which must be flagged:

- **Direct:** a scratch copy of Spec-T4a proved through COR (rewrite `factsSpec` back to
  `c.facts` with COR, then apply T4a). Step 1 alone flags it.
- **Transitive:** a scratch trial helper `h : factsSpec = fun p c => c.facts p`, proved by COR,
  and a scratch copy of Spec-T4a whose own type and proof term name neither COR, T4a,
  `Candidate.profile` nor `Candidate.facts`, but only `h` (and T4a reached through a second
  scratch helper that restates it, if needed). Only the helpers' proofs may name COR or
  `Candidate.facts`. SC must flag it through the walk of step 2; the record quotes the path
  printed.

If either control is not flagged, SC is unfit, and the five soundness rows are **Incomplete**.

**Axiom bound.** Each Spec-T_j, COR and each NCOR-k depends on at most `propext`,
`Classical.choice` and `Quot.sound`, as condition 3 asks of the negation theorems. It is checked
with the repository's axiom tool. A row outside the bound (`sorryAx` among them) **falsifies**
that row; for NCOR-K1 to NCOR-K3 this is recorded, descriptively.

They may use lemmas of `Assurance`, of the core library, lemmas about `Trial6.askedOf` and
`Trial6.profileSpec` proved in the trial (among them
`Trial6.askedOf s p = p.map (Selection.retarget s)`, which
the statements Stmt3m and Stmt4b need, since they are written with `Selection.retarget`), and
the definitions `exclusions`, `ambiguities`, `hardExclusions` and `assuranceExclusions` (shared,
see [Protected scope](#protected-scope)). DP is run on each Spec-T_j as well, descriptively, to
report any use of `Candidate.profile`.

### The correspondence row COR (part (b), critical; counted apart from the pairs)

```lean
theorem COR : ∀ (p : Assurance.Profile) (c : Candidate),
    c.profile p = Trial6.profileSpec c.own p c.subject
```

COR is a **trial** theorem, proved at E′ in the trial package, and **not** a library theorem: it
is not in E′, not in tool E's lists, and not in any error set. Its proof is free in style and may
use `Candidate.profile_eq`.

**COR is false under every mutant.** For each mutation k, the trial theorem **NCOR-k** states it,
on the wrapper copy, at closed inputs:

| k | NCOR-k : `¬ ∀ p c, profileMk p c = Trial6.profileSpec c.own p c.subject`, at | Status |
| --- | --- | --- |
| L6 | `p := pAB`, `c := x3 [r4] []` | critical, part (b) |
| L7 | `p := pAB`, `c := x3 [r4] []` | critical, part (b) |
| L8 | `p := p0`, `c := x3 [r3c] []` | critical, part (b) |
| K1 | `p := p0`, `c := x3 [r4, r3] []` | descriptive |
| K2 | `p := p0`, `c := x3 [r3c] []` | descriptive |
| K3 | `p := pAB`, `c := x3 [r4] []` | descriptive |

**How COR and NCOR-k are counted, exactly.**

- COR at E′ and NCOR-L6, NCOR-L7 and NCOR-L8 are rows of part (b). Each that fails to elaborate
  falsifies part (b). Each that elaborates **catches nothing**.
- An NCOR-k is an observation of **class C**: a proved disagreement between a copy of the mutant
  (`profileMk`) and the specification. It is a proof, but about a wrapper, as trial 5's D
  controls are (analysis, section 1). It is never class A, because COR is a full equation, false
  under every mutant like `Candidate.profile_eq`, and discriminates no property.
- COR and NCOR-k **never make a pair caught**. They are not theorems named by any pair, they
  enter none of conditions 1 to 5, and they are not added to the count of pairs, of W controls, or
  of class A outcomes. The record reports them in a separate table, "Correspondence", with
  their own count (COR: holds or not; NCOR: how many of six elaborate).
- If a mutant library builds (condition 1's other path; K3 is the one that might), the run also
  elaborates COR against it and records whether COR fails. This is descriptive and counts
  nothing.

### Protected scope

Which mutations the five statements, the soundness rows and COR protect against:

- The right-hand sides share two definitions with the implementation, both in `Select.lean`
  but outside the registered mutated line: `Selection.retarget` (in Stmt3m's hypothesis and in
  Stmt4b's conclusion) and `exclusions` with its steps (in Stmt3x and Stmt8).
- `Assurance.failing`, `Assurance.check` and `Assurance.Requirement.Satisfied` are external, in
  `std/Evident/Verification/Assurance.lean`, pinned by R1.
- `profileSpec` uses neither `retarget` nor `exclusions`, but COR's left side and the soundness
  rows' statements do.

- COR states `Candidate.profile` only. It says nothing of `Candidate.facts`, nor of the trial
  wrapper `factsVia`: a mutation of either is **not covered by COR**.

Protection is therefore claimed **only against mutations of the body line of
`Candidate.profile`**. A mutation of `retarget`, of `exclusions`, of `Candidate.facts`, of
`factsVia` or of `Assurance` could change both sides of a statement at once, or lie outside COR,
and is out of scope. No row of this trial measures it.

### What the five do not state (a boundary)

The five statements read the profile only through `Assurance.check` and `Assurance.failing`, and
only through prefixes, suffixes and membership of the failing list. They do not state, among
other things:

- **how many times** an own requirement is asked (K3 duplicates `c.own`);
- **where requirements that are satisfied** are placed, or whether extra satisfied requirements
  are inserted, since `failing` drops them;
- that the failing list is **exactly** the failing own requirements followed by the failing
  requirements of `p`: T4a and T4b fix a prefix and a suffix, which may overlap, and a
  requirement that fails only when a listed one fails (a copy, for example) may stand between
  them without falsifying T3m;
- the profile itself, beyond its verdict.

So the five do not determine `Candidate.profile`. COR states it at E′; the five state the
properties that the pairs count. This boundary is recorded as such in the record, beside the
held-out results.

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
| K3 | `  c.own ++ c.own ++ p.map (retarget c.subject)` | new, held out (review F1) | descriptive (maintainer may make critical) |

The wrappers are `profileM6`, `profileM7` and `profileM8`, reused from trial 5 (T5S.lean:41-51),
and `profileK1`, `profileK2`, `profileK3` and `profileX1`, new with the bodies above. X1 is
`c.own ++ (p.map (retarget c.subject)).reverse`, used for selectivity only, never as a library
mutation. Each wrapper passes trial 5's text identity check of its body against the replacement,
with the two leading spaces removed. That check is a verdict row.

**The mutated definition itself elaborates (verdict row; a failure makes that mutation's pairs
Incomplete).** In each mutant build, ES attributes no error to `Selection.Candidate.profile`
itself. K2's `(·.subject.isSome)` is the most at risk. A mutated definition that does not elaborate
would give a degenerate error set while the wrapper negations still elaborate.

**The diff of `mutate.py` (registered now).** The trial copy adds K1, K2 and K3, with the same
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
+    "K3": ("E′", "Evidentc/Realization/Select.lean", PROFILE,
+           PROFILE.replace("  c.own ++ p.map (retarget c.subject)",
+                           "  c.own ++ c.own ++ p.map (retarget c.subject)"),
+           "descriptive: none of the five (boundary)"),
```

No other line changes. The copied must-fail texts of M6 to M8 (trial 4's, for example "P3, P4,
P8, P13" for M6) are only printed, and **this trial ignores them**, as trial 5's D5 did. The pairs
each mutation serves are those of this file's table of critical pairs. Its self-test: each of M6, M7, M8, K1, K2 and K3 applies once to a copy of E′'s
`Select.lean` and leaves every other line byte-equal.

## Cases (all reused from trial 4's `OfferTrial/S.lean` and trial 5's `T5S.lean`, unchanged, plus three new)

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
- **New, for NCOR-L8 and NCOR-K2 only:** `x3 [r3c] []` with `p0` (`r3c` states no subject,
  S.lean:260). It serves no pair.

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
    exactly when they are not empty, on every case of P3, P4 and P8 and on the two new cases of K1
    and "T4a under L8", with twins);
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

| Theorem | L6 | L7 | L8 | K1 | K2 | K3 |
| --- | --- | --- | --- | --- | --- | --- |
| T3x | F | B | F | B or — | F (P3(c) "about") | B or — |
| T3m | B | B | F | B or — | B or — | B or — |
| T4a | F | F | F (case "T4a under L8") | F (case K1) | F (case "T4a under L8" with `profileK2`) | B or — |
| T4b | B | F | B | B or — | B or — | B or — |
| T8 | F | B | F | B or — | F (P8.b) | B or — |

The K3 column is **hand-computed and unverified**. It rests on `Assurance.failing` being a filter
(`failing cs p = p.filter fun r => !r.holds cs`, read at `std/Evident/Verification/Assurance.lean:2669-2670`
at `eb2b02f`), so that `failing cs (o ++ o ++ P) = failing cs o ++ failing cs o ++ failing cs P`:
the failing own requirements are still a prefix (T4a) and those of `P` a suffix (T4b); the
verdict is still `met` when all are satisfied (T3m); an unsatisfied own requirement still gives
`unmet` and so a reason (T3x); and no reason still means `check c.claims c.own = .met` (T8). No
negation theorem is registered for K3 among the five.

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
| K3 | none of the five is false (hand-computed, unverified, see above), so **no K3 pair is expected to be caught**. Whether the library builds is not predicted; if it builds, it is judged by condition 1's other path, and COR is elaborated against it (descriptive) | none among the five; NCOR-K3 (class C, counted apart, see COR) |

Each held-out pair is judged by the same conditions 1 to 5 and reported as caught or not caught.
For K3 the pairs judged are (K3, P3), (K3, P4) and (K3, P8), each with the theorems of the same
prediction in the critical table. A held-out pair that is not caught is recorded in the record's
boundaries as a property of the scope sentence that the five theorems do not state; for K3 that is
the multiplicity of the own requirements (see [the boundary](#what-the-five-do-not-state-a-boundary)).
While K1, K2 and K3 are descriptive, they change no verdict.

### Selectivity theorems and their negative control (C)

A selectivity theorem states that T_j's property **holds** for a profile whose value differs from
the specification's (`profileSpec`, which COR ties to the product at E′). The comparison is with
the specification, not with `Candidate.profile`, so that no row restates the implementation:

| Theorem | Statement | Value differs |
| --- | --- | --- |
| Sel-T3x | `Stmt3x (factsVia profileM7)` | `profileM7 pAB (x3 [r4] []) ≠ Trial6.profileSpec (x3 [r4] []).own pAB (x3 [r4] []).subject` |
| Sel-T3m | `Stmt3m (factsVia profileM6)` and `Stmt3m (factsVia profileM7)` | as for profileM6 at `p0`, `x3 [r3] []`; profileM7 as above |
| Sel-T4a | `Stmt4a (factsVia profileX1)` | `profileX1 pAB (x3 [r4] []) ≠ Trial6.profileSpec (x3 [r4] []).own pAB (x3 [r4] []).subject` |
| Sel-T4b | `Stmt4b (factsVia profileM6)` | profileM6 as above |
| Sel-T8 | `Stmt8 (factsVia profileM7)` | profileM7 as above |

**Negative control of selectivity.** Let
`StmtEq F := ∀ p c, (F p c).assurance = Assurance.check c.claims (Trial6.profileSpec c.own p c.subject)`,
the facts-level statement that `F` is the specification. It does not copy the implementation's
body. These must elaborate:

- `StmtEq (fun p c => c.facts p)`, from COR (a rewrite with COR under `Candidate.facts`; it is no
  longer `rfl`, and it fails if COR fails);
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
- **COR, NCOR-k and the soundness rows Spec-T_j never make a pair caught** and enter none of
  conditions 1 to 5. They are trial theorems, not library theorems, and are never in an error
  set. An NCOR-k is class C and is reported in the separate table "Correspondence", never added
  to the count of pairs or of class A outcomes.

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
    - the extra axiom is flagged;
    - `OfferTrial/T6Spec.lean` has its pinned blob and elaborates;
    - the soundness rows Spec-T3x, Spec-T3m, Spec-T4a, Spec-T4b and Spec-T8 elaborate, and SC
      reports nothing for each, with both its negative controls flagged;
    - COR elaborates at E′, and NCOR-L6, NCOR-L7 and NCOR-L8 elaborate;
    - each Spec-T_j, COR and NCOR-L6 to NCOR-L8 is within the axiom bound.
- **Refuted as registered** if any part of (a) or (b) is falsified as worded, or a control serving
  it is not caught.
- **Incomplete** for rows whose method is not met, as stated above. S is then incomplete unless a
  critical part is refuted.
- K1, K2, K3, NCOR-K1, NCOR-K2, NCOR-K3, COR against a mutant library that builds, DP,
  rule-F-style F2 results, the expected classes and N8-T4a are descriptive.
- A narrower reading formed after a result is labelled post hoc and does not replace a verdict.

## Reuse, with commit and scope

| Reused | From | Scope here |
| --- | --- | --- |
| Tool E (`oracle/stmtdiff/`), with trial 5's corrected self-test expectation | trial 4 `5511130`; trial 5 `92b53fd` (`expected/stmtdiff_selftest.diff`) | P1′, P1b′. Its self-test reruns first |
| Classifier (`tools/classify.py`, `expected/P1-generated.txt`) and its rules | trial 5 `92b53fd` | P1′, with `P1.txt` extended by the five entries |
| `tools/twins.py`, `shards.py`, `imports.py`, `modules.py` | trial 4, as used by trial 5 (D5) | instruments, unchanged |
| `tools/mutate.py` | trial 4 | a trial copy with the registered diff (K1, K2, K3, commit label) |
| `tools/errset.py` | trial 4 | a trial copy with the correction above (ES) |
| `OfferTrial/Base.lean`, `Twins.lean`, `Fixture.lean`, `S.lean` | trial 4, checked unchanged since `d495026` | the cases and the guards of P2 to P9 |
| `T5S.lean`: `factsVia`, `profileM6/7/8`, B1, B2, W and D controls, N6-P3, `OwnFirstAsWritten`, `OwnMet` | trial 5 `92b53fd` | wrappers, part (b), and the recorded N6-P3 path |
| — (new here) | trial 6 | `OfferTrial/T6Spec.lean` (`Trial6.profileSpec`, `Trial6.askedOf`); `factsSpec`, Spec-T_j, COR, NCOR-k; wrappers `profileK1`, `profileK2`, `profileK3`, `profileX1` |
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
- A specification of `selectWith` with its records (the larger part of option 2 of the
  analysis), and oracle grids (option 3). The correspondence of `Candidate.profile` to an
  independent specification, the part of option 2 that this trial needs, is **in scope** (see
  [The specification](#the-specification-profilespec-fixed-now)), as the maintainer's condition
  asks.
- Mutations of `Selection.retarget`, `exclusions`, `Candidate.facts`, `factsVia` or `Assurance`
  (see [Protected scope](#protected-scope)); COR does not cover `Candidate.facts` or `factsVia`.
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

16. **Re-review 3, and the maintainer's conditions.** The maintainer approved registering and
    running trial 6 on conditions, among them that the theorems be designed as a correspondence
    between an independent specification and the implementation. An independent review found
    that the draft had none. These changes answer it; none loosens the counting rule, and no
    prediction of an existing row changes.
    - (F1) The five statements together do not determine `Candidate.profile`. A specification
      `profileSpec` is written in the trial directory, from the documented words, by recursion and
      `foldr`, and pinned by blob. Soundness rows Spec-T_j (part (b)) state that each of the five
      holds for the facts built from it, without the implementation. A trial theorem COR states
      `c.profile p = profileSpec c.own p c.subject` at E′, and NCOR-k states that it is false
      under each mutant; COR and NCOR are class C, counted apart, and make no pair caught. The
      duplication mutant K3 is added as held out and descriptive; that none of the five is false
      under it is hand-computed and marked unverified. A boundary section records what the five
      do not state.
    - (F2) `StmtEq` no longer copies the body `c.own ++ p.map (Selection.retarget c.subject)`: it
      compares with `profileSpec`. The "value differs" rows of selectivity compare with
      `profileSpec` instead of `Candidate.profile`.
    - (F3) A section states the protected scope: `Selection.retarget` and `exclusions` are shared
      with the implementation, `Assurance` is external, and protection is claimed only against
      mutations of the body line of `Candidate.profile`.
    - Option 2 is moved, for `Candidate.profile` only, from Out of scope into scope.
    - Amendment 0 also pins `profileSpec`'s file and records that its elaboration, as a
      definition only, was checked before registration; no theorem about it is elaborated
      before registration.

17. **Re-review 4 (verdict "fix first"; nothing loosened).**
    - The order of the steps and the heading of Amendment 0 state the one exception:
      `OfferTrial/T6Spec.lean`, elaborated as definitions only, before registration. Any syntax
      correction to it is re-reviewed by the independent reviewer before registration.
    - The rule of the soundness rows is made checkable: no theorem, trial or library, whose type
      or proof mentions COR, T_j, `Candidate.profile` or `Candidate.facts` (B1,
      `StmtEq (c.facts)`, the P50 instances and helpers on COR among them). SC, a transitive
      closure through trial and library theorems, is a verdict row, with a negative control (a
      Spec-T4a proved through COR must be flagged).
    - The reuse row of `mutate.py` names K3.
    - `Trial6.askedOf` is always written qualified, since trial 4's `OfferTrial.askedOf`
      (S.lean:188) exists.
    - Protected scope and Out of scope state that COR does not cover mutations of
      `Candidate.facts` or `factsVia`.
    - The record states that the independence of `profileSpec` is nominal: COR protects against
      the documented words and the body drifting apart, not against an error the docstring
      shares.
18. **Re-review 5 (the closure check SC).**
    - SC gets a second, transitive negative control: a Spec-T4a whose own terms name only a trial
      helper `h : factsSpec = fun p c => c.facts p` proved by COR. Both controls must be flagged,
      or SC is unfit.
    - Each Spec-T_j, COR and each NCOR-k gets the axiom bound of condition 3, and SC reports
      `sorryAx`, so a proof by `sorry` cannot pass.
    - SC walks generated theorems (`_proof_<n>`, `_auxLemma`, `eq_<n>`); an unknown constant, or a
      theorem or opaque constant whose value cannot be read, makes SC unfit, never skipped
      silently; axioms, inductives, constructors, recursors and quotient primitives are leaves
      (wording fixed after the third review, so that ordinary proofs do not make SC unfit).

## Amendments

### Amendment 0 (2026-12-21, with the registration, before any trial code except `OfferTrial/T6Spec.lean`, elaborated as definitions only)

To fix:

- the registered main and R1 values;
- E′ (on `claude/select-own-properties`, parent `eb2b02f`, kept on the remote, unrewritten) and its
  `Select.lean` blob;
- the feasibility of the five proofs under the proof-style rule. Tool E at E and E′ must show
  exactly the five, labelled "checked before registration (feasibility)". Tool E's output and its
  generated-constant patterns are committed here;
- the text of `OfferTrial/T6Spec.lean` and its blob hash, with the result of checking its two
  definitions byte for byte against [The specification](#the-specification-profilespec-fixed-now)
  (only a syntax correction is allowed, recorded beside the text, and re-reviewed by the
  independent reviewer before registration);
- that `OfferTrial/T6Spec.lean` elaborates, labelled "checked before registration
  (feasibility)": the definitions only, with no `#eval`, `#reduce`, `example` or theorem about
  them;
- the statement that no mutant of E′ (L6, L7, L8, K1, K2, K3) was built, and no negation,
  selectivity, `StmtEq`, soundness (Spec-T_j) or correspondence (COR, NCOR-k) theorem, nor other
  trial code beyond `OfferTrial/T6Spec.lean`, was elaborated, before registration;
- `expected/hunks-E-E′.diff`, with the result of its byte check against (i) and (ii);
- the branch and the draft pull request;
- the maintainer's decisions on items 1 to 3 of Needs the maintainer.

#### Fixed values (2026-12-21)

All items below were checked before registration (feasibility). The commands, logs and outputs are
in `amendment-0/` (its `NOTES.md` lists every command in order).

- **main:** `e810e5fdea59cacabd15fd3dce3c9fbca098f7b6`.
- **R1:** the 11 files of trial 5's R1 list and `lean-toolchain` have equal blobs at main, E and
  E′, and equal to trial 5's values (`amendment-0/blobs.txt`).
- **E′:** `b64ae728afa2c8b8702df9f1d35c2fee06b2f264`, parent `eb2b02f`, on
  `claude/select-own-properties` (reachable from the branch through a merge commit; not
  rewritten). It changes exactly two files: `Evidentc/Realization/Select.lean` (blob
  `aac7d40736077505544d78e54fdfa58970e12d9c`) and
  `tests/library/axioms/Evidentc.Realization.Select.txt` (blob `2fc628e6695730e0faca5299f96be1aa75bbc6a4`,
  108 entries, regenerated by `tests/library/check.sh --update`). `SelectControls.lean`
  (`1feca24f…`), `Offer.lean` (`65cb679a…`) and `OfferExamples.lean` (`2d35b4cb…`) are equal at E
  and E′.
- **The five proofs:** feasible under the proof-style rule. Tactics used: `intro`, `have`,
  `change`, `show`, `apply`, `rcases`, `obtain`, `exact`, and `rw [List.filter_append]`; the bodies
  of `Candidate.facts` and `Candidate.profile` are reached only by `change` and `show`. Lemmas used:
  `meets_of_exclusions_nil`, `Assurance.check_met_iff`, `Assurance.check_unmet_iff`; none of the
  forbidden list. `lake build` at E′ ends with rc 0, and `tests/library/check.sh --update` with rc 0
  (2272 theorems). Each of the five uses only `propext`, `Classical.choice` and `Quot.sound`.
- **Tool E** (trial 4's `StmtDiff.lean`, sha256 equal to the value pinned in trial 5): 615 lines at
  E, 620 at E′; the difference is exactly five added lines, the five theorems, and nothing removed.
  The generated constants are the same 152 names at E and E′, none of them belonging to the five
  (`amendment-0/toolE/`).
- **`expected/hunks-E-E′.diff`:** three hunks: the docstring bullet (ii), the insertion (i) and the
  five shard lines (iii). It is byte-identical to `git diff eb2b02f b64ae72`. The byte check against
  (i) and (ii) passes. Method: every docstring and statement line of (i) occurs consecutively in
  E′, byte-equal to the text fixed above, except that the last statement line of each theorem is
  followed by ` := by`, as the file writes it.
- **`OfferTrial/T6Spec.lean`:** blob `8e65d9a943ae1f61461129b7ef51e5ef6186456e`. It contains the
  block fixed in [The specification](#the-specification-profilespec-fixed-now) verbatim, plus only
  `import Evident.Verification.Assurance` and `open Evident.Verification`. No syntax correction was
  needed. It elaborates alone at E′ with rc 0 and no message; it has definitions only.
- **Not built or elaborated before registration:** no mutant (L6, L7, L8, K1, K2, K3); no negation,
  selectivity, `StmtEq`, Spec-T_j, COR, NCOR-k, B, D, W or P50 theorem; no wrapper; and no trial code
  other than `OfferTrial/T6Spec.lean`. The item list is in `amendment-0/NOTES.md`.
- **Branch and draft pull request:** `claude/select-own-properties`, #863.
- **The maintainer's decisions** (2026-12-21, relayed in the maintainer's words):
  1. Registering and running trial 6 is approved, including the research change that adds the
     five public theorems. #828's reviewed head `eb2b02f` is kept, and the trial runs on this
     separate research branch. Adding the public API to the product, and any merge, are decided
     after seeing the trial's results and diff.
  2. K1, K2 and K3: no decision was given, so the default holds: **descriptive**.
  3. The main session commits E′ and the trial code on the research branch.

With these values fixed, the trial is **registered** at the commit that adds this subsection.

