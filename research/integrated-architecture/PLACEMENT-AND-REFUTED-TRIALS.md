# Refuted research and product placement: a policy proposal for the own requirements of a candidate

Status: proposal only. Nothing here is a registration, an amendment, a verdict, a reading of a
judged criterion, or a change to any file. No result of any trial is re-judged or re-read here;
every verdict is quoted as recorded.

**Sources.**

- `Policy` is `docs/placement-policy.md` at `origin/main` = `fee578c`.
- `Accept` is `docs/experiment-acceptance-policy.md` at the same commit.
- `Rec` is `docs/incubation/realization-quality-selection.md` at the same commit.
- `T6` is `research/selection-own-properties-trial-6/` at `8c213a9`, on the branch of the draft
  pull request "Analyse why trials 4 and 5 refute own requirements, and draft trial 6" (#863).
- `#853` is the body of the draft pull request "Extend the responsibility of
  realization-selection/select to a candidate's own requirements".

Line numbers are those of these files at these commits.

**Decisions in force (the maintainer, 2026-12-22), taken as given:**

- The design direction of #853 stays: own requirements are the selection's responsibility.
- Trials 4, 5 and 6 are accepted as records of trials actually run.
- Every formal refutation and every Incomplete stays as recorded.
- There is no exemption from a placement condition, and no merge now.
- E′ (`b64ae72`) stays a research implementation.
- There is no fourth registration of trial 6.

---

## 1. What the current rules say

### 1.1 The rules, by topic

| Topic | What the text says | Where |
| --- | --- | --- |
| Refuted or inconclusive trial | "A trial whose hypothesis was refuted, or which was inconclusive, is still a trial: its findings change the result or are written into its boundaries (`common.boundaries`)." | Policy:58 |
| When incubation holds | "The incubation of a unit holds when its record has at least one trial with every item above." The items are location, results (with "the status of each claim, and its negative results"), reproduction, independent review, mapping, and licence. *Reading, not text:* none of the items asks that the trial's hypothesis held. | Policy:66-77, 81 |
| Coverage | "each theorem marked changed or new stays within the responsibility that a trial tried; where it does not, a further trial is due before the unit is placed" | Policy:86 |
| A record is not evidence | "A record shows incubation and nothing else. It meets no criterion … the evidence of a trial is about the trial's commit. … A proof or a test in a trial does not stand for one here." | Policy:90 |
| Evidence on another scope | "evidence on another scope is neither support nor opposition" | Policy:215 |
| Invalid evidence | "Evidence that was checked and found not to hold … is invalid, not a refutation of the claim." | Policy:218 |
| Refuted in an assessment | A requirement is refuted when valid evidence opposes it and none supports it. The outcome order is invalid, then conflicting, then refuted, then insufficient, then eligible. | Policy:228, 233 |
| Attestation | "an authenticated decision of an authorized person. It establishes that the person approved a proposition, not that the proposition is a theorem, and it counts as the status `assumed`." | Policy:187 |
| Judged criteria | `common.boundaries` and the other judged criteria accept any class and are met by `assumed` or stronger, "which an attestation gives". | Policy:193 |
| An agent's reading | "An agent never attests on the maintainer's behalf. … that reading is listed with the gaps, is not recorded as an attestation, and leaves the criterion unknown." | Policy:327 |
| Extended responsibility (kind 5b) | Trial: "a trial of the extended responsibility, as for a new result". Approval: "not an update: the change to the unit's file is a change to the policy, approved on its own". | Policy:287 |
| 5b and the delegation | The delegation of Before 0.1 "does not cover a change to the responsibility of reference of a unit (kind 5b)". That change needs the maintainer's own approval. | Policy:329 |
| Before 0.1, condition 3 | The assessment is CI's, quoted unchanged; "evidence must not be left out to turn a refutation into a gap that is merely unknown". | Policy:318 |
| Before 0.1, condition 4 | "the outcome of that assessment is eligible or insufficient: a result with invalid evidence, a conflict or a refutation is not placed under this section" | Policy:319 |
| Retained results (`retain`, not trials) | About a result placed into `retain`, not about trials: "A negative result … is retained with the same care as a positive one; it is not deleted because it did not succeed." | Policy:339 |
| Acceptance | Acceptance "is not placement", and is report-only. A path outside `experiments/` (so `Evidentc/` and `docs/`) is class X. | Accept:7, 28, 104 |
| What is not incubated | "a use's own requirements" and `Offer` are listed as not incubated by trial 2. | Rec:289-292 |
| #853's own condition | "No trial of this extension holds." … "Until a trial holds, this pull request stays a Draft." | #853, section "Trial" |

### 1.2 Precedent in the record (facts, not a reading)

- Trials 1 and 2 are each recorded as **refuted as registered** (Rec:62, 180).
- Unit 3 was placed resting on trial 3, a separate trial, and not on trial 2. Trial 2's verdict
  "is not changed, by this record or by trial 3" (Rec:35-38, 357-361).
- Unit 4 was placed resting on trial 2 "read per unit", with trial 1 as support. The record says
  that reading "is a reading made after the result", and that "whether that reading is enough to
  back unit 4 is for the independent reviewer of #839 to confirm" (Rec:536-548).
- Trial 1's empty-profile refutation is carried as a boundary in the documentation of `Select`:
  "An empty profile requires nothing" (Rec:549-551).
- Units 1 and 2 also rest on trial 2 read per unit, "a reading made after the result" (Rec:189-193,
  278-281). Unit 1's module file is byte-identical to the one at trial 1's commit (Rec:147-148), so
  unit 1 does not rest on trial 2 alone; trial 1 "does not back unit 2" (Rec:149).
- **What the precedents are, and are not.** Two different things happened:
  - Trial 2's refuting clause concerned another unit, unit 3 (Rec:357-361, 544-548). Units 1, 2
    and 4 were placed on per-unit readings of trial 2, made after the result.
  - Trial 1's refutation (P3 and P6, by the empty profile) concerned unit 4 itself. It was written
    into `Select`'s documentation as a boundary (Rec:549-551).
- **Why neither carries over to #853.** For #853, the refuted predictions are exactly what the
  changed sentence states (#853, "No trial of this extension holds"). A per-unit reading of
  trials 4 to 6 would not isolate the refutation from #853; it would remove it. Writing it into
  the boundaries would bound away the sentence itself. This proposal uses neither for #853.
- **How the precedents stand against R0 (§3).** Option A's text forbids per-unit readings made
  after the result, so the first precedent is outside what this proposal would allow. The second is consistent with R0 only if the
  empty-profile case is not part of unit 4's responsibility. This file does not judge that; it is
  the maintainer's decision. R0 is proposed for pull requests merged after it. It re-judges no
  placed unit, as the section on updating a placed unit does for its own rules (Policy:274).

### 1.3 Where the rules conflict, or say nothing

1. **"Holds" is used for two different things.**
   - Policy:81 defines when *incubation* holds: a record with every item.
   - A trial's preregistration defines when its *hypothesis* holds (for trial 6, "S holds only if
     both parts hold", T6/PREREGISTRATION.md:820-836).
   - #853's "until a trial holds" does not say which of the two it means. Under Policy:58 and 81,
     trials 4 to 6 can be trials, and incubation can hold on them. Under the research sense, no
     trial of the extension holds (#853; T6/results/RUN1.md, "Verdict";
     T6/results/CONFIRMATION-3-RUN.md:3-7).
   - #853's condition is its own. It is not a sentence of the policy.
2. **"Written into its boundaries" is not defined.**
   - Policy:58 says what happens to a refutation's findings, but not who writes them, where, or
     how a reviewer checks that each one was written.
   - `common.boundaries` is a judged criterion (Policy:193). Only an attestation meets it, and an
     agent cannot give one (Policy:327).
3. **Policy:58 offers two exits and does not say when each applies.** The findings may "change
   the result" or be "written into its boundaries". For #853, the refuted predictions are "exactly
   what the changed sentence states" (#853, "No trial of this extension holds"). Writing them
   into the boundaries would therefore bound away most of the extension itself. The policy does
   not say whether that is allowed, or whether the result must change instead.
4. **Condition 4 and research refutations.**
   - Condition 4 (Policy:319) is about the outcome of the *placement assessment*.
   - A trial's evidence is about the trial's commit (Policy:90). Evidence on another scope "is
     neither support nor opposition" (Policy:215).
   - So, as written, a research refutation does not by itself enter the assessment as opposing
     evidence. The text does not say that, nor the reverse.
   - Condition 3 (Policy:318) forbids leaving evidence out "to turn a refutation into a gap that
     is merely unknown", but it speaks of the evidence of the assessment, not of trial verdicts.
   - Condition 4 does not govern #853 at all, since kind 5b is outside the delegation
     (Policy:329). It would govern the later update of `Select`, and the new unit for `Offer`.
5. **"As for a new result" (Policy:287) has no rule for the second trial.**
   - The policy does not say whether a later trial may follow a refuted one for the same
     responsibility, or what the later trial must carry over from the earlier one.
   - The precedent of unit 3 (Rec:357-361) did exactly that, but by record, not by a rule.
6. **The policy says little about a research implementation.**
   - It does not say what happens to an implementation that a trial tried, such as E′, when that
     trial was refuted and the product is written differently.
   - Some rules bear on it: a trial may be of "an earlier version of it that the record maps to
     the result placed" (Policy:58); code "copied or adapted from a trial" becomes code of this
     repository in the placing pull request (Policy:92); the mapping item asks what the trial
     tried that is not placed, and why (Policy:74); the licence item asks whether code was
     "copied, adapted or written anew" (Policy:76).
   - None of them says what a refuted verdict of the earlier version means for the later one.
7. **The policy has no clause about mutations.** The rule that an uncaught mutation refutes a
   prediction comes from the trials' own preregistrations (T6/ANALYSIS.md, summarized in #863).
   That this kind of evidence is an evaluation criterion, and not part of the change, is stated in
   #853 ("What this needs").

---

## 2. The distinction the policy needs

Two kinds of statement are in play. The policy names both, but it does not set them apart.

| | A research verdict | Evidence about the unit being placed |
| --- | --- | --- |
| What it is about | One hypothesis, about one candidate implementation, at one trial commit, under one preregistered counting rule | One result, at the revision that places it, for one criterion (Policy:213) |
| Who decides it | The preregistration's rule, applied as written | The assessment, from mechanical, empirical and attestation evidence (Policy:181-187) |
| Its values | holds, refuted as registered, Incomplete (each trial defines these) | supported, refuted, conflicting, unknown, insufficient, invalid (Policy:228-233) |
| Where it is kept | The trial's record, and the incubation record's "Results" item (Policy:71) | The `placement report` of CI (Policy:318) |

**What a refutation of a research hypothesis says.** Under that trial's rule, the registered
prediction failed for that implementation, that harness and those inputs. For trial 6 that
includes failures of the trial's own code. Run 1 records "a defect of the trial code
(`maxRecDepth`) … not evidence about the five theorems", and the verdict stands all the same
(T6/results/RUN1.md: the verdict under "Verdict"; the cause under "What failed, as observed (not
a verdict)", which is itself not a verdict).

**What it does not say.**

- It does not show that the property is false of a different implementation.
- It does not show that a different implementation would pass. Nothing about that implementation
  was observed.
- It is not opposing evidence in a placement assessment unless something binds it to the result,
  the revision and the claim assessed (Policy:213-215).
- It is also not support for a different implementation. A different implementation needs its
  own evidence.

**Neither direction may be read across.**

- Reading a refutation as "the product is refuted" overstates it.
- Reading "the product is different, so the refutation does not apply" erases it. That is the
  laundering this proposal must prevent.

The only honest carry-over is the following. The refutation stays in the record as written, and
the boundary it marks (the property not shown, and the kind of evidence that failed) is stated
for every later candidate of the same responsibility, until a trial of that candidate decides it.

---

## 3. Options

Each option is a proposal for a protected file. Each needs the maintainer's own approval, as a
change to the policy (Policy:265, 328), in a pull request that places nothing. The changes below
are to prose sections, not to the tables that the machine form checks (Policy:428-468). Whether
any of them also needs a change to `governance/Governance/Policy.lean` must be confirmed by
`governance/check.sh` on that pull request.

### A rule common to every option (R0)

Without this rule, each option can be used as an exemption by another name: an attestation of
`common.boundaries` (C), or a preregistration that puts a property "outside the boundaries" (A),
could accept the refuted core of #853 as a mere boundary. The proposed text, to be added once, at
the end of the paragraph "Trial" (Policy:58), and cited by the text of each option:

> **The responsibility being added is never a boundary.** A refuted or incomplete finding about a
> property that is part of the responsibility being added or extended (for kind 5b, the
> responsibility that the changed sentence states) cannot be written into its boundaries, put out
> of scope by a later preregistration, or accepted by an attestation of `common.boundaries`. Only a
> trial whose verdict decides that property, as registered, backs it; otherwise the result
> changes, or the responsibility is not added. For a new unit, the responsibility being added is
> the whole of its responsibility (`common.responsibility`, its one sentence and where it ends).
> For kind 5b, it is the part that the change adds or widens. For an update of kind 4 or 5a, it is
> the extended meaning the update adds.

**Consequence, stated in advance.** A refuted trial alone does not satisfy "a trial of the
extended responsibility" (Policy:287) for a property that the refutation is about. For #853 this
means that trials 4 to 6, as recorded, do not back the changed sentence. They stay its trials, and
their refutations stay as recorded.

### Option A: a new trial of the product candidate, carrying every earlier refutation

**Text change (Policy, Incubation, after the paragraph "Trial", line 58), proposed:**

> **A later trial of a responsibility already tried.** When an earlier trial of the same
> responsibility was refuted as registered, or was inconclusive or incomplete, a later trial may
> be made for it. That trial tries the candidate to be placed, at the blobs to be placed, under a
> preregistration of its own, written and reviewed before it runs. The preregistration lists every
> earlier refutation and every Incomplete of that responsibility, quoted unchanged with its
> source. For each one, it states the prediction of the later trial that decides the same
> property, by a rule no looser than the earlier one. It may state that a property stays outside
> the result's boundaries only when that property is not part of the responsibility being added
> (R0). A later trial changes no earlier verdict. Each later trial of the same responsibility
> needs the maintainer's approval before it is registered. The incubation record lists every trial
> of the responsibility, the earlier ones included. The unit rests on the later trial only when
> that trial's verdict, as a whole, holds as registered, or when its preregistration fixed a
> verdict per property in advance and that verdict holds for every property the unit claims. A
> reading per unit or per property made after the result does not count.

**What a placement would then need.**

- **Conditional on Q1 (§4).** "No fourth registration" is a rule fixed in advance by trial 6's
  third registration (T6/CONFIRMATION-3.md:272-281, "D6. Completion rule"), not only a
  restatement of the decision. A "trial 7" of E′'s blobs with fixed tools would be, in substance,
  a fourth registration of trial 6. It will not be made. Option A applies only if the maintainer
  answers Q1 by allowing a trial of a candidate that is not E′.
- A new trial, approved by the maintainer before it is registered, of the exact product blobs.
- Its preregistration carries every refutation and Incomplete of trials 4, 5 and 6, the six
  critical pairs among them (T6/ANALYSIS-2.md, table "The pairs").
- Its whole verdict holds as registered (or its preregistered per-property verdicts do), and an
  independent review names its commit.
- The record keeps trials 4 to 6 in full, with their verdicts.
- The placing pull request still meets every criterion at its own revision (Policy:90).

**How refutations stay visible.** Every earlier verdict is quoted in the new preregistration
and kept in the record. A property of the responsibility being added that the new trial does not
decide is not placed (R0). Only a property outside that responsibility may be named as outside
the boundaries.

**Laundering risk.**

- A new trial could be designed to be easier than the one it follows.
- Mitigation: the preregistration must state, for each carried refutation, that its own rule for
  the same property is no looser. That is the standard #863 already set for trial 6 against trial
  5 ("nothing in it is looser than trial 5"). The reviewer confirms it.
- A second risk is repeated trials until one passes. Mitigation: each later trial needs the
  maintainer's approval before it is registered, and the record shows the count and the order of
  the trials.
- A third risk is reading the new verdict per unit after the result. Mitigation: only the whole
  verdict, or per-property verdicts fixed in the preregistration, count.

**What the maintainer must decide.**

- Q1 (§4): whether a new trial of a product candidate that is not E′ is allowed. A trial of E′'s
  blobs is not offered: it would be a fourth registration in substance.
- **What "not E′" means.** A changed byte does not make a candidate "not E′". Whether a candidate
  copied or adapted from E′ is in substance E′ is decided by the maintainer under Q1, on the diff
  that D's text requires to be disclosed (copied, adapted or written anew, with blobs). It is not
  decided by name or by blob.
- Which candidate is "the product candidate": #828's head (`eb2b02f`), or another candidate that
  the maintainer has found not to be E′ in substance. A head that carries E′ is not a candidate of
  option A.
- Whether the precedent of unit 3 (Rec:357-361) is to become this rule.

### Option B: scope the placed unit so that it excludes the refuted parts

**Text change (Policy, Incubation, paragraph "Trial", line 58), proposed:** replace "its
findings change the result or are written into its boundaries (`common.boundaries`)." with:

> its findings change the result or are written into its boundaries (`common.boundaries`). A
> finding is written into the boundaries when the unit's `scope` names the property as not
> claimed, the documentation of the declarations it concerns says the same where a user reads it,
> and the mapping marks each theorem about that property as not backed by a trial. A property that
> the code implements but that is outside the boundaries is not claimed, and no consumer relies on
> it. Rule R0 applies: a finding about the responsibility being added is never written into the
> boundaries.

**What a placement would then need.**

- For #853, this option leaves almost nothing to place. The refuted predictions are what the
  changed sentence states (#853).
- The option fits the later update of `Select` and the `Offer` unit instead. Each would claim only
  what a trial decided, and name the rest as not claimed.
- `common.boundaries` still needs the maintainer's attestation (Policy:193, 327).

**How refutations stay visible.** Each refuted property is written into the unit's `scope` and
documentation as not claimed, and cited to its trial.

**Laundering risk.**

- The code still behaves as before, while the claim is quietly dropped. A consumer could rely on
  behaviour that nothing claims.
- Mitigation: the not-claimed statement is placed in the documentation of the declaration, and
  the reviewer checks it.
- A second risk is rewording a refuted property until it looks like a different one.
  Mitigation: the statement cites the refuted prediction verbatim.

**What the maintainer must decide.**

- Which properties of the later units are part of a responsibility being added (R0), and which
  may be named as not claimed.

### Option C: keep research verdicts and placement evidence apart, explicitly

**Text change (Policy, Incubation, paragraph "What a record is not", line 90), proposed
addition:**

> A trial's verdict under its own preregistration (holds, refuted as registered, incomplete) is a
> fact of its record, not evidence for or against a criterion of the unit placed, except where R0
> and the rule on research implementations block a placement, and it is never
> an outcome of an assessment. It is quoted unchanged in the record's item "Results", and in the
> placing pull request beside the assessment. The independent reviewer confirms that each such
> verdict is quoted. Condition 4 of [Before 0.1](#before-01) is about the outcome of the
> assessment; a pull request that relies on a refuted or incomplete trial says so in its first
> paragraph, and a reviewer that cannot tell whether a refutation concerns the unit placed treats
> it as a finding about the responsibility being added, so it blocks the placement; only the
> maintainer may decide that the refutation does not concern that responsibility. Rule R0 applies: no attestation of `common.boundaries` accepts a
> finding about the responsibility being added.

**What a placement would then need.** The same criteria as today, plus the quoted verdicts, and
the maintainer's attestation of `common.boundaries` naming them.

**How refutations stay visible.** Every verdict is quoted in two places, and the reviewer
confirms it. `common.boundaries` is left unknown until the maintainer attests it.

**Laundering risk.** This is the highest of the four options. Making explicit that a research
refutation is not an assessment refutation can be read as "a refutation never blocks". It must
therefore come with the attestation requirement and with A or D. It must never be the only
change.

**What the maintainer must decide.**

- Whether the maintainer's attestation of `common.boundaries` is the place where a research
  refutation about something *other than* the responsibility being added is accepted as a
  boundary. Whether a refuted trial alone satisfies Policy:287 is not left open: R0 answers it,
  no.

### Option D: a refuted research implementation may inform the product, but is not placed

**Text change (Policy, Incubation, after "No second trial in this repository", line 92),
proposed:**

> **Research implementations.** An implementation that a trial tried, under a hypothesis that was
> refuted or left incomplete, is not placed on the strength of that trial. A later candidate may
> use what it showed as prior work (`common.prior-work`). The record states, under "Licence and
> provenance", whether each placed file was copied, adapted or written anew from it, with the blob
> of each. Under "Mapping", it lists the research implementation as tried and not placed, with its
> verdict. A placed file whose blob equals a file of the research implementation is that
> implementation, and its trial's verdict is its trial's verdict. Whatever the blob, the boundary
> that a refutation marks (the property not shown, and the kind of evidence that failed) attaches
> to every later candidate of the same responsibility, until a trial of that candidate decides the
> property as registered (R0). An inherited refutation, by blob or by responsibility, blocks the
> placement of what it is about: it is not only a fact of the record.

**What a placement would then need.**

- E′ stays research.
- The product candidate has its own trial (as in option A), or it claims only what an earlier
  trial of its own blobs decided (as in option B).
- E′'s theorems and results are cited as prior work.

**How refutations stay visible.** E′'s verdicts stay attached to its blobs, and their boundaries
attach to the responsibility, so changing a byte does not shed them.

**Laundering risk.**

- A product could copy E′ with cosmetic changes to escape its verdict. Mitigation: the boundary
  attaches by responsibility, not by blob, and the blob and diff disclosure is checked by the
  reviewer.
- Option C says a verdict supports or opposes no criterion, so an inherited refutation could stop
  nothing. Mitigation: the last sentence of D's text makes it block the placement of what it is
  about.
- A product could cite E′ as support rather than prior work. Mitigation: `common.prior-work` is
  judged and is not `common.semantic-assurance`.

**What the maintainer must decide.**

- Whether E′'s five theorems may be carried into a product candidate. If they are, trial 6's
  refutation blocks that candidate, and no later trial of E′'s blobs is made (Q1).

---

## 4. Recommendation and the smallest next step

**Recommendation.**

- Adopt **R0, D and A together**, with the paragraph of **C** as a cross-reference inside the same
  policy change. Take **B** only for the later units (the update of `Select`, and `Offer`), not as
  the way to place #853.
- **Reasons.**
  - D fixes the status of E′ that the maintainer already decided, so it does not have to be
    decided again for each case.
  - A gives the product candidate a route that needs no reinterpretation and no exemption. It
    follows the precedent of unit 3 (Rec:357-361).
  - C closes the two-way confusion of §1.3 items 1 and 4, but only next to R0 and the attestation
    requirement.
  - R0 makes sure that none of the options accepts #853's refuted core as a boundary.
  - B alone would bound away the extension itself (§1.3 item 3).
- **None of these loosens a criterion.** Each adds a duty to quote, carry over or disclose.
- **What this does not settle.** Whether a mutation-based catch rule should become a placement
  criterion stays a separate question, as #853 says.

**Smallest next step: no merge, no exemption, no registration.**

1. **The maintainer answers two questions.**
   - Q1: "no fourth registration" is fixed in advance (T6/CONFIRMATION-3.md:272-281), and a trial
     of E′'s blobs will not be made. Is a new trial of a product candidate that is *not* E′
     allowed, each such trial with the maintainer's approval before it is registered? If not,
     option A is closed and #853 stays a Draft.
   - Q2: in #853's "until a trial holds", is "holds" meant in the research sense (the verdict) or
     in the sense of Policy:81 (incubation)?
2. **An agent drafts the "carried boundaries" list**, for the maintainer to review. It holds
   every refutation and every Incomplete of trials 1 to 6 that concerns
   `realization-selection/select` or own requirements, each quoted unchanged with its file and
   line. This is the list that R0 and options A to D all need.
   - It changes no record and registers nothing.
   - It is put in a comment on the draft pull request #863, or as a new file on that research
     branch. Nothing on `main` changes.

Nothing in this file is placed, registered or attested.
