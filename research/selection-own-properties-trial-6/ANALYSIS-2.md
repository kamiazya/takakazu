# Trial 6: what the evidence is, what is missing, and the routes that remain

Analysis of existing records only. Nothing here is a run, a registration, an amendment or a
verdict. No Lean was elaborated for this file, and no registered row was evaluated.

**Decisions in force (the maintainer, 2026-12-22), applied as given:**

- The design direction is approved: the selection is responsible for the candidate's own
  requirements.
- Run 1's formal refutation stands, and so does every confirmation's Incomplete (or lapse).
- Run 2's 168 passes are reference material only.
- There is no merge, no criteria change, no exemption and no fourth registration.
- Nothing is resolved by reinterpreting research results.

**Notation.**

- `T6` is `research/selection-own-properties-trial-6/` on `claude/select-own-properties` at
  `0393365`.
- `Sel′` is `Evidentc/Realization/Select.lean` at E′ (`b64ae72`).
- `PR` is `T6/PREREGISTRATION.md`; `C3` is `T6/CONFIRMATION-3.md`.
- `Policy` is `docs/placement-policy.md` and `Accept` is `docs/experiment-acceptance-policy.md`,
  both at `origin/main` = `fee578c`.
- Line numbers are those of these files at these commits.

**Labels.** Each item carries one of these:

- **[F]**: a fact, with its source.
- **[I]**: an inference, an analysis by reading. It is no evidence under any registered rule.
- Evidence is labelled in addition:
  - **formal**: run 1, the registered run;
  - **supplementary**: run 2, post hoc and descriptive;
  - **partial**: printed by an Incomplete confirmation run before its stop. Under that
    registration's rules it is not judged and is not a result.

---

## (a) The six critical pairs: what each needs, what exists, what is missing

### What every pair needs under the registered rules [F]

A pair is caught only if conditions 1 to 5 all hold (PR:745-756):

1. the mutant library does not build;
2. each theorem named is in ES's error set;
3. each negation theorem elaborates on at most `propext`, `Classical.choice` and `Quot.sound`;
4. IS passes for each theorem named, and the wrapper's identity check passes;
5. each selectivity theorem and its "value differs" theorem elaborate, and the negative control
   of selectivity passes.

**The outcome follows from which condition fails.**

- If condition 2, 3 or 5 fails, the pair is NOT CAUGHT, which is stricter than Incomplete
  (PR:764).
- If condition 4 or an instrument self-test fails (tool E, the classifier, ES, IS), the pair is
  Incomplete (PR:766-767).

**What `judge.py pairs` reads, and from which steps.** The tool also treats these as conditions
on every pair (`T6/tools/judge.py:254-275`):

- the statuses `toole`, `classifier` and `es`, from the self-test steps;
- IS, from `out/Ep/meta.txt` (comb Ep);
- `ep_remote`, `t6spec_blob` and `identity.txt`, from integrity;
- `b2`, from comb Ep;
- `out/Ep/trial-axioms.txt` and `trial-errset.txt`, from comb Ep;
- `out/<k>/{applied,built,errset.txt}`, from the mutation steps.

### The pairs

| Pair | Theorems named | Negation theorems (PR:642-647) | Selectivity theorems (`judge.py:57-62`) |
| --- | --- | --- | --- |
| (L6, P3) | T3x | N6_P3x | Sel_T3x (+differs) |
| (L6, P4) | T4a | N6_P4 | Sel_T4a (+differs) |
| (L6, P8) | T8 | N6_P8 | Sel_T8 (+differs) |
| (L7, P4) | T4a and T4b | N7_P4a, N7_P4b | Sel_T4a, Sel_T4b (+differs) |
| (L8, P3(c)) | T3x and T3m | N8_P3c_about, N8_P3c_bare | Sel_T3x, Sel_T3m_M6, Sel_T3m_M7 (+differs) |
| (L8, P8) | T8 | N8_P8 | Sel_T8 (+differs) |

Every pair also needs the shared negative control of selectivity: `StmtEq_product`,
`NStmtEq_X1`, `NStmtEq_M6` and `NStmtEq_M7`.

### Evidence, condition by condition (the same for all six pairs, except the names) [F]

| Condition | Formal (run 1, `T6/results/52eec87.log`) | Supplementary (run 2, `ad89026.log`) | Partial (registrations 2 and 3) |
| --- | --- | --- | --- |
| 1. the mutant does not build | **holds** for L6, L7 and L8 (log 699-893; the error sets have 9, 9 and 7 declarations) | holds | printed for L6, L7 and L8 in both partial logs |
| 2. in the error set, with ES fit | **holds**: "in the error set: T3x", and so on, for every named theorem (log 1105-1153); ES self-test PASS | holds | printed |
| 3. the negation theorems elaborate | **not shown**: "N6_P3x NO", and so on. `OfferTrial/T6.olean` was not written (RUN1.md:27-38) | all elaborate (RUN2.md:33-38) | printed as PASS (for example `8abcd30.partial.log:526,533`; `f809184.partial.log:530,537`) |
| 4. IS, and the wrapper identity | wrapper identity **PASS** (log 101-107); IS **fail** ("instrument is: fail"), since `mains/T6Meta.lean` imports the failed module | pass (log 673-693) | IS controls printed as PASS |
| 5. selectivity and its negative control | **fail**: "the negative control of selectivity FAILS" (log 1096) | pass (log 1249) | `NStmtEq_*` printed as PASS |
| global: tool E, the classifier, B2, E′ on the remote, the specification's blob | all PASS (log 46-176; "B2: pass", log 1097) | pass | printed |

**The formal outcome.** All six pairs are **NOT CAUGHT** (log 1098-1153; RUN1.md:18-20). The
cause is that conditions 3 and 5 failed through the build failure, which is a defect of the trial
code (`maxRecDepth`), not evidence about the theorems (RUN1.md:36-40). That outcome stands.

**Analysis [I].** Run 1 already gives formal evidence for conditions 1 and 2, for the wrapper half
of condition 4, and for every global condition. The missing part is the same for all six pairs.
No completed registered run has observed these:

- the six pairs' negation theorems (condition 3);
- IS (condition 4);
- the selectivity theorems and their negative control (condition 5).

They live in one build: comb Ep's trial package together with `mains/T6Meta.lean`. Run 2 and both
partial logs printed them as passing, but none of these is formal evidence. Under the decisions
in force, no further registration can supply it. The gap therefore stays a gap and is reported
as one; it is not closed.

---

## (b) Which theorem catches which mutation, and why (from the statements)

### Why every one of the five breaks under every mutation [F]

Each of the five proofs reaches the definition's body by `change` or `show` with the literal term
`c.own ++ p.map (Selection.retarget c.subject)` (Sel′:1784, 1792, 1803, 1814, 1825). The
proof-style rule requires that (PR:214-216). Under any mutation, that `change` no longer type
checks. So all five are in every mutant's error set, as observed: in run 1 and run 2 they are in
the error set of L6, L7, L8, K1, K2 and K3.

**Analysis [I].** Condition 2 is therefore met by construction, whether or not a statement is
false. Only conditions 3 and 5 tell **F** (the statement is false, shown by a negation theorem)
apart from **B** (the statement is true, and only its proof breaks).

### The mutations and the inputs [F]

The mutations (PR:523-530):

| Mutation | `Candidate.profile` becomes |
| --- | --- |
| L6 | `p.map rt` |
| L7 | `p.map rt ++ own` |
| L8 | `own.map rt ++ p.map rt` |
| K1 | `own.reverse ++ p.map rt` |
| K2 | `own.filter (·.subject.isSome) ++ p.map rt` |
| K3 | `own ++ own ++ p.map rt` |

Here `rt` stands for `retarget c.subject`.

The inputs:

- `Assurance.failing` is a filter (PR:676-677). So the failing list distributes over `++`.
- `r3c` states no subject. `k3cAbout` states the subject `sx`, and `k3cBare` states none (trial
  4's `S.lean:260-265` at `92b53fd`).

### The classes, derived from Stmt_j (PR:280-297) [I]

These derivations agree with the registered table of expected classes (PR:667-673) and with the
negation theorems in `T6/OfferTrial/T6.lean:299-387`.

| | L6 | L7 | L8 | K1 | K2 | K3 |
| --- | --- | --- | --- | --- | --- | --- |
| **T3x**: an unsatisfied own requirement excludes | **F**: own is dropped; with `p0` the verdict is `met` (N6_P3x) | B: membership survives the swap (Sel_T3x proves it) | **F**: the retargeted `r3c` is met by `k3cAbout`, while the unretargeted one is not (N8_P3c_about) | B: membership survives reversal | **F**: `r3c` is filtered out (NK2_T3x) | B |
| **T3m**: all satisfied gives `met` | B: fewer requirements (Sel_T3m_M6) | B (Sel_T3m_M7) | **F**: the unretargeted `r3c` is met by `k3cBare`, while the retargeted one is not (N8_P3c_bare) | B | B: fewer requirements | B |
| **T4a**: failing own is a prefix | **F**: `[r4]` is not a prefix of `[rA', rB]` (N6_P4) | **F**: `[r4]` is not a prefix of `[rA', rB, r4]` (N7_P4a) | **F** in the case "T4a under L8" (N8_T4a, which serves no pair) | **F** with two failing own requirements, by their order (NK1_T4a) | **F** (NK2_T4a) | B: the prefix is still `failing own` |
| **T4b**: failing `p` is a suffix | B: the failing list *is* failing `p` (Sel_T4b) | **F**: `r4` follows (N7_P4b) | B: still the suffix | B | B | B |
| **T8**: no exclusion means own is met | **F**: `r3` is unchecked (N6_P8) | B: membership (Sel_T8) | **F**: as for T3x (N8_P8) | B | **F** (NK2_T8) | B |

**Reading the table.**

- For L6 and L7, the critical pairs name exactly the F cells of the mutation's column. For L8,
  T4a is also F (N8_T4a), but L8 serves no P4 pair, so it counts for none (PR:683-686).
- (L7, P4) and (L8, P3(c)) each name two theorems, and both must be F.
- (L6, P3) counts only through T3x. Trial 5's path through N6-P3 is recorded, but never counts on
  its own (PR:653-655).
- The B cells are the selectivity side: the theorem stays true for a profile that differs from
  the specification. Condition 5 needs that, so that a pair cannot be caught by a restatement.
- T4a is F under all five of L6 to K2, which is why Sel_T4a (under X1) and the `StmtEq` negative
  control exist (PR:683-686).

**Two limits [F].**

- **K3.** No theorem is F under K3, and no negation theorem is registered for it. Its column is
  hand-computed and unverified (PR:675-681). The registered K3 analysis never ran (registration
  3 did not reach `postrun.sh`), so this file does not check it either.
- **What "false" refers to.** "F" is shown about the wrapper copy `factsVia profileMk`. It is tied
  to the mutant by the text identity check of the body (PR:321-325, PR:532-536), not by a build
  of the mutant.

---

## (c) Can the scope be narrowed while the criteria stay unchanged?

### What the six pairs logically need [F, from `run.sh:34-48` and `judge.py`]

- **Needed:**
  - integrity: `ep_remote`, `t6spec_blob`, wrapper identity;
  - the tool E, classifier and ES self-tests, which count as global instrument conditions;
  - comb Ep: the trial package, B2, `meta.txt` for IS, the axioms;
  - mutation L6, L7 and L8;
  - pairs.
- **Not read by the judgement of the six pairs:**
  - comb main, p2c, p41, p1 and p1b;
  - mutation K1, K2 and K3, which are descriptive;
  - extra-axiom;
  - `mutate-selftest`, which is not among the instruments of PR:766;
  - cache-return.

**Analysis [I]. What a narrower registration (integrity, the tool E, classifier and ES self-tests (not `mutate-selftest`), comb Ep, L6 to L8,
pairs) could and could not conclude:**

- **Could conclude:** whether the six critical pairs are caught under conditions 1 to 5 as
  registered, for the fixed trial code at `ad89026`. That is part (a) only.
- **Could not conclude:**
  - "S holds". The verdict needs part (b) as well (PR:820-836): P1′ and P1b′ (comb main, p1,
    p1b), P2(c), P41 and the extra axiom. K1 to K3 are descriptive and change no verdict
    (PR:709; Amendment 0 decision 2, PR:1078), so they are not needed for S either.
  - Anything about run 1. Run 1 stays refuted.
  - Anything about the held-out K1 to K3.
- **Must not change:** keeping tool E and the classifier in the instrument set is part of the
  rule, not of the scope. Dropping them would be a criteria change.
- **Saves little time.** With a warm cache, the full run took 3 to 4 minutes (C3:373; results/CONFIRMATION-2-RUN.md:29).
  Cold, the excluded steps are mainly K1 to K3 and extra-axiom, about 45 to 50 minutes. The
  three needed mutation steps still cost about 36 minutes, and comb Ep about 13.5 minutes
  (results/CONFIRMATION-3-RUN.md:52-63).

**The cause of the incomplete runs was the missing cache, not the scope.** Any narrower
registration is a new registration. That is outside the decisions in force, so this is recorded
only, as an option for the maintainer for a later trial.

---

## (d) Making the pre-run checks and the run provably use one configuration

### Facts [F]

1. **The gap.** C3:426-428 gave `TRIAL_CACHE_HOME` and `TRIAL_TMPDIR` as a prefix of the
   `prerun.sh` command only. `run.sh` ran without them (results/CONFIRMATION-3-RUN.md:34-43).
2. **Silent degradation.** `check.sh` reads the variable from its own environment
   (`check.sh:81`). When it is missing, it prints `cache: no TRIAL_CACHE_HOME; building without a
   cache` and continues (`check.sh:82`): it prints that line and degrades rather than refusing.
3. **The fresh-clone test missed it.** That test ran `prerun.sh` only, never `run.sh`
   (results/CONFIRMATION-3-RUN.md:42-43).
4. **The scripts are pinned.** `run.sh` and `check.sh` are pinned by SHA-256 (C3:47-50). A fix
   belongs to a future trial's harness, or to a launcher outside the pinned files.

### Design (for future trials; not a proposal to register again)

1. **One configuration file, `run.env`, in the registration.** It holds `KEY=VALUE` lines from a
   fixed allowlist:
   - `TRIAL_CACHE_HOME`, `TRIAL_TMPDIR`, `LC_ALL` and `LEAN_NUM_THREADS`;
   - `HOME` and `PATH`, which elan and `lake` need (`check.sh:38` adds `$HOME/.elan/bin`);
   - `CACHE_MANIFEST_SHA256`, `REQUIRE_CACHE=1` and `TIME_BUDGET_MIN`.

   Its SHA-256 is pinned in the registration's table.
2. **One launcher, `confirm.sh run.env`.** It is the only command the procedure gives.
   - It starts a clean environment: `env -i HOME=… PATH=…` plus the file's lines.
   - It runs `prerun.sh` and then `run.sh` in that environment, as one process tree. The operator
     never retypes a variable.
3. **`prerun.sh` writes a stamp.** After `PRERUN: PASS`, it writes `.work/prerun.ok` with:
   - the digest of `run.env`, and the effective `HOME`, `PATH` and `lean --version`;
   - the HEAD commit;
   - the cache manifest's SHA-256;
   - the time.
4. **The first lines of `run.sh` (and the preamble of `check.sh`) re-verify, before any outcome
   line.** They:
   - recompute `run.env`'s digest and compare it with the pin and with the stamp;
   - require each variable of the file to be set to the same value in the environment;
   - require HEAD to equal the stamp;
   - with `REQUIRE_CACHE=1`, require `TRIAL_CACHE_HOME` to exist with the manifest digest of the
     stamp (it takes seconds for 992 files).

   On any mismatch they exit with a distinct code (for example 4) and print `REFUSED: …`. This is
   a refusal to start, which yields no outcome row, as the pre-run checks do.
5. **No fallback.** Under `REQUIRE_CACHE=1`, `cache_to` refuses instead of "building
   without a cache".
   - Copying the cache per step (`cp -a`) instead of moving it would keep the registered cache
     intact after a stop, but it costs about 126 MB per copy (C3:150). Free disk was about 1.5 GB, and
     `check.sh` stops below 350 MB (`check.sh:127-135`). So either use a reflink where the file
     system supports one, or keep the move and make the launcher return and re-verify the cache
     after a stop. The registration must state the disk budget of whichever it chooses.
   - The log's header prints the digest of `run.env` and the effective values, and the post-run
     check compares them.
6. **The pre-registration test runs the whole chain.**
   - It runs `confirm.sh` in a fresh clone up to `run.sh`'s preamble: a `--preflight-only` mode
     that runs no step.
   - Negative controls must be refused: one missing variable, one changed value, a changed
     `run.env`, and a stamp from another commit.

### The lesson about the time limit [F, then I]

**[F] What happened.**

- The 60-minute limit was the operator tool's. It was chosen from the registration's estimate of
  5 to 15 minutes, which assumed the cache (results/CONFIRMATION-3-RUN.md:44-48).
- Cold steps took about 16 minutes up to p1b, and about 12 minutes per mutation
  (results/CONFIRMATION-3-RUN.md:52-63).
- Registration 2 was more than 85 minutes into its run, inside K3, when the machine restarted.

**[I] Lessons.**

- **Measure a cold bound.** Register a *measured* upper bound for a cold run (about 16 + 6 × 12 +
  extra-axiom, so about 100 to 110 minutes), not only the warm estimate. Require every
  supervising limit to exceed the cold bound.
- **Run detached.** Start the run detached from any tool's time limit (`setsid`/`nohup`, or a
  systemd unit), with the registered `TIME_BUDGET_MIN` as its own limit. A heartbeat file shows
  the current step.
- **Make the launch part of the procedure.** State how the process is started and supervised in
  the registered procedure, as the cache is.

---

## (e) The shortest path to the product under the current placement rules

### Facts about the rules [F]

- **The acceptance policy does not decide this change.**
  - `Accept` covers changes to `experiments/`, and is report-only (Accept:5-7).
  - A path under `Evidentc/` is class X (Accept:102).
  - Acceptance is not placement (Accept:28).
- **#853 is kind 5b.** It changes the responsibility of the placed unit
  `realization-selection/select` (Policy:287). It is therefore not an update: it is "a change to
  the policy, approved on its own" (Policy:272, 300), and it is not delegated before 0.1
  (Policy:329).
- **The trial it needs.** "A trial of the extended responsibility, as for a new result"
  (Policy:287).
- **A refuted trial is still a trial.** "A trial whose hypothesis was refuted, or which was
  inconclusive, is still a trial: its findings change the result or are written into its
  boundaries" (Policy:58).
- **When incubation holds.** It holds when a record has a trial with these items: location,
  results, reproduction, independent review, mapping, licence (Policy:66-81). A record meets no
  criterion. Every criterion, `common.semantic-assurance` (proven) among them, is assessed at
  the placing revision from this repository's library evidence (Policy:90, 189-203).
- **#853's own condition.** #853's body says "Until a trial holds, this pull request stays a
  Draft" and returns the case to the maintainer. That is #853's own condition, not a sentence of
  the policy.
- **The current incubation record.** `docs/incubation/realization-quality-selection.md` lists "a
  use's own requirements" and `Offer` as not incubated (lines 289-292 at `fee578c`).
- **What #828 changes.** It changes `Select`, `SelectControls` and the `Select` shard. It adds
  the public field `Candidate.own`, changes `Candidate.profile` (`own = []` keeps the old
  meaning), and restates `facts_claims_perm`, `selectWith_claims_perm` and
  `realizesAbout_as_written` with an added hypothesis. It also adds the new modules `Offer` and
  `OfferExamples`, which have no unit.
- **Kinds 3 to 6** are at Policy:284-288:
  - restated theorems are allowed only in 5a, keeping the old guarantee;
  - a new responsibility is kind 6, a new unit;
  - one pull request changes the file of at most one unit (Policy:296).

### The path, in order [I, each step derived from the facts above]

1. **#853, the 5b scope sentence (maintainer).** The maintainer approves it as a policy change.
   Its trial evidence is trials 4, 5 and 6. Their verdicts would be written as they are:
   - trial 4 and trial 5 refuted;
   - trial 6 refuted (run 1);
   - the three confirmations, one lapsed and two Incomplete;
   - run 2 as supplementary.

   The findings go into `common.boundaries`. Among them:
   - the multiplicity of own requirements, which the five theorems do not state. The registration
     states this by hand (PR:675-681), and run 2 observed it descriptively (RUN2.md:33-38); run 1
     did not build NCOR_K3, and no formal run checked it;
   - the wrapper-based nature of the negations.

   **Whether a refuted trial suffices is the maintainer's decision (see below).** Policy:58 does
   not require the hypothesis to hold, but #853 set the stricter condition itself. If the
   maintainer keeps that condition, no path exists under the decisions in force, because no
   further registration is allowed. Choosing between the two readings is the maintainer's
   decision, not a reinterpretation of the results: either way the refutation stays recorded as a
   refutation.
2. **Adopt E′ or not (maintainer).** This was deferred to "after seeing the trial's results and
   diff" (PR, Amendment 0, decision 1). If E′ is adopted, its `Select.lean` blob must be carried
   unchanged (PR:84-86), and #828's head needs a new review.
3. **The Select update, against the new reference.** It would be delegable before 0.1 if every
   condition held. **Under the current decision (no merge), it stops here.** This is one pull request that changes only `select.json`. Its kinds:
   - the field and its theorems: kind 4;
   - `Candidate.profile` and the three restated theorems: kind 5a, each listed with its statement
     at the base and at the head, and with the old guarantee kept for `own = []`;
   - if adopted, the five E′ theorems: kind 3, or possibly kind 4. They state what the new field
     `own` does, and kind 4 covers "a new public … structure field … with the theorems that state
     what it does" (Policy:284-285). Which reading applies is a question for the reviewer and
     the maintainer.

   Its conditions:
   - CI is green;
   - an independent review names the head;
   - the `placement report` for that head adds no new gap (Policy:295; Before 0.1, Policy:308-326).

   The incubation record gains trials 4 to 6 by route 3:
   - the full SHAs, kept reachable by #850, #855 and #863;
   - the results with their statuses, refuted included;
   - the reproduction command;
   - the review links;
   - a mapping of each new or restated theorem to its trial declaration.

   The reviewer confirms that each part of the extended meaning was tried. A dropped guarantee
   would be a retirement, which goes to the maintainer.
4. **`Offer` and `OfferExamples`, a new unit (kind 6).** It would be delegable if it added
   exactly one unit, but **under the current decision (no merge), it stops here too.** If E′ is
   adopted, the unit 5 (`Offer`, `Feasible`) mapping must be redone by a later trial (PR:81).
   With no further registration allowed, that trial cannot be run now, so step 4 is blocked
   until the maintainer decides otherwise.
   This is a separate pull request. It needs its own incubation entry, since `Offer` is listed as
   not incubated. Trial 4 tried derived candidates (#850), and the mapping must say so.

### Steps that need the maintainer [F/I]

- approving #853, and deciding whether trials 4 to 6, as recorded, are its trial;
- adopting E′ into #828;
- any retirement, or any pull request that changes more than one unit's file;
- whether trial 6's results, with the independent review of its results that PR:45 requires, are
  accepted as the review item of the record.

- adopting E′ also means unit 5's mapping is redone by a later trial (PR:81). Under the
  no-more-registration constraint that trial cannot be made, which blocks step 4;
- `common.boundaries` is a judged criterion (Policy:193). An agent may write only its reading,
  and the criterion stays unknown without the maintainer's attestation (Policy:327);
- where a theorem marked changed or new falls outside what a trial tried, a further trial is due
  (Policy:86). That would block steps 3 and 4 under the current constraints, so the reviewer's
  finding on coverage goes to the maintainer.

Steps 3 and 4 are within the delegation of Before 0.1 only under Policy:308-326. That includes
condition 4 (Policy:319): nothing whose assessment shows a refutation is placed under the
delegation. "Refutation" there is an outcome of the placement assessment (a criterion refuted by
valid evidence). It is not the research verdict of a trial, and the two must not be confused in
either direction. Under the current decision (no merge), neither step proceeds.
