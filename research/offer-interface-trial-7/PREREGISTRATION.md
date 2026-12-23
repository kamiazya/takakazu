# Preregistration (DRAFT): trial 7, the rebuilt offer interface against an independent reference

Status: **CLOSED, could not be registered** (2026-12-23). The one approved re-estimate of the
resources found that run 1 cannot fit the 60-minute limit (`p1c-2/RESULT.md`), and the maintainer
closed the trial as not registrable. The trial was never registered and never run, so this is
neither a refutation, a confirmation nor an Incomplete verdict of a formal run. The verdicts of
trials 4 to 6 stand. No further change of the estimation method, of the limits, or of the targets
for re-registration is approved, and trial 8 is not registered. Every record of this trial is kept
for reuse: the candidate F, the independent specification (`spec/`), this preregistration, the
trial code (`p3/`), the calibration and re-estimate (`p1c/`, `p1c-2/`) and the independent reviews.
The text below is unchanged.

Earlier status: **DRAFT, not registered.** The maintainer approved registration and execution on
2026-12-23 (D10), with F = `49b2f4250ec34c67722acd4ef473ab8b8286e6da` as the candidate and this
reviewed draft as the plan; the public interface and placement are approved only after the
results, and a model and contract field in the generation record is a separate design question,
not part of this candidate. Before registration (P4) the maintainer asked that six things be
confirmed: the disclosure of the differences from E′ and what is reused (`D1-DISCLOSURE.md`,
input to D1); the commit and environment fixed (P1, P1c); the match of the implementation and this
file (section 5.4.1, re-checked in P3); the verdict and refutation conditions fixed (section 8);
the resources and procedure (P1c); and the records of earlier trials kept unchanged (section 1.1).
The refutations and Incomplete verdicts of trials 4 to 6 are not changed. No other audit of the
same code stands in for this trial's verdict. After registration, no verdict condition is changed,
no target is split after results are seen, and no condition is relaxed to avoid a refutation.

This file was drafted and reviewed before this branch existed and is moved here unchanged except
for this status paragraph and the two lines of section 11.4 that recorded approval as pending. Nothing in this file is a result, a
verdict, a reading of a judged criterion, an attestation or an amendment of any earlier trial; the
checks reported in sections 1.3, 3 and 5 are read-only text and ancestry checks of git objects,
and no build, mutant or trial step was run.

## 0. Order of work, and when the trial begins

| Phase | What happens | Trial begun? |
| --- | --- | --- |
| P0 Review | This file is reviewed by an independent reviewer (one that wrote none of it). | no |
| P1 Freeze | Only after the rebuild reaches the generation step (D2). The candidate commit F is recorded by its full 40-hex id, its tree id and a blob table. From then on the candidate under test cannot change. | no |
| P1c Calibration | Resource estimate and harness health check on inputs independent of the targets (section 7.2). Its results may set the resource bounds. | no |
| P2 Specification | `SPEC.md` is written (section 4.1) and its SHA-256 recorded. | no |
| P3 Fixed texts | Committed, each with its SHA-256 recorded: every mutant replacement text (A7's included), the trial copy of `mutate.py` and its diff, every statement `Stmt`, every negated proposition with its inputs, every selectivity definition, the grid and its input and output formats, the resource options (`maxRecDepth`, `maxHeartbeats`), the trial code, and the readiness record (section 7.2). Nothing of these changes afterwards. | no |
| P4 Registration | The commit that adds Amendment 0 (the values of P1 to P3 and the maintainer's decisions). | no |
| P5 Phase M | The mutants are generated from the fixed texts and build-checked, and the wrapper copies are elaborated (section 5.3). **The trial begins with the first mutant build or the first elaboration of any wrapper copy, whichever comes first.** | **yes** |
| P6 Reference | The reference is written blind from `SPEC.md` and the fixed formats only (section 4.2); its SHA-256 is committed before any grid output. | yes |
| P7 Run 1 | The registered run. | yes |

**Once the trial has begun**, everything is recorded and published with the trial's record: the
Phase M table, each build, and every later step. A trial that stops after it began is recorded
as **Incomplete**, or as **refuted** where a critical row was already decided against H7; it is
never recorded as nothing, and it is never withdrawn by not running the later phases. Before P5,
a step that cannot be completed as written stops the work; nothing has been observed, and the gap
is returned to the maintainer.

---

## 1. Why this trial, and what stays on record

### 1.1 The earlier trials of the same area, quoted unchanged

These verdicts stay as recorded, every one, including those that hold. This trial does not
re-read, re-judge or narrow any of them, and no result of them enters a verdict here.

| Trial | Candidate | Question | Registered verdicts, as recorded |
| --- | --- | --- | --- |
| 4, "Trial: derived candidates and their own requirements" (#850) | S at C1 `140d63b` (`Candidate.profile = c.own ++ p.map (retarget c.subject)`); the earlier offer drafts at C2 `5033e80` and C6a `c97b816` | P1-P32, per unit | S (`realization-selection/select`): **Refuted as registered** by the controls ("M7 and M8 do not build, and under Amendment 2 ... they count as not caught"; "P1 is incomplete (tool E's self-test)"). Unit 5 offers (O): **Holds** at C2 and **Holds** at C6a. The feasible path (F): **Holds**. Integration P26-P32: confirmed or not as worded, none critical. P25: holds (context) |
| 5, "Trial 5: own requirements at the head of #828, and unit 5 at later heads" (#855) | S at E = `eb2b02f` | S at the blobs to be placed; the unit 5 mapping to later heads | S: **Refuted as registered** ("L6 is caught for P3 only; L6 for P4, L6 for P8, L7 for P4 and L8 for P3(c) are not built, not caught"). Unit 5 mapping: **Incomplete**. U3: **Incomplete** |
| 6, "Analyse why trials 4 and 5 refute own requirements, and draft trial 6" (#863) | E′ = `b64ae728afa2c8b8702df9f1d35c2fee06b2f264`, parent `eb2b02f`: E plus five property theorems in `Select.lean` (blob `aac7d40736077505544d78e54fdfa58970e12d9c`) | Do the five theorems catch each registered mutation of `Candidate.profile` by outcome A? | Run 1: **refuted as registered** (part (b) falsified: `P50_T3m_P3a` and `P50_T8_P8c` did not elaborate, `maxRecDepth`; the six critical pairs **NOT CAUGHT**; IS, SC, DP **INCOMPLETE**). Run 2: supplementary, descriptive. Confirmation registration 1: lapsed without a result; 2: **Incomplete** (machine restart); 3: **Incomplete** (run stopped inside K1); "no fourth registration is made" (source: `research/selection-own-properties-trial-6/CONFIRMATION-3.md`:280 at `8c213a9`) |

**Why trial 4's "Holds" for O and F do not back this candidate.** They are about the earlier offer
drafts at C2 and C6a, which F supersedes and does not contain (F has none of their commits; its
`Offer.lean` is a new file of #875). Evidence of a trial is about the trial's commit (Policy:90),
and their mapping to later heads is Incomplete (trial 5). They are quoted so that the record is
whole, and they enter no row here.

Also on record, of a different candidate and responsibility, kept as context only (design choice,
section 11): the assurance-policy trial in "Design an assurance policy shared by selection, plan
and generation (research)" (#856), registered verdict **incomplete** (mutants M2, M4, M10 and M11
"not elaborated ... neither caught nor missed"; reference check, dependency check and axiom
controls incomplete).

The draft "Extend the responsibility of realization-selection/select to a candidate's own
requirements" (#853) states: "**No trial of this extension holds.**" This trial does not change
that, and is not a trial of that extension (section 1.3).

### 1.2 The failure modes this trial must not repeat

| Failure mode | Where | What this trial does instead (no criterion relaxed) |
| --- | --- | --- |
| A library mutant does not build and no theorem false under it is in its error set | trials 4, 5 | Each critical mutant is paired, in P3, with a listed theorem predicted false under it, and with its negated proposition. Build failure alone never counts as a catch; such a pair is "not built, not caught" |
| A mutant whose mutated definition itself does not elaborate (degenerate) | trial 6; #856 M2, M4, M10, M11 | Replacement texts are fixed and reviewed in P3. A degenerate mutant is recorded as "not built, not caught" (section 5.3); a repair is descriptive only |
| The trial's own code does not elaborate in the registered run | trial 6 run 1 | Resource options fixed in P3 for every trial file; a parse-only check and an elaboration of definitions and statements only, before registration (section 7.2) |
| A text check depends on the environment (`core.abbrev`) | trial 6 confirmation 1 | Every check compares full 40-hex ids; the clone's configuration is checked before the run (section 7.3) |
| The registered cache was not used; a tool time limit killed the run; a restart lost output | trial 6 confirmations 2 and 3; #856 runs 1 and 2 | `run.sh` sets every variable itself, runs detached from any tool time limit, flushes each line, and is bounded by a measured budget (section 9) |
| An instrument defect found after the registered run | trials 4, 5, #856 | Every instrument has a self-test and a negative control, run before registration on inputs that are not outcomes of this trial (section 7.1) |

None of these allows the registered run to be repeated. A defect found once the trial has begun
decides its rows as written (section 8).

### 1.3 Why this is a new trial and not trials 4 to 6 renamed

- **A different candidate.** F = `49b2f4250ec34c67722acd4ef473ab8b8286e6da` is the head of the
  stack "Split a realization into an implementation, a contract and its proof" (#871), "Index a
  lowering by the implementation function" (#872), "Add an input range form and a three-way fit
  decision" (#873), "Identify selection candidates by a key with an explicit order" (#874), "Add
  offers that place an implementation at an execution site" (#875), "Collect offers into
  candidates, merging the same candidate" (#876, head `2b23cb1`), "Select a feasible offer,
  checking each before selection" (#877, head `75fa37a`) and "Generate code and its record from
  offers in one call" (#880), each on the previous, on `main` = `fee578c`. F is three commits
  (`414718f`, `4fecfac`, `49b2f42`) after the merge commit `3f69531` (parents `a1d32bc` and
  `75fa37a`), 24 commits on `fee578c`; `fee578c` and `3f69531` are its ancestors. (An earlier
  candidate of this draft, `a1d32bc`, merged offers of one `CandidateId`; F replaces it, section
  11.4.) Checked now, read-only, at F:
  - neither E′ (`b64ae728afa2c8b8702df9f1d35c2fee06b2f264`), nor E
    (`eb2b02f8156515ef665b7b2bde70d38dd0d526eb`), nor C1 (`140d63b9212e8b6d8ec798c681d7fd10f7749b9a`)
    is an ancestor (`git merge-base --is-ancestor` returns 1 for each); nor are the superseded offer
    drafts C2 `5033e80`, C6a `c97b816`, nor the heads of #847, #848 and #866 (D1 disclosure);
  - `Select.lean` has blob `a479fe5e3935495c733479201e2fec96970d4575`, unchanged from the head of
    #875 (#876 to #880 do not change it); it differs from E′'s `aac7d407…` and E's `eef01c02…`, and
    no line of it that is absent from `main`'s `Select.lean` occurs in E′'s or E's;
  - `Selection.Candidate` has the fields `key`, `subject`, `values` and `claims`, and no field
    `own`; no `.own` occurs in `Evidentc/` or `std/` at F (`SelectControls.lean`:325 has a fixture
    `def own (name …) : Assurance.Claim`, present at `main` unchanged; it is not a field);
  - `Candidate.profile p c` is `p.map (retarget c.subject)` (`Select.lean`:570-571);
  - none of E′'s five theorem names occurs in any file F changes, nor anywhere in F's tree; trial 6's
    L6-L8 target `c.own ++ p.map (retarget c.subject)` occurs nowhere in F's changed files.
  - The word `own` does occur in F's new files, in documentation only: `Feasible.lean`:49-57 says
    why `own` is not used ("a separate change that is held"), and theorem docstrings say "its own
    reason", "the selection's own".

  No check failed. Integrity rows I3 to I5 repeat these at run time.
- **A different hypothesis.** Trials 4 to 6 asked whether the selection's theorems catch mutations
  of how a candidate's own requirements are combined with the profile. This trial asks whether the
  offer interface's listed theorems and outputs match its specification, about fit decisions,
  plans, asks, values and structural candidate identity (section 2). The mutations L6-L8 and K1-K3
  of trials 5 and 6 cannot be applied to F: their target text does not occur in it.
- **Where it overlaps the earlier trials, disclosed.**
  1. **Rows A11 and A12 test #874's change to the placed unit `realization-selection/select`**, the
     same unit whose kind-5b extension trials 4 to 6 tried. They test the key and its order, not
     own requirements.
     A verdict of this trial, whatever it is, does not decide whether #874's change is taken
     into the product; that is a separate decision of the maintainer.
  2. **Trial 4's unit 5 (O and F) verdicts hold**, for the superseded offer drafts (section 1.1).
  3. **`Offer.asks` is the part of the candidate closest to E′'s property**: it is what is asked of
     the claims for one candidate, beyond the caller's profile (the code link and the entry's
     claim). At F it is still not passed to `selectWith`: it is checked offer by offer before the
     selection, by `Assurance.check` on `Offer.feasibleProfile` (the asks, then the request's
     further requirements; `Feasible.lean`:180-206), and `selectWith` runs under the empty profile.
     So the property refuted in trials 4 to 6 (B-own) is part of what F does in its rebuilt form,
     and is tried here on a different candidate, by the rows of section 5.4.

  All three are tied to the carried boundary B-own (section 10.3). Trying B-own on F re-judges no
  verdict of trials 4 to 6, and no result about F may be read as backing S, E′ or #853's sentence.
- **Whether F is "not E′ in substance"** is the maintainer's decision (D1), on the disclosure of
  Amendment 0.

---

## 2. The hypothesis H7

**H7.** At the frozen commit F, (a) every listed theorem of the offer interface that a critical row
names is shown false, by a proved counterexample, under each registered mutant of the definition it
is about, and (b) the interface's outputs agree on every cell of a registered grid with an
independent reference written from a specification alone, which distinguishes every registered
output mutant.

| Responsibility | Declarations at F | Listed theorems named by rows |
| --- | --- | --- |
| Range and three-way fit (#873) | `coverCheck`, `decideFit`, `FitDecision`, `FitReason` | `coverCheck_covered`, `coverCheck_unknown`, `coverCheck_notCovered`, `decideFit_fits_iff`, `decideFit_unknown` |
| Offers at an execution site (#875) | `Offer.plan?`, `Offer.asks`, `Offer.linkRequirement`, `Offer.entryRequirement`, `Offer.values`, `errorBound` | `Offer.plan?_some_iff`, `Offer.plan?_none_of_proof`, `Offer.asks_link`, `Offer.asks_eq`, `Offer.values_entry` |
| Candidate identity by structure (#875) | `ImplId`, `CandidateId`, `siteCode`, `CandidateId.encode`, `CandidateId.order`, `Offer.candidateId` | `siteCode_injective`, `CandidateId.encode_injective`, `Encoding.model_injective`, `Offer.candidateId_label`, `Offer.code?_eq_of_candidateId` |
| Selection keyed by a key with an explicit order (#874; placed unit, see 1.3) | `KeyOrder`, `KeyOrder.least`, `applyTie`, `selectWith` | `KeyOrder.least_eq_some_iff`, `applyTie_tieBroken`, `selectWith_tieBroken`, `selectWith_duplicateKeys_iff`, `selectWith_perm` |
| Collecting offers by identity (#876) | `Offer.collect`, `Collision`, `Collected`, `sortLabels`, `Offer.toCandidate` | `Offer.collect_ok_iff`, `Offer.collect_error_iff`, `Offer.collect_error_mem`, `Offer.collect_error_complete` |
| Feasible selection, the checks before selection (#877; B-own, section 5.4) | `GenerationInput`, `Offer.feasibleProfile`, `Offer.feasible?`, `FeasibleOffer.Valid`, `Offer.selectFeasible`, `Offer.reservedClaims`, `Offer.missingObjective`, `unrunRecord` | `Offer.selectFeasible_ok`, `FeasibleOffer.check_of_valid`, `Offer.feasible?_ok`, `Offer.selectFeasible_checks`, `Offer.feasible_iff_check` |
| Generation and its record (#880) | `Offer.generate`, `Offer.GenerationRecord`, `Offer.GenerationRefusal`, `sortCollisions` | `Offer.generate_own_support`, `Offer.generate_ok`, `Offer.generate_perm`, `Offer.generate_collision`, `Offer.generate_further` |
| Realization split and plan site (#871, #872) | `Contract`, `Implementation`, `Fit`, `Plan.site`, `Lowering` by `impl` | `Fit.meets`, `Fit.serves`, `Fit.of_le`; the restated `Plan` theorems (part (b) build and axiom rows only) |

Checked at F (read-only): every name in this table exists. `Range.lean`, `Select.lean` and
`Plan.lean` have the blobs of the head of #875, so their statements are unchanged; `Fit.meets`,
`Fit.serves` and `Fit.of_le` are in `std/Evident/Computation/Realization.lean`:186-203.
`Offer.lean` changed after #875 only by additions (`Offer.code?`, `Offer.code?_of_candidateId`,
`Offer.planOf_code?`, and two lines of the module documentation); no statement named above
changed. The three commits after `3f69531` change only `Generate.lean`, `GenerateExamples.lean`
and their axiom shards: they add `Offer.textRef`, `subjectParts`, `subjectParts_subject`,
`Offer.subjectRef_subject` and `Offer.reportRequirement_subject_eq`, change the statement of
`Offer.reportDrops_subjects` (a printer's message is now `Offer.textRef` of the message), and
change no statement named in the table above. The rows of the collect, feasible-selection and
generation steps (#876, #877, #880)
are listed above; their statements at F and the B-own rows O6, O7 and O8′ are in section 5.4.1. Exact lists are fixed in P3 from F and checked by tool E (section 7.1).

---

## 3. Exact objects (fixed in P1 and P3)

| Object | Value |
| --- | --- |
| main | `fee578cefa04ec2d875954e787448a3b29d0167f` (the base of #871), or the value Amendment 0 records |
| F | the candidate `49b2f4250ec34c67722acd4ef473ab8b8286e6da`, tree `a335c2fc43b1f85700e091a189f64903436196bf`: the head of "Generate code and its record from offers in one call" (#880), after the generation step (D2, decided). Parent `4fecfac7d1e6634c227ae89930280c11d1cc7775`; its ancestors `414718f99e02245366b502010e85f6f07a3bea63` and the merge commit `3f695319854625026e1dd86f916785725caf62b1` (tree `e89fe4d96a3405efed6873fc4eccc3a294a873ef`, the previous value of this row), whose parents are `a1d32bc7586321eebf18c903fe91f03c5fe63075` (the earlier candidate) and `75fa37a07fcca16d5b76e479b45dbffd82b01ca9` (the head of #877; #876's head is `2b23cb19ca2ffc82fee320a9449f6e795bd85ea6`). P1 records it at freeze; if the stack's head changes before P1, the value is re-read and this row is re-reviewed |
| Blob table at F | the table below: every file that `git diff --name-only fee578ce 49b2f42` lists (28 files), and the R1 files of trial 6 that F does not change (7 files, and `lean-toolchain`; each equal to `main`). `origin/main` has since moved to `b680e47` (#878, which changes only `tests/library/boundary.py`); it is not an ancestor of F, and `git diff --name-only origin/main 49b2f42` lists the same 28 files plus `tests/library/boundary.py` |
| Axiom-checked declarations at F | 2496 entries in `tests/library/axioms/` (2492 at `3f69531`; the four added are `subjectParts_subject`, `Offer.subjectRef_subject`, `Offer.reportRequirement_subject_eq` and `GenerateExamples.servesSpec_illFormed`) |
| Reachability of F | F is an ancestor of the remote head of the trial's draft pull request, checked at run time with `git ls-remote` and `git merge-base --is-ancestor`; a tag if one can be pushed |
| Lean | the `lean-toolchain` of F (`leanprover/lean4:v4.36.0` today), no mathlib, path packages only, `LEAN_NUM_THREADS=1` |
| Resource options | `set_option maxRecDepth` and `set_option maxHeartbeats` in every trial file, written at its top; values set by calibration (section 7.2) and fixed in P3. Placeholders until then: `8192` and `400000` |
| Reference | Python 3 standard library only, version recorded; its SHA-256 (P6) |
| Policy digests at main | `docs/placement-policy.md` `sha256:115bd8f699a152c3cd087e0617a43a82a221a674b66fd35c3ae16f3bd93ec18a`; `docs/experiment-acceptance-policy.md` `sha256:e299cc98ca94ccd477655eb92a6c15688d8cdc288dabdee3e0a667154659cc1d` |

**Blob table at F** (read with `git rev-parse 49b2f42:<path>`; "new" means absent at `main`):

| Path | Blob at F | At `main` |
| --- | --- | --- |
| `Evidentc/Frontend/Term.lean` | `fdd72893e0d7a9463cbc423068233d1007bde0da` | changed |
| `Evidentc/Realization/Collect.lean` | `c0e24a97b33897592cc35a4f9b7ecf7189f5ecdd` | new |
| `Evidentc/Realization/CollectExamples.lean` | `1a0f0725a6b560de75d0585250a0b4bb441d018d` | new |
| `Evidentc/Realization/Examples.lean` | `acd31ef043082a59df034672ca259efe5832014b` | changed |
| `Evidentc/Realization/Feasible.lean` | `606f981050685cfd81ff5c5b76ec81eb8ddee846` | new |
| `Evidentc/Realization/FeasibleExamples.lean` | `2e62990a8642dde70468ef69ad5231adfb817f39` | new |
| `Evidentc/Realization/Generate.lean` | `621f89012ea2fab264a449534dc6b0da645e36a4` | new |
| `Evidentc/Realization/GenerateExamples.lean` | `6f03b312d10ae6d8afeb6b781fde425da48a7c31` | new |
| `Evidentc/Realization/Negative.lean` | `40c089056b9a3b2b65199b1e41ffbed9467a9076` | changed |
| `Evidentc/Realization/Offer.lean` | `8250d8456592fff0ba1a384e8476653688ea9d97` | new |
| `Evidentc/Realization/OfferExamples.lean` | `09d9df2a1db417f06856f00e035ec042d53c365b` | new |
| `Evidentc/Realization/Plan.lean` | `9f3919403c1b86639078390d663d8703ba096059` | changed |
| `Evidentc/Realization/Range.lean` | `77fec9fda84def502b8a8ab136a3b158d9ed88a2` | new |
| `Evidentc/Realization/RangeExamples.lean` | `dbeb0d4c4593df7ecdc7d5b5bd4d9376a69480f8` | new |
| `Evidentc/Realization/Select.lean` | `a479fe5e3935495c733479201e2fec96970d4575` | changed |
| `Evidentc/Realization/SelectControls.lean` | `e5f866f4a91f70011796628add7c78c7a113a25d` | changed |
| `std/Evident/Computation/Realization.lean` | `946f2de9b460f8c7c8cdc0a4b1ff656cd5bdf2c1` | changed |
| `tests/library/axioms/Evident.Computation.Realization.txt` | `f712cc3532c20188b6e0369c6aa7631184f4f255` | changed |
| `tests/library/axioms/Evidentc.Realization.Collect.txt` | `d95ac1aa746c9d5448239cb6f92c5a9d74a25f67` | new |
| `tests/library/axioms/Evidentc.Realization.Feasible.txt` | `7d8c837b08d52a01958376e3f27d760e9154a43e` | new |
| `tests/library/axioms/Evidentc.Realization.Generate.txt` | `fab5a644689e3647ffa306236254601c83a40b01` | new |
| `tests/library/axioms/Evidentc.Realization.GenerateExamples.txt` | `09e7e04ca0a010c728979ca6b76d8a2d4161bec9` | new |
| `tests/library/axioms/Evidentc.Realization.Negative.txt` | `25f53941940961505869e4cd84be47d905c05e38` | changed |
| `tests/library/axioms/Evidentc.Realization.Offer.txt` | `2795c90f80acaca036b07c577aa1fc2e5a9ba149` | new |
| `tests/library/axioms/Evidentc.Realization.OfferExamples.txt` | `231d37e9e40041d1b2c6611c24da2a3991598e8e` | new |
| `tests/library/axioms/Evidentc.Realization.Range.txt` | `17c0fc95ba05f98a85564702cdb2d448ac1aa0b9` | new |
| `tests/library/axioms/Evidentc.Realization.RangeExamples.txt` | `1dc821cd2b336be1ad7069555b2f5f6de8da00c3` | new |
| `tests/library/axioms/Evidentc.Realization.Select.txt` | `77ec152543859c91c96d91a8073583724cf7e4a5` | changed |
| R1, unchanged: `Evidentc/Backend/Count.lean` | `f73e04f72bd93a7a01d73f569119eb788ae84d92` | equal |
| R1, unchanged: `std/Evident/Computation/Quality.lean` | `5923a7e798ec90831469b64a2dc4971b4c344df0` | equal |
| R1, unchanged: `std/Evident/Verification/Assurance.lean` | `00c1a8a98b829dda9ba9c230fd14dde07297fef8` | equal |
| R1, unchanged: `lake-manifest.json` | `d84184521a0ed240e893cab54b5f87dee8027963` | equal |
| R1, unchanged: `std/lake-manifest.json` | `fb0bf700f7a01155c5ac9db933fb958570a80a41` | equal |
| R1, unchanged: `tests/library/check.sh` | `961fa2bb53cc6f74d864545c953133b7cbb8d25f` | equal |
| R1, unchanged: `scripts/check-axioms.py` | `1bea7d6e2640f904ef3d81e296ba41d462b06e0d` | equal |
| R1, unchanged: `lean-toolchain` (`leanprover/lean4:v4.36.0`) | `00f848359b1cdaf7c12cd6b7acc5b4364752e154` | equal |

The other R1 files of trial 6 (`Plan.lean`, `Examples.lean`, `Negative.lean`,
`std/Evident/Computation/Realization.lean`) are changed by the stack and are in the upper part of
the table. Relative to the head of #875 (`git diff --name-only fddf714 49b2f42`), 12 files differ:
`Offer.lean`, its axiom shard, and the new collect, feasible and generate files with their axiom
shards; every other row above is equal at the two commits. Relative to the earlier candidate
`a1d32bc`, 8 differ: `Collect.lean`, `CollectExamples.lean`, `Generate.lean`,
`GenerateExamples.lean` and the axiom shards of Collect, Feasible, Generate and GenerateExamples
(`Feasible.lean` itself is equal; its shard changes one line, `Collected.collected` now also
depending on `Classical.choice`). Relative to `3f69531`, the previous value of F, 4 differ:
`Generate.lean` (blob `56cf3da6…` before), `GenerateExamples.lean` (`c1c0eb40…`), and their
axiom shards (`5a742fd5…`, `ace0ba82…`); `Range.lean`, `Offer.lean`, `Select.lean`,
`Feasible.lean`, `Collect.lean` and `Plan.lean` are equal, so no target of section 5.1 moved.

**Freeze rule.** After P1 the candidate is F and nothing else. If a draft of the stack changes
later, the trial still tries F; whether F maps to the head that is placed is the mapping item of
the incubation record (Policy:74) and, for a changed or new theorem, a further trial (Policy:86).
The run refuses to start if F's tree id or any row of the blob table differs (I1).

---

## 4. The specification and the independent reference

### 4.1 `SPEC.md` (design choice D6, settled)

- **Author.** An agent run that wrote no commit of F, and writes no trial code, mutant or
  reference.
- **Sources.** Only the properties stated in the design notes "From a requirement to generated
  code: the integrated architecture of the Offer feature" and "Three identities for realization
  candidates" (the decided items D1 to D8, the stated rules for ImplId, CandidateId and the link
  requirement, the stated outcomes of the fit), at a commit recorded in Amendment 0. It does not use
  the PR bodies of #871 to #875, the docstrings or the code of F, or the proposed signatures of the
  rebuild plan. Each sentence cites its source line.
- **Content.** Behaviour statements in words, the hand-computed cells of the reference's self-test,
  and the expected answers of the positive controls (section 6.3). The grid formats are those fixed
  in P3; `SPEC.md` refers to them and does not change them.
- **How independence is checked.** (i) The author's instructions and the list of files given to it
  are committed with `SPEC.md`. (ii) The independent reviewer checks each sentence against its cited
  source and confirms that none is taken from F's PR bodies, docstrings or code, and the review
  comment says so. (iii) A mechanical check reports every run of 8 or more consecutive words of
  `SPEC.md` that also occurs in F's changed files or in the bodies of #871 to #875; each reported
  run is listed, and the reviewer judges it. These are recorded process rules; no check decides
  independence.

### 4.2 The reference, written blind (after Phase M has begun)

- **Author.** A separate agent run, given `SPEC.md` and the grid formats fixed in P3, and nothing
  else. It reads no file of F's `Evidentc/` or `std/`, no diff of the stack, no section of the
  rebuild plan, no mutant and no Phase M output. Its instructions are committed beside it, and the
  independent reviewer confirms them.
- **Form.** `reference/offer_ref.py`, Python standard library only, deterministic, one line per grid
  cell, importing nothing from the trial package. Its SHA-256 is committed before any grid output.
- **What independence protects.** As in trial 6, independence is nominal where the specification's
  words describe the code exactly: it protects against the stated properties and the outputs
  drifting apart, not against an error the design notes share with the code. The record says so.

### 4.3 The grid (fixed in P3)

Finite and exhaustive over: range intervals and domain intervals from a registered set of small
interval lists (equal, nested, disjoint, different lengths); accuracies `exact` and `within t`, `t ∈
{0, 1, 2}`, on each side; `need.sites` as each subset of `{rust, wgsl}`; the site; an entry with and
without a proof; the request's evidence level (`proven`, `tested`); two labels; three structurally
different lowered models and one structurally equal duplicate; candidate lists of length 0 to 3
for `selectWith`, under the tie rules `refuse` and `leastName`; and, for collect, feasible
selection and generation: offer lists of length 0 to 3 with distinct `CandidateId`s, with one
`CandidateId` twice (differing in a domain or a label) and with an exact duplicate; further
requirements as none, one satisfied, one not satisfied, and one with the code link's claim id; an
entry claim equal to the code link's id; claims at hand that do or do not serve the code link,
the entry's claim and each further requirement; the site of the offer as Rust and as WGSL; the
empty and a non-empty profile. Each cell prints: the fit decision
and its reason; whether `plan?` is present; the asks as (claim id, required status, subject
equality class, domain); the values; for pairs of offers, `CandidateId` equality and
`CandidateId.order.le` both ways; for lists, the decision; for collect, the collisions (each
`CandidateId` with its sorted labels) or the offers returned; for generation, the refusal and its
reason, or the chosen `CandidateId`, the record's support as (claim id, required status, subject
equality class) in order, the dropped offers with their reasons, and `merged`. The subject text is printed by F's
printer and compared by equality only.

---

## 5. Mutants

### 5.1 Part A: library mutants (critical)

Exact text replacements in a scratch worktree of F, never committed, by a trial copy of trial 4's
`tools/mutate.py`. Each target text occurs exactly once at F (checked at `49b2f42`, and before at `3f69531`: A1 to A3 in
`Range.lean`, A4 to A10 and O8′ in `Offer.lean`, A11 and A12 in `Select.lean`, O6 and O7 in
`Feasible.lean`, each count 1; the A6/A7 and O8′ blocks counted as their three lines with their
two-space indentation; the target lines are unchanged between the two commits: A1 `Range.lean`:193,
A2 :191, A3 :144, A4 `Offer.lean`:430, A5 :459, A6/A7 :440-442, A8 :463, A9 :315, A10 :322, A11
`Select.lean`:460, A12 :786, O6/O7 `Feasible.lean`:184, O8′ `Offer.lean`:449-451). The replacement texts
in P3 are byte for byte those below; A7's is written out there in full.

| # | File, declaration | Replacement (target → new) | Theorem(s) named | Negated proposition (P3) |
| --- | --- | --- | --- | --- |
| A1 | `Range.lean`, `decideFit` | `\| .unknown => .unknown .domain` → `\| .unknown => .unknown .accuracy` | `decideFit_unknown` | `¬ StmtDU decideFitA1`, at a cell with accuracy and site decided |
| A2 | `Range.lean`, `decideFit` | `\| .covered h => .fits ⟨h, ha, hs⟩` → `\| .covered h => .unknown .domain` | `decideFit_fits_iff` | `¬ StmtDF decideFitA2`, at a covered cell |
| A3 | `Range.lean`, `coverCheck` | `then .covered (f.covers d h)` → `then .unknown` | `coverCheck_covered` | `¬ StmtCC coverCheckA3`, at nested intervals |
| A4 | `Offer.lean`, `Offer.plan?` | `\| .fits h, some ⟨pf⟩ => some (o.planOf e h pf)` → `\| .fits h, some ⟨pf⟩ => none` | `Offer.plan?_some_iff` | `¬ StmtPS planA4`, at an entry that fits with a proof |
| A5 | `Offer.lean`, `Offer.asks` | `[o.linkRequirement req b code, o.entryRequirement e req b code]` → `[o.entryRequirement e req b code]` | `Offer.asks_link`, `Offer.asks_eq` | `¬ StmtAL asksA5`, `¬ StmtAE asksA5` |
| A6 | `Offer.lean`, `Offer.linkRequirement` | the block `claim := codeLinkClaim` / `required := req.evidence.toStatus` / `subject := some (subject o.site code.print)` (unique as a block) → the same block with `subject := some (subject .rust code.print)` | `Offer.asks_link` | `¬ StmtAL linkA6`, closed by `decide` on explicit small inputs: one fixed WGSL offer with one entry, one request, one bound and one code, all literals fixed in P3 |
| A7 | `Offer.lean`, `Offer.linkRequirement` | the same block → the same block with `required := .proven` (the constructor name checked against F's `Assurance.Status` in P3) | `Offer.asks_link` | `¬ StmtAL linkA7`, closed by `decide` on explicit small inputs: the same fixed offer with a `tested` request, all literals fixed in P3 |
| A8 | `Offer.lean`, `errorBound` | `\| .exact => 0` → `\| .exact => 1` | `Offer.values_entry` | `¬ StmtVE valuesA8`, at an exact contract |
| A9 | `Offer.lean`, `siteCode` | `\| .wgsl => 1` → `\| .wgsl => 0` | `siteCode_injective` | `¬ Function.Injective siteCodeA9` |
| A10 | `Offer.lean`, `CandidateId.encode` | `siteCode c.site :: Encoding.model c.impl.model` → `Encoding.model c.impl.model` | `CandidateId.encode_injective` | `¬ Function.Injective encodeA10`, at two sites of one model |
| A11 | `Select.lean`, `KeyOrder.least` | `some (l.foldl (fun x y => if o.le x y then x else y) a)` → `some (l.foldl (fun x y => if o.le x y then y else x) a)` | `KeyOrder.least_eq_some_iff` | on the wrapper of `least`, at a two-key list |
| A12 | `Select.lean`, private `select` | `if (cs.map (·.key)).Nodup then selectSorted o q (sortByKey o cs)` → `if true then selectSorted o q (sortByKey o cs)` | `selectWith_duplicateKeys_iff` | at a list with one key twice |
| O6 | `Feasible.lean`:184, `Offer.feasibleProfile` (B-own) | the line `  o.asks e input.request input.range.bounds code ++ input.request.further.map (·.requirement)` → `  input.request.further.map (·.requirement)` | `Offer.selectFeasible_ok`, `FeasibleOffer.check_of_valid` | section 5.4.1 |
| O7 | `Feasible.lean`:184, `Offer.feasibleProfile` (B-own) | the same line → `  input.request.further.map (·.requirement) ++ o.asks e input.request input.range.bounds code` | `Offer.generate_own_support` | section 5.4.1; further requirements non-empty and satisfied |
| O8′ | `Offer.lean`:449-451, `Offer.entryRequirement` (B-own; a new kind) | the block `claim := e.1.claim` / `required := req.evidence.toStatus` / `subject := some (subject o.site code.print)` → the same block with `subject := some (subject .rust code.print)` | `Offer.selectFeasible_ok`, `Offer.generate_own_support` | section 5.4.1; a WGSL offer |

### 5.2 Held-out mutants H1 to H3 (settled, strict: critical in part (b))

H1: `decideFit` checks the site before the accuracy (the reason differs only when both fail;
stated in words, named by no listed theorem). H2: `Offer.candidateId` reads the label. H3: the
entry requirement asks the link's claim id. Their replacement texts are fixed in P3. Each is a
**critical output mutant** of part (b): the reference must distinguish it. None has a part (a)
pair, because no listed theorem states its property; that property is therefore recorded as stated
in words and not by a theorem, and a unit may not claim it as proven.

### 5.3 Phase M: generation and build check (the trial has begun)

1. Each library mutant of A1 to A12, O6, O7 and O8′ (section 5.4.1) is applied by the fixed tool
   to a scratch copy of F and built from the pinned cache; each wrapper copy of A1 to A12, O6, O7,
   O8′ and H1 to H3 is elaborated. The table
   records, per mutant: applies once; the mutated definition itself elaborates (with the first
   error); the library builds; the error set by the corrected tool ES of trial 6 with the first
   error of each declaration; the build time. The table is committed as written.
2. **Nothing is dropped.** Every mutant stays in the table and in the record.
3. **A degenerate mutant** (the target does not apply once, or the mutated definition does not
   elaborate) is recorded as **"not built, not caught"** for every pair it serves. Trial 4's rule,
   quoted: "A mutation that does not build is recorded as \"not built\", and does not count as
   caught." This is stricter than trial 6's Incomplete for that row.
   A repair is allowed only as a **descriptive** row: marked "after results", with the text before
   and after, reported beside the first and never in its place, and re-checked by the independent
   reviewer as trial 6 required for its corrections. **The verdict uses the first mutant only.**
4. **Trial 6's condition 2 (source: section 6.1), applied in Phase M:** a named theorem absent from a mutant's error set
   makes that pair **not caught** (or, if the library builds, it is judged by condition 1's other
   path). The pair is never re-paired.
5. Phase M elaborates no negation, selectivity, identity, soundness or reference row, and runs no
   grid. Those are run 1's.

### 5.4 Rows to be added before P3 (required, because of D2)

When the collect, feasible-selection and generation steps exist, and before P3, this file gains,
each reviewed independently:

- the declarations and listed theorems of those steps in section 2, and their part (a) and part (b)
  rows in sections 5.1 to 5.3;
- **critical rows that decide B-own** for F, in its rebuilt form: **a chosen offer has passed
  `Assurance.check` on its own asks and on the request's further requirements before selection**
  (the properties that the rebuild plan names `feasible_iff_check` and `selectFeasible_of_chosen`,
  checked against F's actual names when F exists). This is not the earlier design's property, in
  which `Selection.Candidate.own` was judged inside `selectWith`. Their counting rule is no looser
  than trial 6's: mutation kinds of the same sort as trial 6's L6 (own asks dropped), L7 (the order
  of own asks and other requirements changed) and L8 (own asks retargeted), written for F's own
  text, each paired with a listed theorem predicted false under it, as in section 5.1. Trial 6's
  rows are not re-run or re-read; these are new rows about F, named O6, O7 and O8′ (section
  5.4.1). **Disclosed:** F has no counterpart of trial 6's L8 (`Selection.retarget` does not act on
  F's asks, which carry a subject, so it would be an equivalent mutant); O8′ is a new kind, not a
  reproduction of L8.
- **What these rows are not evidence for.** This trial is not evidence for the earlier design
  (`Selection.Candidate.own` judged inside `selectWith`, S and E′). The own-requirements
  refutations and Incompletes of trials 4 to 6 stay as records about that design.
- **The bound is part of the B-own property, stated in advance.** These rows test the placed
  product's own requirements, and a downstream build must elaborate them within the declared
  bounds; so for these rows the bound is part of the property. **Decision condition (trial 6's condition 3, as quoted in section 6.1 with its source):**
  a negation, selectivity, identity or soundness theorem of a B-own row that does not elaborate,
  for any reason including `maxRecDepth` or `maxHeartbeats`, fails its condition, and the pair is
  **not caught** (a refutation), as in trial 6's run 1. The declared bounds are those fixed in P3.
- The content of these rows is re-reviewed independently after F exists and before P3.

#### 5.4.1 The named theorems at F, and the statements the rows are written against

Read at `49b2f42` (file and line; `Feasible.lean` and `Collect.lean` are equal to `3f69531`'s, and
`Feasible.lean` to the earlier candidate's; in `Generate.lean` every theorem below is 38 lines later
than at `3f69531`, and none of their statements changed). The
rebuild plan's names `feasible_iff_check` and `selectFeasible_of_chosen` exist at F. Several statements carry hypotheses that the plan's
wording did not have; **each row is written against the statement as it is now**, and the
hypotheses are listed. Statements are paraphrased; P3 quotes them and tool E checks them.

| Theorem at F | Where | Statement at F | Hypotheses it gained |
| --- | --- | --- | --- |
| `FeasibleOffer.Valid` (def) with `Offer.feasible?_ok` | `Feasible.lean`:337, :344 | an offer that `feasible?` returns is that offer, and: its site is available, its fitting entries are `[f.entry]`, the entry has the proof, `o.code? input.name = .ok f.code`, and `Assurance.check input.claims (o.feasibleProfile …) = .met`, where `feasibleProfile` is `o.asks … ++ input.request.further.map (·.requirement)` (`Feasible.lean`:182-184) | none |
| `FeasibleOffer.check_of_valid` | `Feasible.lean`:422 | `Valid` gives `Plan.check … = .ok f.code`, the code link satisfied, and every further requirement satisfied | none |
| `Offer.feasible_iff_check` | `Feasible.lean`:446 | for an offer with exactly one fitting entry `e` (`he : o.fitting = [e]`) with its proof (`hp`): it is feasible iff some `code` passes `Plan.check` on its plan and the code link is satisfied for that code. The entry's claim and the further requirements are inside `Plan.check` (`Plan.requirements`); the site is inside `Plan.check` | **no reserved id**: `hres : ∀ e ∈ o.entries, e.claim ≠ codeLinkClaim` |
| `Offer.selectFeasible_ok` | `Feasible.lean`:1023 | a returned selection's offer is among `feasibleOffers` of the collected offers and in `c.offers`; its record is `feasibleRecord`; its decision is `chosen` (no tie rule) or `tieBroken` (rule `leastName`) at its `CandidateId`; it passes `Plan.check`; the code link and every further requirement are satisfied | none (it takes `c : Collected input.offers`, so only collected offers) |
| `Offer.selectFeasible_checks` | `Feasible.lean`:1042 | after a returned selection: the profile is empty, no further requirement and no entry of the chosen offer has the code link's claim id, every objective has a value for every feasible offer | none |
| `Offer.selectFeasible_of_chosen` (and `_of_tieBroken`) | `Feasible.lean`:1259, :1272 | when the record of the feasible candidates chooses `k` (breaks a tie at `k`), a selection is returned whose offer has `CandidateId` `k`, with no tie rule (rule `leastName`) | **checks passed**: `hr : reservedClaims … = []`, `hm : missingObjective … = none`. The empty profile is not a hypothesis: with a non-empty one the record is `unrunRecord` with decision `refused` (`feasibleRecord_profile`), so `hd` cannot hold. It states that the record's choice is returned, not that the checks ran; a B-own row names it only together with `selectFeasible_ok` |
| `Offer.feasible?_reserved`, `Offer.selectFeasible_reservedEntry` | `Feasible.lean`:375, :1057 | an offer with an entry whose claim id is `codeLinkClaim` is dropped as `reservedClaim codeLinkClaim` (before the site check, `Feasible.lean`:193), is in the dropped list with its `CandidateId`, and is never chosen | none |
| `Offer.selectFeasible_reserved` | `Feasible.lean`:1130 | a further requirement with the code link's claim id refuses with reason `reservedClaim codeLinkClaim` and record `unrunRecord []` | **empty profile** (`hp`) |
| `Offer.selectFeasible_missingObjective` | `Feasible.lean`:1151 | an objective without a value for some feasible offer refuses with `missingObjective mt` and record `unrunRecord []` | **empty profile** and **no reserved further id** (`hp`, `hr`) |
| `Offer.selectFeasible_profile`, `Offer.generate_profile` | `Feasible.lean`:1115; `Generate.lean`:500 | a non-empty profile refuses (`profileUnsupported`; the selection's record is `unrunRecord input.profile`; generation returns `.profileUnsupported`, which holds no record) | none (`hp : input.profile ≠ []`) |
| `Offer.selectFeasible_error` | `Feasible.lean`:1073 | a refusal chooses nothing; with reason `notChosen` its record is `feasibleRecord`; with any other reason it is `unrunRecord input.profile`, decision `refused` | none |
| `Offer.selectFeasible_error_notChosen` | `Feasible.lean`:1103 | a refusal is `notChosen` with record `feasibleRecord` | **empty profile, no reserved further id, no missing objective** (`hp`, `hr`, `hm`) |
| `Offer.selectFeasible_further`, `Offer.generate_further` | `Feasible.lean`:1188; `Generate.lean`:1196 | a further requirement that does not hold: no offer is returned / no code is generated | none |
| `Offer.feasibleRecord_eq` | `Feasible.lean`:608 | the record is `selectWith CandidateId.order [] input.quality (feasibleCandidates input)` | **empty profile** |
| `Offer.selectFeasible_perm`, `Offer.selectFeasible_perm_ok` | `Feasible.lean`:1230, :1212 | for collected offers in any order: the same result, a refusal included (`_perm_ok`: the same offer and record, dropped list up to permutation) | none beyond collection (collected offers have distinct `CandidateId`s, `collect_ok_nodup`) |
| `Offer.collect_ok_iff`, `Offer.collect_ok_eq` | `Collect.lean`:214, :229 | `collect` returns offers exactly when no two input offers share a `CandidateId`, and then returns the input itself, in its order: nothing merged, dropped or reordered | none |
| `Offer.collect_error_iff`, `Offer.collect_error_mem`, `Offer.collect_error_complete` | `Collect.lean`:261, :276, :291 | a collision is reported exactly when two input offers share a `CandidateId`, whatever else they state (exact duplicates included); each collision has at least two offers and the labels of all of them, sorted (`sortLabels`); every repeated `CandidateId` is reported | none |
| `Offer.generate_perm` | `Generate.lean`:1206 | for every permutation of the input offers: the same result, a refusal included | **none** (the earlier candidate's hypothesis of distinct (`CandidateId`, label) pairs is gone; `generate_order` and `generate_perm_of_nodup` are removed) |
| `Offer.generate_ok`, `Offer.generate_meets_request`, `Offer.generate_own_support` | `Generate.lean`:1069, :1583, :1244 | a result comes from `Collected.of input.offers` (no sort) and `selectFeasible`; its code passes `Plan.check`; its support lists `feasibleProfile` in order, each with a non-empty list of serving claims at hand; every requirement of `feasibleProfile` and every further requirement is satisfied; the support begins with the code link, then the entry's requirement, and their serving claims have the code link's id / the entry's claim id and the subject `subject site code.print` | none |
| `Offer.generate_merged` | `Generate.lean`:1571 | the record's `merged` is the single label `[g.chosen.offer.label]`, and the chosen offer is the only input offer with its `CandidateId` | none |
| `Offer.generate_selection_refusal` | `Generate.lean`:1513 | a selection refusal of generation reports the selection's record and drops by reference; with `notChosen` the record is `feasibleRecord`, otherwise `unrunRecord []`; the reported profile is `some []` | none |
| `Offer.generate_tie`, `Offer.generate_tie_of_checks` | `Generate.lean`:1319, :1344 | a tie of the record refuses generation (`_of_checks`: with reason `notChosen` and decision `tie ks`) | **empty profile** (`generate_tie`); **empty profile, no reserved further id, no missing objective** (`_of_checks`) |
| `Offer.generate_of_only` | `Generate.lean`:1474 | a feasible offer that alone passes the exclusions is the result, with no tie rule | **empty profile**, distinct keys and subjects of the feasible candidates, **no reserved further id**, **no missing objective**, and the exclusion conditions |
| `Offer.generate_collision` | `Generate.lean`:1175 | a collision of `collect` refuses generation with `collisions (sortCollisions cs)`; each collision has at least two input offers with its `CandidateId` and the sorted labels of all of them | **empty profile** |

**The B-own rows, written for F's own text** (candidates for P3; the texts and pairings are fixed
and reviewed there under section 5.1's rules, which are unchanged). **Names.** O6, O7 and O8′
are this trial's rows; the names L6 to L8 stay with trials 5 and 6 (I5, section 1.3). O6 is of the
kind of trial 6's L6 (own asks dropped), O7 of the kind of its L7 (order of own asks and other
requirements changed); O8′ is a new kind (the subject of an ask changed), disclosed below, since F
has no counterpart of trial 6's L8:

- **Kind O6, own asks dropped.** Target: the single line `Feasible.lean`:184, byte for byte
  (two leading spaces):

  ```
    o.asks e input.request input.range.bounds code ++ input.request.further.map (·.requirement)
  ```

  (the body of `Offer.feasibleProfile`; it occurs once), replaced by the line
  `  input.request.further.map (·.requirement)`. P3 fixes the target and the replacement in this
  form, as whole lines. **Named:** `Offer.selectFeasible_ok` and `FeasibleOffer.check_of_valid`.
  Under O6 an offer is feasible without its asks being checked; `selectFeasible_ok`'s code-link
  conjunct and its `Plan.check` conjunct are then both expected to be false, the latter because
  `Plan.requirements` begins with `Plan.claimRequirement`, the entry's claim
  (`Plan.lean`:378-389), which O6 no longer checks; `check_of_valid` is expected to be false for
  the same reasons. `Offer.feasible?_ok` is expected to stay true (`Valid` is itself defined
  through `feasibleProfile` and changes with it) and is not named; `Offer.selectFeasible_checks`
  states the profile, reserved-id and objective checks, which O6 does not touch, and is not
  named.
- **Which theorems B-own rows name (coordinator's decision, 2026-12-22).** B-own rows name
  theorems that *state* the checks: `Offer.selectFeasible_ok`, `Offer.feasible?_ok` (with
  `FeasibleOffer.Valid`) and `Offer.selectFeasible_checks`; never ones that *assume* them
  (`selectFeasible_of_chosen`, `selectFeasible_error_notChosen`, `generate_tie_of_checks`,
  `generate_of_only`). A pair names only theorems expected to be false under its mutant.
  `check_of_valid`, `feasible_iff_check` and `generate_own_support` also state checked properties
  (they do not assume them) and may be named in addition, under the same rule. Expectations here
  are for the P3 review, not results.
- **Kind O7, order of own asks and other requirements changed.** The same target →
  `input.request.further.map (·.requirement) ++ o.asks e input.request input.range.bounds code`.
  `Assurance.check … = .met` does not depend on the order, so only the record's order changes.
  **Named:** `Offer.generate_own_support` only, under the rule above ("in addition, under the same
  rule": a theorem that states, and does not assume, what was checked; it states that the support
  begins with the code link, then the entry's requirement). None of `selectFeasible_ok`,
  `feasible?_ok` and `selectFeasible_checks` states that order. **P3 literal requirement:** the
  counterexample input of its negation must have a non-empty list of further requirements, each
  satisfied by the claims, so that generation succeeds and the support begins with a further
  requirement.
- **Kind O8′, a new kind, not a reproduction of trial 6's L8.** F has no counterpart of trial
  6's L8 (own asks retargeted): `Selection.retarget` acts only on a requirement without a subject
  (`Select.lean`:563-566), and both asks carry one, so applying it to the asks would be an
  equivalent mutant. O8′ instead changes the subject an ask is about. Target: the block
  `Offer.lean`:449-451 of `Offer.entryRequirement` (`claim := e.1.claim` /
  `required := req.evidence.toStatus` / `subject := some (subject o.site code.print)`, two-space
  indented; it occurs once as a block), replaced by the same block with
  `subject := some (subject .rust code.print)`. **Named:** `Offer.selectFeasible_ok` and
  `Offer.generate_own_support`. The counterexample input is built from a WGSL offer (for a Rust
  offer the mutant changes nothing), with its literals fixed in P3.
- The text `Assurance.check input.claims (o.feasibleProfile ⟨e.1, e.2.1⟩ input code)` occurs twice
  in `Feasible.lean` (in `feasible?` and in the proof of `feasible_iff_check`), so it is not a
  valid target: a mutant there would not apply once. The rows target the body of
  `feasibleProfile` instead.

**Points found in the mapping (no rule is changed):**

1. **No counterpart of trial 6's L8 (disclosed).** O8′ above is a new kind, chosen after the
   independent review; it is not a reproduction of trial 6's L8, and no result about it is read
   as one.
2. **O7 rests on one theorem about the record's order.** If `generate_own_support` is not false
   under the O7 mutant, the pair is not caught under section 6.1 as written; this is stated in
   advance, and no rule is adjusted for it.
3. *Decided (coordinator, 2026-12-22):* B-own rows name theorems that state the checks, not those
   that assume them (above).
4. **Changed at `49b2f42`, for the P3 formats only.** A subject `subject site code` in the record
   of the selection and in the reasons of dropped offers is now reported as the site in clear,
   then `sha256:` and the SHA-256 of exactly `code` (`Offer.subjectRef_subject`,
   `Offer.reportRequirement_subject_eq`); at `3f69531` it was `sha256:` and the SHA-256 of the whole
   subject. A printer's message is `Offer.textRef` of the message, the same value as before. The
   grid's output format for dropped offers (section 4.3) is fixed in P3 against this form. No
   mutant target, named theorem, rule or class changes.

P3 is not reached, and the trial is not registered, until these rows exist.

---

## 6. Predictions and falsifiers

### 6.1 Part (a): critical pairs, by trial 6's counting rule, unchanged

A pair (Ak, T) is **caught** only if all of these hold (trial 6, "The counting rule", conditions 1
to 5, quoted with this file's names; source:
`research/selection-own-properties-trial-6/PREREGISTRATION.md`:743-775 at commit
`8c213a92bb85b8bee2a761071c483b94eb53e859`, the head of `claude/select-own-properties`; the
conditions at :747-756, the further rules at :758-775; bold of the source dropped):

1. "The library at E′ with Lk does not build. If it builds, the pair is judged as registered: it is
   caught only if a guard or theorem of Pj fails when the trial runs against that library." (here:
   F with Ak, pair of T)
2. "Each theorem that the pair's row names is in Lk's error set. The error set is attributed by the
   corrected tool ES (below) and quoted with its statement and first error."
3. "Each negation theorem of the row elaborates, and depends on at most `propext`,
   `Classical.choice` and `Quot.sound`."
4. "The identity check IS passes for each theorem named, and the wrapper's identity check passes."
5. "The selectivity theorem of each theorem named elaborates, with its \"value differs\" proof, and
   the negative control of selectivity passes. If the negative control fails, the outcome is **not
   caught**, never Incomplete."

Further rules, unchanged from trial 6: "a theorem that stays true under the mutation does not
catch, even if a prediction names it"; "Build failure is class B, never a catch"; where a row names
two theorems, both must meet conditions 2 to 5; "If condition 2, 3 or 5 fails, the pair is **not
caught**"; "If condition 4 fails, or an instrument self-test fails ..., the pair is
**Incomplete**. An Incomplete pair never makes S hold" (here: H7); descriptive rows never make a
pair caught; output mutants count in addition to the pairs, never in place of them. Where a
failure of a condition is a resource shortage, section 6.1a classifies it as Incomplete (the one
difference from trial 6, section 8.3).

**Falsifier of (a):** any critical pair not caught.

### 6.1a Every failure falls into exactly one class

| Class | What it is | How it is told | Outcome of the row |
| --- | --- | --- | --- |
| Semantic refutation | a counterexample or a mismatch: tool E reports a difference that P3 does not list, or a listed one that does not differ (B1); F does not build, a listed theorem uses an axiom outside `propext`, `Classical.choice` and `Quot.sound`, or `sorryAx` (B2); a grid cell differs from the reference (B3); an output mutant differs on no cell (B4); a soundness row is reported by SC (B5); a positive or negative control gives the wrong answer | the comparison or the check, as worded | **refuted** |
| Mutant not caught | a mutant is degenerate (section 5.3.3): its target text matches other than exactly once, or the mutated definition itself does not elaborate (trial 4 Amendment 2: "A mutation that does not build is recorded as \"not built\", and does not count as caught"); the library with the mutant does not build and a named theorem is absent from its error set; a negation theorem fails to elaborate for any reason other than a resource bound; a selectivity row or its negative control fails. (Not in this class: a build failure whose error set contains each named theorem of the pair; that is the catching path of conditions 1 and 2 of section 6.1, and the pair is then judged by conditions 3 to 5.) | conditions 1 to 5 of section 6.1 | **not caught**, which refutes (a) |
| Method gap | condition 4 (IS) is not met, or an instrument self-test (tool E, ES, IS, SC, `compare.py`, the reference's) fails in the run | the self-test or IS output | **Incomplete** |
| Resource shortage | an elaboration stops at `maxRecDepth` or `maxHeartbeats`, or a step reaches the wall-time limit of section 9 | Lean's messages "maximum recursion depth has been reached" or a deterministic timeout naming `maxHeartbeats`, matched by patterns fixed in P3; the time limit by `run.sh` | **Incomplete**, except on the B-own rows (section 5.4), where the bound is part of the property and an overrun refutes (**not caught**) |
| Environment failure | the machine restarts, a process is killed, the disk floor is reached, a tool or pinned input is unavailable, an integrity row fails | the log, the console, the disk samples, I1 to I8 | **Incomplete** |

A failure is put in the first class whose test it meets, in the order of the table, so that a
message that matches a resource pattern but shows a counterexample is a semantic refutation.

Pair-level and row-level rules:

- **A pair not caught under one condition stays not caught**, even if another of its conditions
  runs short of resources or meets an environment failure.
- **A mismatching cell observed before a stop decides B3 refuted.** A grid stopped partway with no
  mismatch so far leaves B3 Incomplete; one mismatching cell already printed refutes it.
- **The bound is part of a property only for the B-own rows** of section 5.4, for the reason and
  by the decision condition stated there. For every other row, proving within a bound is not part
  of H7, and a resource shortage is Incomplete.

### 6.2 Part (b): at F, without mutation, and the output mutants (critical)

- **B1, statements.** Tool E at main and at F reports exactly the declarations listed in P3 as
  added, removed or restated, with its self-test passing.
- **B2, build, theorems, axioms.** F builds; `tests/library/check.sh` passes at F; each listed
  theorem depends on at most `propext`, `Classical.choice` and `Quot.sound`; no `sorryAx`.
- **B3, agreement.** The grid printed at F equals the reference's output on every cell.
- **B4, output mutants.** Each output mutant of A1 to A12, O6, O7, O8′ and H1 to H3 differs from the reference on
  at least one cell.
- **B5, soundness.** For each statement `Stmt` that a part (a) row names, the trial theorem
  `Spec-T : Stmt specDef` elaborates, where `specDef` is a Lean definition written in P3 from
  `SPEC.md`'s words in the trial directory, using the types of F but none of the functions of
  section 2. Each `Spec-T` is checked by trial 6's closure check SC (no reached constant is a
  function of section 2, a listed theorem, or `sorryAx`), with SC's direct and transitive negative
  controls flagged, and is within the axiom bound. A report falsifies that row.
- **B6, positive controls** (section 6.3) give the stated answers, at F and in the reference.
- **B7, controls.** Every negative control of section 6.4 is flagged; every instrument self-test
  passes.
- **B8, integrity.** I1 to I8 of section 7.3 pass.

**Falsifier of (b):** any of B1 to B8 falsified as worded, or a control serving it not caught.

### 6.3 Positive controls

Cells whose answers `SPEC.md` states from the design notes: a covered and fitting case, an unknown
cover, a refuted cover; a plan at the Rust site and `unfit .site` at WGSL; a tested-only entry with
no plan but with values and a link requirement; a tie decided by structure where the label order
would choose otherwise. The reference's self-test on the hand-computed cells of `SPEC.md`.

### 6.4 Negative controls (each must be flagged)

- **Reference tamper:** a copy of the reference with one changed byte fails the hash check.
- **Comparison control:** a copy of the reference output with one cell changed is reported by
  `compare.py`, naming the cell.
- **Wrong reference:** a registered faulty variant (it gives `fits` for an unknown cover) disagrees
  with F on at least one cell.
- **Extra axiom:** a scratch theorem using an extra axiom is flagged by the axiom tool.
- **IS controls:** three registered wrong statements (a changed relation, a swapped binder order,
  an explicit binder) are rejected.
- **Selectivity control:** "the definition equals the specification" is shown false for each
  selectivity definition, as trial 6's `StmtEq` control.
- **Guard twins:** each `#guard` of the harness has a twin with its expectation inverted, which
  must fail.
- **Import scan:** a scratch copy of the reference that imports a trial module is flagged.

---

## 7. Instruments and the environment

### 7.1 Instruments

| Instrument | From | Use here | Self-test, before registration |
| --- | --- | --- | --- |
| Tool E (statement diff) | trial 4, expectation corrected in trial 5 | B1 | trial 5's corrected self-test |
| ES (error-set attribution, corrected) | trial 6 | condition 2 | trial 6's registered self-test on trial 5's log |
| IS (identity of a statement) | trial 6 | condition 4 | its three negative controls, on fixtures that are not rows here |
| SC (closure check) | trial 6 | B5 | its two negative controls, on scratch fixtures that are not rows here |
| `mutate.py` (trial copy) | trial 4 | Phase M | each replacement applies once to a copy of F and leaves every other line byte-equal (text only; no build) |
| `compare.py` | trial 4 | B3, B4 | its `--selftest` |
| `twins.py`, `shards.py`, `imports.py` | trial 4, as used by trials 5 and 6 | B2, B7 | unchanged |

A self-test that fails before registration stops registration; it is fixed and re-reviewed.

### 7.2 Readiness of the trial code (outcome-neutral only, before registration)

- every trial file parses (parse only);
- the trial's fixtures, `specDef`s and `Stmt` propositions elaborate, and no proof of any outcome
  row (negation, selectivity, identity, soundness, `#guard`) is elaborated or evaluated;
- **no wrapper copy is elaborated before registration.** Whether a wrapper elaborates is a Phase M
  result (a degenerate mutant shows there). Elaborating any wrapper starts the trial, under the same
  recording rules as Phase M (section 0 and section 5.3): it is recorded and published, and a stop
  after it is Incomplete or refuted, never nothing;
- the warm build time of F unmutated is measured (it is not an outcome: F's build is known from its
  CI).

A row that still does not elaborate in run 1 is classified by section 6.1a.

**Calibration (P1c, before registration, outcome-neutral).** Its purpose is a resource estimate and
a health check of the harness, on inputs independent of the targets.

- *May be run:* builds of `main` and of F unmutated. Building F elaborates every listed theorem of
  F, so it shows what B2 checks; it only confirms what F's CI already shows, it is recorded, and B2
  in run 1 is a re-check of it, not a new observation. A build of F that fails here is recorded and
  published and makes the trial unregistrable until the maintainer decides; scratch
  elaborations of `decide` and `simp only` problems of the same shape and size as the trial's
  negation and soundness theorems, stated over standard types and over fixtures of `main` that are
  not declarations of section 2 (lists of intervals, of requirements, of keys of the grid's size);
  `run.sh` end to end with a dummy grid and a dummy printer that read no declaration of F; the
  self-tests of section 7.1; disk and time sampling.
- *May not be run:* any trial theorem about a listed theorem of F, any mutant, any wrapper copy,
  any negation,
  selectivity, identity or soundness theorem, any `specDef`, the grid at F, and the reference.
- *The problem list is committed before P1c*, since the trial's own shapes do not exist until P3:
  for each calibration problem, its form (`decide` or `simp only` with listed lemmas), its types,
  and its sizes (lengths of interval, requirement and key lists; number of grid cells), chosen to be
  at least those of the grid of section 4.3 and of the largest literal inputs of sections 5.1 and
  5.4. Nothing may be added to the list after P1c starts.
- *What it sets:* `maxRecDepth`, `maxHeartbeats` and the wall-time limits, each **4 times** the
  largest need measured in calibration (rounded up), fixed in P3 with the calibration record. Until
  calibration is done, the values of section 3 are placeholders.
- *Limits of the factor 4.* It is an empirical choice, not derived from anything. Calibration
  inputs may not represent the targets' cost. A target that needs more than the bound gives a
  resource shortage: **Incomplete**, not a refutation, except on the B-own rows, where it refutes
  (section 5.4). The factor is fixed before any target runs and is not revised after.
- The calibration record is committed with P3 and is not a result of the trial.

### 7.3 Integrity rows (run 1, before any outcome)

- I1: F's tree id and every row of the blob table equal Amendment 0.
- I2: F is the remote head of the trial's draft pull request or an ancestor of it.
- I3: neither E′ nor E nor C1 is an ancestor of F.
- I4: `Selection.Candidate` at F has no field `own`; none of E′'s five theorem names occurs at F.
- I5: the target text of trial 6's L6-L8 and K1-K3 does not occur in F's `Select.lean`.
- I6: the hashes of every P3 text, `SPEC.md`, the Phase M table and the reference equal those
  committed.
- I7: every check compares full 40-hex ids; `LC_ALL=C`; no `GIT_`, `LAKE_` or `ELAN_` variable is
  set by the caller.
- I8: the cache's manifest equals the registered manifest before and after the run.

A failure of I1 to I6 is a failure of the pinned inputs, and the trial is **Incomplete** (it has
begun). I7 and I8 may be corrected before run 1 starts only for the environment items listed in
P3.

---

## 8. Verdict and acceptance rule

### 8.1 The rules taken unchanged from the policies

From `docs/placement-policy.md` at main (version 7), quoted:

- Policy:58: "A trial is a run of the result, or of an earlier version of it that the record maps to
  the result placed, at one pinned commit that nothing on `main` builds on. In a trial, code outside
  the result's own modules uses the result and checks what it states, and the outcome is recorded
  and reviewed. Fixtures and negative controls inside the result's own modules are part of the
  result: they do not make a trial on their own. ... A trial whose hypothesis was refuted, or which
  was inconclusive, is still a trial: its findings change the result or are written into its
  boundaries (`common.boundaries`)."
- Policy:81: "The incubation of a unit holds when its record has at least one trial with every item
  above." Policy:86: "each theorem marked changed or new stays within the responsibility that a
  trial tried; where it does not, a further trial is due before the unit is placed."
- Policy:90: "A record shows incubation and nothing else. It meets no criterion ... A proof or a
  test in a trial does not stand for one here."
- Policy:216-218: "an agent's statement alone, or a reference that was not checked, is not valid
  support." "Evidence that was checked and found not to hold (a proof that does not compile, a check
  that did not run) is invalid, not a refutation of the claim."
- Policy:291: "No update relaxes a criterion, extends a responsibility beyond its reference, or
  drops a guarantee".
- Policy:319: "the outcome of that assessment is eligible or insufficient: a result with invalid
  evidence, a conflict or a refutation is not placed under this section".

From `docs/experiment-acceptance-policy.md` at main (version 0.3.0, report-only), quoted and
applied to this trial's rows:

- "1. Unknown is unmet. A requirement whose fact is unknown is not met, and an applicability that is
  unknown means the requirement applies."
- "2. No compensation. No requirement is offset by another, by a count of met requirements, or by a
  statement of the author."
- "3. No self-attestation. A success flag, an artifact, a label, a commit message or the exit status
  of `check.sh` is an output of the untrusted run. It is evidence only where a requirement names it,
  and then only together with the fact that the trusted side establishes."
- A-oracle: "Each generated target has an oracle that does not come from the generator under test
  (a compiler or validator, vectors from an independent reference) and a negative control that the
  check shows to fail (a mutant, a changed count)".

Neither policy has a clause about mutations. The counting rule of section 6.1 is trial 6's own,
taken unchanged; the rule for a degenerate mutant (section 5.3) is stricter than trial 6's.

### 8.2 The verdict, fixed in advance

- **H7 holds** only if both parts hold: (a) every critical pair is caught; (b) B1 to B8 hold.
- **Refuted as registered** if any part of (a) or (b) is falsified as worded, or a control serving it
  is not caught.
- **Incomplete** for rows whose method is not met; H7 is then Incomplete unless a critical part is
  refuted. An Incomplete row never makes H7 hold.
- Error sets, build times, repaired mutants and anything formed after a result are descriptive; a
  narrower reading formed after a result is labelled post hoc and does not replace a verdict.
- **Run 1 is the registered run.** A later run is supplementary, and a post hoc fix changes no
  verdict.
- **Resource bounds.** The bounds are set by calibration on independent inputs (section 7.2) and
  fixed in P3; they are never measured on a trial theorem, a mutant or a wrapper. A bound exceeded
  in the trial is a resource shortage (section 6.1a): **Incomplete**, not a refutation, except on
  the B-own rows (section 5.4), where the bound is part of the property and an overrun refutes.
- **One formal verdict (D9, decided).** The trial has one formal verdict, for H7 as a whole. Each
  part's observations, the properties that held, the missing evidence and the cause of each failure
  (by its class of section 6.1a) are recorded individually in the record. Splitting the formal
  verdict after the results, to read a success of a part or a unit, is not allowed.

### 8.3 Where this trial's rules differ from trial 6, and why

- **Resource shortage is Incomplete, except on the B-own rows.** Under trial 6, a negation theorem that did not elaborate
  failed condition 3 and its pair was not caught, whatever the cause; trial 6's run 1 was refuted
  in this way after `maxRecDepth` (and its own record, `research/selection-own-properties-trial-6/results/RUN1.md`:38-40 at
  `8c213a9`, calls that "a defect of the trial code ...
  not evidence about the five theorems"). Here a bound exceeded is Incomplete, because proving
  within a bound is not part of H7. This makes a resource shortage no longer a refutation; it does
  not make it a success: an Incomplete row never makes H7 hold.
- **A degenerate mutant is not caught** (section 5.3.3: the target matches other than exactly
  once, or the mutated definition itself does not elaborate), where trial 6 made its pairs
  Incomplete: stricter. This is not a rule that a non-building library is not caught: a library
  that does not build with each named theorem in its error set meets section 6.1's conditions 1
  and 2, as in trial 6, and is then judged by conditions 3 to 5.
- **A calibration phase (P1c)** before registration, on inputs independent of the targets, sets the
  bounds. Trial 6 had a feasibility step limited to elaborating its specification's definitions; it
  fixed no bound from a measurement.
- **Phase M before the reference.** Mutants are built, and the trial begins, before the reference
  is written; trial 6 had no independent reference of this kind, and built no mutant before its
  run.
- **A wall-time overrun is Incomplete** (a resource shortage), as an environment stop was
  Incomplete in trial 6's confirmation registrations.
- **Unchanged from trial 6 for the B-own rows:** a resource overrun on those rows is a refutation
  (section 5.4), as in trial 6's run 1.
- **Everything else is unchanged**: conditions 1 to 5 and the further rules of section 6.1, the
  verdict structure, run 1 as the registered run, and the stop rule.
- Trial 6's verdicts, and every refutation and Incomplete of trials 4 to 6, stay as recorded; this
  difference applies to this trial only and re-reads none of them.
- **What a holding verdict would and would not show.** It would show the rows above, at F, under
  these inputs. It would not show any property of a later commit, any carried boundary (section
  10.3), that the named theorems determine the definitions, or anything about generated code on a
  device. It meets no placement criterion (Policy:90).

---

## 9. Budget and stop rules (within the existing ceilings)

- **Ceilings used.** One Lean build at a time, `LEAN_NUM_THREADS=1`, free disk at least 350 MB
  before each build (trial 6, "Resources":
  `research/selection-own-properties-trial-6/PREREGISTRATION.md`:861 at `8c213a9`), and A-resources' "`timeout-minutes` at most 60".
- **Time.** Registration only if the calibrated estimate (section 7.2), times 1.5, is at most 60
  minutes for each of Phase M and run 1. Each aborts at 60 minutes wall time (a resource shortage:
  Incomplete).
- **Size.** 15 library mutants (A1 to A12, O6, O7, O8′) and 18 output mutants (those and H1 to
  H3); the grid fixed in P3.
- **Detached run.** `run.sh` is started detached from any agent tool time limit, sets the variables
  of the pinned cache directory and of the scratch directory, `LC_ALL` and `LEAN_NUM_THREADS`
  itself, flushes each line to the log, and samples free disk at each step.
- **Stop rules (D7 settled, strict).** Once the trial has begun, any stop before run 1's summary,
  for any reason (restart, kill, the disk floor, the time limit: an environment failure or a
  resource shortage of section 6.1a), makes every row not yet decided **Incomplete**; rows already decided keep their outcome. The partial log, console and disk
  samples are kept. Nothing is run again under this registration, and there is no restart or shard
  rule. A further trial of F, or of a later head, needs the maintainer's approval before it is
  registered and states how it differs from this one; it is never this trial renamed.

---

## 10. Recording

### 10.1 Where (design choice D3, settled)

A research directory `research/offer-interface-trial-7/` on a branch whose base is F, with a draft
pull request (route 3 of Policy:64). Nothing is merged; no record of trials 4 to 6 or of #856 is
edited.

### 10.2 What

- From P5 on: the Phase M table, each build log, the reference and its hash, `results/RUN1.md` with
  the verdict of every row and its log line, and the SHA-256 of each log as written.
- The incubation record of the feature, added only by a placing pull request, lists every trial of
  the area in order, trials 4, 5 and 6 (with every confirmation registration of trial 6) quoted
  unchanged with their sources, and this trial, so the count and order of trials are visible.
- An independent review of the results, naming the commit of run 1.

### 10.3 Carried boundaries (stated for this candidate, whatever its verdict)

- **B-own** (for F, in the rebuilt form of section 5.4: a chosen offer has passed
  `Assurance.check` on its own asks and further requirements before selection; this trial is not
  evidence for the earlier design's `Selection.Candidate.own` inside `selectWith`). Earlier form:
  how a candidate's own or per-candidate requirements are asked relative to the profile
  in selection (as written, before the profile, not retargeted). It was refuted as registered for S
  in trials 4 and 5 and for E′ in trial 6, and those verdicts stay. For F it is decided only by the
  rows of section 5.4; until they exist the trial is not registered. It covers the three overlaps of
  section 1.3: rows A11 and A12 decide nothing of it; trial 4's O and F "Holds" are about superseded
  drafts; `Offer.asks` is decided for its content by section 5.1 and for its combination with the
  profile only by section 5.4. A result about F backs neither S, E′ nor #853's sentence.
- Whether the theorems of selection catch mutations of `Candidate.profile`: not decided here.
- Properties stated in words and by no theorem at F (H1 to H3): recorded as not stated by a theorem,
  whatever part (b) shows.
- The content of the code-link requirement (D11 settled, strict): only its presence and fields, as
  `asks_link` states them, are claimed; its provisional content is not.

---

## 11. Decisions

### 11.1 Settled in this draft (strict side)

- **D4.** Both parts are critical: (a) theorem adequacy and (b) reference agreement, output mutants
  and soundness.
- **D7.** No restart or shard rule; any stop before the summary leaves undecided rows Incomplete.
- **D8.** Held-out mutants H1 to H3 are critical output mutants in part (b); they have no part (a)
  pair, and their properties are recorded as not stated by a theorem.
- **D11.** Only the presence and fields of the code-link requirement are claimed.
- **Former D5** is removed: once Phase M begins, nothing allows a trial to be left unrecorded.

### 11.2 Design choices, stated

- **D3.** Route 3: a research directory on a branch based at F with a draft pull request.
- **D6.** `SPEC.md` is written by a run that wrote no commit of F, from the design notes' stated
  properties only, with the checks of section 4.1.
- **D12.** The assurance-policy trial (#856) is listed as context, not as a carried record: its
  candidate and responsibility differ.

### 11.3 Decided by the maintainer (2026-12-22)

- **D2.** F is frozen only after the rebuild reaches the generation step. Section 5.4 lists what
  this file must gain before P3.
- **D9.** One formal verdict for the whole trial; per-part observations, the properties that held,
  missing evidence and failure causes are recorded individually; no split of the formal verdict
  after results to read a success (section 8.2).

### 11.4 The two gaps before registration (settled at F), and what stays open

Registration and execution were approved on 2026-12-23 (see the status paragraph). The two gaps that had to be settled before F could
be frozen are **settled at F = `49b2f42`** (and were at `3f69531`; the three later commits do not
touch collection, selection or the order of the input), as below (read from the code; nothing was
built or run). The rows of section 5 are written against F as it stands (section 5.4.1).

- **Input order: settled at F, with no remaining dependence.** A research run before this draft
  found that two offers with one candidate identity and equal summaries but different contract
  domains gave, in the two input orders, a different contract and proof in the returned plan and
  different labels. (The earlier candidate `a1d32bc` sorted offers before merging and kept a stated
  dependence for equal identity and label.) At F **`Offer.collect` merges nothing**
  (`Collect.lean`:85-111): `classify` returns an offer only when exactly one input offer has its
  `CandidateId`; two or more, **exact duplicates included**, are a `Collision` naming the
  `CandidateId` and the labels of all of them, sorted (`sortLabels`), and no offer at all is
  returned (`collect_error_iff`, `collect_error_mem`, `collect_error_complete`). When nothing
  collides, `collect` returns the input itself, in its order (`collect_ok_iff`, `collect_ok_eq`).
  **There is no sort before `collect`** (`Offer.sorted`, `sortKey`, `offerOrder`, `lexOrder` and
  `sortedInput` are removed; `Generate.lean`:101-106 lists the removals). `Offer.generate_perm`
  (`Generate.lean`:1206) states that the result, a refusal included, is the same under **every**
  permutation of the offers, **with no hypothesis**; `generate_order` and `generate_perm_of_nodup`
  are removed. Collisions are reported sorted by `CandidateId.order` with sorted labels
  (`sortCollisions`). The code states no remaining order dependence. What it states instead:
  offers that differ only in a contract's domain cannot be told apart from exact duplicates (a
  contract has no comparable form of its domain), so both are refused, and a caller removes its
  own duplicates before calling (`Collect.lean`:35-39; `Generate.lean`:88-95).
- **Five design points from an independent verification: settled at F**, each as follows.
  - (a) *A profile cannot vanish silently.* `GenerationInput.profile` has no default
    (`Feasible.lean`:98-110); a non-empty profile refuses generation (`Offer.generate_profile`,
    `.profileUnsupported`) and the selection (`Offer.selectFeasible_profile`).
  - (b) *Selection takes only collected offers, by type.* `Offer.selectFeasible input c` takes
    `c : Collected input.offers`, a structure that holds the proof `Offer.collect raw = .ok offers`
    (`Feasible.lean`:113-122); no other list is selected from.
  - (c) *Merging.* **Settled differently from the draft's wording.** Nothing is merged: any
    repeated `CandidateId` collides, whatever the offers state (claim ids, fits, proofs,
    accuracies or domains; exact duplicates too), so the draft's "different comparable contract
    ranges collide" is subsumed, and there is no representative to choose. A contract carries no
    comparable form of its range, which is why the code refuses every repeat rather than compare.
    The record's `merged` field is kept and holds the single label of the offer chosen, which is
    the only input offer with its `CandidateId` (`GenerationRecord.merged`, `Offer.generate_merged`,
    `Generate.lean`:1571). Still stated as not visible to generation: the axioms a proof relies on
    (checked by the axiom check of the module that states the proof).
  - (d) *An objective without a value refuses, also with one feasible offer.*
    `Offer.missingObjective` checks every objective at every feasible offer, including when there is
    one (`Feasible.lean`:288-294); `Offer.selectFeasible_missingObjective` states the refusal (under
    an empty profile and no reserved further id).
  - (e) *The code-link claim id.* **Now two cases:** a further requirement of the request with the
    code link's claim id refuses the selection, naming the id (`reservedClaim codeLinkClaim`,
    `Offer.selectFeasible_reserved`); an offer with an entry claim of that id is **dropped**, as
    `reservedClaim codeLinkClaim`, **before its site is checked** (`Offer.feasible?`,
    `Feasible.lean`:193), so the drop names it, and it is never chosen
    (`Offer.selectFeasible_reservedEntry`); the other offers proceed.
- **Record consistency (a further change at F).** Every refusal of the selection before the
  selection runs (profile, reserved further id, missing objective) returns the unrun record
  `unrunRecord` (nothing considered, decision `refused`), and a refusal after the checks is the
  selection's own, `notChosen`, with the record of the feasible candidates
  (`Offer.selectFeasible_error`, `Offer.selectFeasible_error_notChosen`,
  `Offer.generate_selection_refusal`, `Generate.lean`:1513). At the level of `Offer.generate`, a
  non-empty profile and collisions refuse before the selection and carry no selection record
  (`.profileUnsupported`, `.collisions`).

Still open:

- **D1.** Is F a product candidate "not E′ in substance"? *Recommendation:* decide it on Amendment
  0's disclosure (for each file of F: copied, adapted or written anew from E′, E or the superseded
  offer drafts, with blobs); the checks of section 1.3, repeated at F = `49b2f42`, show no shared
  commit and no shared blob with E′ or E in any file F changes. A draft of that disclosure is kept
  beside this file (`D1-disclosure.md`); it is input to the decision, not the decision. It reports
  that `Generate.lean` is adapted in part from the superseded draft #866 (its report-by-reference
  and support-specification sections), that `GenerateExamples.lean` now is too (examples carried
  over from #866's, through `Offer.generate`), and that `Feasible.lean` reuses the theorem names of #847 and
  #866 with new statements.
- **D10.** Decided 2026-12-23: registration and execution approved, as trial 7, F as the
  candidate, under the directory of section 10.1. D1 is decided on Amendment 0's disclosure.
