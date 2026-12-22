# Evidence contracts, P1-b: design B against design C′ (results)

**Outcome under the registered rule: design C′ is excluded at step 1, because its build was invalidated twice
(`PREREG-P1-AMEND.md` §10 step 1, §9). By HA5, the comparison is reported "not blind". Design B is the only
design left, and the rule stops there.** Both invalidations of C′ have procedural causes, not design causes
(§2.1). Steps 2–8 are computed below for information only. Step 2 also favours B: 71 against 80 unchecked
user-written facts.

- **Pre-registration.** `PREREG-P1.md` §8–§12, as amended by `PREREG-P1-AMEND.md` §9, §10 and §14 (HA4, HA5).
  The committed protocol is in `p1/`: `P1-BRANCH.md`, `SPEC.md`, `BUILDER-BASE.md`, `COUNTING.md`,
  `QUESTIONS.md` and `SEALED.md`. The sealed files are in `p1/sealed/`.
- **Base.** Product `main` `fee578ce`, and P0's core at `1e436f8` (`README-P0.md`).
- **Inputs.** The accepted re-run builds are in `p1/builds/X/` and `p1/builds/Y/`. The coin assigned X = B and
  Y = C′ (`p1/sealed/RENAMING.md` §1; byte 107, odd). The scoring records are in `p1/scoring/`.
- **Labels.** These are as in P0:
  - **[proof]**: a Lean theorem, compiled by the integrator's `lake build` of each tree (`p1/INTEGRATOR-LOG.md`
    §14);
  - **[exh]**: exhaustive over a stated finite set;
  - **[meas]**: a measured or counted result;
  - **[code]**: from reading the code;
  - **[hyp]**: a hypothesis.

  "Compiled" means that the integrator's build completed. No build was run for this report, because the build
  slot was held by another study.
- **Status.** This is research only. No product file and no P0 module changed (§2.1, step 1b). Whether anything
  moves into the product is the author's decision.
- **Post-hoc counts.** Where the registered procedure gives no counting rule, this report writes one and labels
  the result post hoc. That covers the step 5 and step 7 values and the sensitivity readings of §4. None of these
  enters the registered decision, which step 1 settles.

## 1. What was compared, and the blinding record

### 1.1 The comparison

- **Common core.** Both designs are reached through P0's core (`EContract`, `Serves`, `Evid`, `Admit`), each
  through its own adapter:
  - B through `reqOfCandidate` and the adoption record `AdoptedE`;
  - C′ through `reqOfLink` and the adoption record `LinkE`.
- **Builds.** Each design was built by one fresh-context builder from one written spec (`p1/SPEC.md`). Each build
  contains:
  - meaning sentences and `denote_iff` theorems;
  - T1–T8;
  - the twelve examples E1–E12;
  - 21 core controls restated through the adapter;
  - the eight shared mutants.
- **Measures.** Two kinds:
  - **Blind counts.** Two blind counters counted UUF over E1–E12, and a third counter settled their
    disagreements.
  - **Comprehension test.** There were six blind reviewers, three per design. Each answered twelve questions.
- **The decision rule** is `PREREG-P1-AMEND.md` §10. It has eight ordered steps, and each step either decides
  or ties.

### 1.2 Runs, audits and invalidations

| run | read-audit hits (registered rule, `PREREG-P1-AMEND.md` §9, as applied in `INTEGRATOR-LOG.md` §6) | verdict |
|---|---|---|
| X (B), run 1 | 2 path hits. Both are writes of the builder's own files outside its tree: a scratch Lean file moved there, and a backup of its own `Examples.lean`. Nothing outside the tree was read (§9) | invalidated (1st) |
| Y (C′), run 1 | 1 path hit: an empty file written outside the tree, which the builder reported itself (§10) | invalidated (1st) |
| X (B), re-run | none (§12) | **accepted, blind** |
| Y (C′), re-run | **token `Adopted`: 6 hits**. All six are in the builder's own writes, its report, or a print-back of a file it had just written. The first occurrence is its own write of `Basics.lean`, where it defines `def Adopted` with the comment `SPEC READING: "an adoption record with these data" is Adopted …`. No tool result before that write contains the string (§13) | **invalidated (2nd)**, by the coordinator's verdict applying the rule without a waiver (§15) |

- **Build checks** (§12–§14) [code]:
  - Both re-runs build: 105 jobs (X) and 103 jobs (Y).
  - Each adds exactly four files and changes no tracked file.
  - No `sorry`, `axiom`, `native_decide` or `bv_decide` occurs.
  - No warning comes from a `research/p1b/` file.
  - The axiom listing of the re-run builds is not recorded.
- **Re-integration is not recorded.** BUILDER-BASE §7 requires copying each `P1b/` into the full tree and building
  it there, and that has not been done.

### 1.3 Deviations of the integrator, INT-D1 to INT-D10 (`p1/INTEGRATOR-LOG.md` §4, §8, §11)

| # | deviation |
|---|---|
| INT-D1 | The neutral prune was emitted by a script, not by hand. It was checked by a deletions-only `diff` and by equality of signatures and axioms: 740 rows, all of them in the full tree's listing |
| INT-D2 | The X tree has one more file, `P1Design/OwnFixtures.lean`, with B's own fixtures `fixedB`, `splitB` and `fixedWideB`. The Y adapter defines its fixtures inline |
| INT-D3 | `r6_meets` was deleted from both adapter halves, because its statement names both designs |
| INT-D4 | One docstring was deleted from the Y adapter, because it named the other design's fixture |
| INT-D5 | Section headings with no declaration left were deleted, as was the `Properties` module docstring and the adapters' section headings |
| INT-D6 | The product's `.lake` build cache was copied into each tree. It contains none of the other design's identifiers |
| INT-D7 | The "no other design" grep was read per tree: in the Y tree, `C′` and `DesignC` name its own lineage |
| INT-D8 | A one-line preamble was added above each builder prompt. It names the working directory and the build variables, and is the same for both trees except for the directory |
| INT-D9 | The builders ran one after the other, not concurrently, because only one Lean build may run at a time |
| INT-D10 | One sentence was added to both re-run preambles: keep temporary files inside `research/p1b/P1b/` |

Deviations recorded before the build, in `P1-BRANCH.md` §3:

- **P1D1.** P0's adapters are kept as the one spec, although H5 is refuted on its import clause.
- **P1D2.** The two prompts are identical except for the label.
- **P1D3.** The coin and the renaming map were sealed by sha256, not committed in clear.
- **P1D4.** Comprehension is scored against the Lean harness, not against the sealed prediction.

### 1.4 The experimenter's edits to the packets (`p1/scoring/PREPARATION.md`, `SCORING.md`)

- **The sealed files were verified before scoring.** Both hashes equal `SEALED.md`: `f3c949f0…7d7c` and
  `af469f7e…742b`.
- **J1.** The renaming map required a Y token to go. Y's builder-coined type `Adopted` was renamed `Adoption` in
  the Y packet, which is the name X's builder chose for the same concept.
- **J2.** Two edits were made to the header of the Y design file.
  - Predecessor names became the label "Y" and "an earlier study".
  - The phrase " (post-hoc, after the review of the results)" was removed by the experimenter at 11:22Z. It told
    a reader of Y that Y had been revised after a review, and X's packet says nothing of the kind about X.
- **J4.** The builder's `Basic(s).lean` was added to each packet, because the examples cannot be read without
  `Adoption`, `admitted` and `refused`.
- **Section markers.** Comment-only section markers were added to the counting copies: 38 lines for X and 32 for
  Y. Shared preamble declarations were charged to the first example that uses them (J8).
- **Cross-check command.** The cross-check `awk` range was adapted to those markers. The committed form was also
  run.
- **Counter procedure.** The counter procedure file is `COUNTING.md` §1, §2 and §4 verbatim, except for one
  sentence that named a design record.
- **Harness, Q10.** In the harness, Q10's positive item did not compile, because `decide` proved it false. It was
  negated, as the sealed rule allows. The scoring value is "no", and the sealed key "yes" is reported as a missed
  prediction.

## 2. The decision rule, step by step

### 2.1 Step 1, exclusion (decides)

| criterion | B (X) | C′ (Y) |
|---|---|---|
| (a) A registered safety property refuted? (RE P1, P2, P5, P6, P9; P0 EC1–EC8, EC10; T3; T8) | **No** [proof]. T3 is `T3_meets` and T8 is `T8_subject_alone`. EC1–EC6 come through the adapter (`T7_contract`, `T7_rows`), EC7 through `E12_outcome` (`EC7_range`) and EC8 through `T3_meets`. All eight mutants are killed. No theorem in the build states the negation of a listed property | **No** [proof]. The same: `T3_meets`, `T8_subject_alone`, `T7_contract` (EC1–EC6 and the rows), `E12_outcome` and `T3_meets`. All eight mutants are killed |
| (b) Does the minimal product proposal change an existing product declaration? | **0** [code]. The build adds four research files and changes no tracked file. The design and adapter import the product without editing it | **0** [code]. The same |
| (c) Build invalidated twice? | **No.** Invalidated once (run 1). The re-run is clean | **Yes.** Run 1 had a path hit and the re-run a token hit (§1.2) |
| **result** | **kept** | **excluded** |

- **Not separately instantiated in either build** [code]. `SPEC.md` folds these into T3, T7, T8, the controls and
  the mutants:
  - RE P1–P10 by name;
  - EC9 and EC10 as per-design statements (`PREREG-P1.md` §10).

  The core's EC10 (`admit_of_append`) holds for both designs alike. This is a gap of the spec relative to the
  pre-registration, and it is the same for both designs.

**The cause of the exclusion is procedural, not a property of design C′.** The evidence:

1. **Both first runs were invalidated in the same way.** Each builder wrote files outside its tree, without
   reading anything there (`INTEGRATOR-LOG.md` §9–§11). So the first invalidation is symmetric between the
   designs.
2. **The second hit is a word the shared spec suggests.**
   - `Adopted` is a regular English participle.
   - The shared `SPEC.md` uses the phrase "adoption record" 7 times, on 6 lines, and the builder's comment
     quotes it.
   - The first occurrence in the transcript is the builder's own write. No earlier tool result contains it.
3. **None of the six coined Y tokens occurred.** These are `CandidateRealization`, `CFit`, `toCandidate`,
   `reqOfCandidate`, `fixedB` and `DesignB` (§13).
4. **The two token lists were not equally exposed** [code].
   - X's list (`Impl'`, `Contract'`, `Link'`, `Assured'`, `LinkE`, `reqOfLink`, `implOf'`, `DesignC2`) holds no
     word that `SPEC.md` uses.
   - Y's list holds one such word, `Adopted`.
   - So the rule could invalidate a Y builder that only followed the spec's wording, and it could not do that to
     an X builder.
5. **What the evidence cannot settle.** The audit cannot tell coinage from recall. That is why the rule counts the
   hit anyway (§15), and this report does not overturn it.

### 2.2 Step 2, fewer UUF (for information: B would win)

| | B (X) | C′ (Y) |
|---|---|---|
| UUF (U + U0, summed over E1–E12), final after the third counter [meas] | **71** | **80** |
| C2* (secondary count) [meas] | 3 | 2 |
| counter agreement before the third counter (aligned rows) [meas] | 94.8% (689/727) | 96.3% (694/721) |
| of which: convention labels (`convName`) [meas] | 63 in all, 61 of them in theorem statements | 66 in all, 65 of them in theorem statements |
| UUF without the labels in theorem statements (counter 1) [meas] | 10 | 15 |
| UUF without any label (counter 2) [meas] | 8 | 14 |
| mechanical cross-check (`COUNTING.md` §4): committed `awk` / adapted to the markers [meas] | 16 / 40 | 93 / 93 |
| counters' written values: counter 1 / counter 2 [meas] | 712 / 706 | 706 / 711 |

- **Result.** The difference is 9, above the tie threshold of 2, so this step would decide for B. Without the
  labels, the difference is 5 (counter 1) or 6 (counter 2), so it would still decide for B.
- **The cross-check gap is a threat to validity.** For both designs the gap between the grep and the counters'
  totals is far above 25%. The grep counts only `field :=` lines, and X passes its adoption data positionally
  (`PREPARATION.md` §4). This is reported, not corrected.
- **No disagreement involves U, U0 or C2*** (`counter3.md`). The two counters' per-example UUF are identical in
  every example of both designs, so the UUF values do not depend on the third counter.
- **The UUF values outside the labels** [meas, counter 1 rows]:
  - B: `name` (2), `domain` (2) and `accuracy` (2), all fields the core does not read, and two hand-written
    evidence ids.
  - C′: `name` (3), `site` (3), five hand-written evidence ids, and three fields of the builder's own binary32
    claim helper (`evidence`, `scope`, `premises`).

### 2.3 Step 3, more registered properties proven (for information: tie)

| item | B (X) | C′ (Y) |
|---|---|---|
| T1–T8 [proof] | 8/8 (`T1_roundtrip` … `T8_subject_alone`) | 8/8 (the same names) |
| controls through the adapter, SPEC §6 [proof] | 21/21: K2, K3, K4, K5a, K7, KREF, KREF_limit, KREF2, KREF3, KF1, KSR, KSAMP_limit, KREF3_distinct, KF1_distinct, KCONV, KFUN and R1–R5 (`_own`). The adapter adds 6 more (K1, K5b, K6, KSUP, R5 tier 2, R6) | 21/21, the same list. The adapter adds the same 6 |
| shared mutants killed, SPEC §7 [proof] | 8/8 | 8/8 |
| `Ek_outcome`, E1–E12 [proof] | 12/12. Two are SPEC MISMATCH (E6, E7) | 12/12. Two are SPEC MISMATCH (E6, E7) |
| "not expressible" / "not applicable" | 1 `denote_iff` "not applicable" (B's product-only `Adopted`: no example constructs it) | 0 |
| convenience theorems (their own column) | `T1_roundtrip'`, `T5_inside_adopted`, `T7_rows`, `reqOf` | `adopted`, `refused`, `level_le_of_eServes`, `e6Est_admits_nothing`, `E6_distinct`, `E7_distinct`, `intervalsSub_length` |

- **Result.** Equal counts, so this step ties.
- **The two T8s differ in strength** [code].
  - B's `T8_subject_alone` holds for every `AdoptedE` whose subject and function are E9's, whatever its other
    data.
  - C′'s `T8_subject_alone` is E9's one data set, and it equals `E9_outcome.1`.
  - The committed measure counts presence only.

### 2.4 Step 4, clarity (for information: tie)

- **Comprehension** [meas]. All six reviewers scored 12/12 against the harness's values, so the means are 12.0
  and 12.0, a tie.
  - Every reviewer gave the same answers, including "no" on Q10, where the sealed key predicted "yes".
  - So the test hit its ceiling, and it does not discriminate between the designs.
- **`denote_iff` coverage** [proof]. Each design covers 4 of the 4 record types its examples construct, so this is
  also a tie.
  - B: `CandidateRealization`, `CFit`, `AdoptedE` and the pinned `Adoption`.
  - C′: `Impl'`, `Contract'`, `LinkE` and the pinned `Adopted`.
  - Neither builder wrote a `denote_iff` for a record its examples do not construct: B's product-only `Adopted`,
    and C′'s `Link'` and `Assured'`.

### 2.5 Step 5, extensibility diff for E7 + E8 (for information, post hoc: C′ smaller)

- **No committed script exists for this measure.**
- **The counting rule, written here** [code, post hoc]:
  - **new declarations:** those in sections E7 and E8;
  - **touched declarations:** existing declarations edited;
  - **user obligations:** proof terms the user supplies, one per required proof field of each admitted record
    (B: `fit` and `admit`; C′: `admit`), one per refusal, and one per auxiliary lemma;
  - **restatements:** extra writings of the implementation term, its subject or its contract.

| component | B (X) | C′ (Y) |
|---|---|---|
| new declarations (E7 + E8) | 9 + 8 = 17 | 10 + 7 = 17 |
| touched declarations | 0 | 0 |
| user obligations | E7: 3 records × 2 + 3 refusals = 9. E8: lemma `e8_holds` + 4 records × 2 + 2 refusals = 11. **20** in all | E7: 4 admissions × 1 + 3 refusals = 7. E8: `fixed_ne_h8` + `fixed_holds` + 5 admissions × 1 + 3 refusals = 10. **17** in all |
| restatements | 3: a second record of `fixedImpl` for tier 2 (`fixedWideB`, from B's fixtures); `fixedImpl` again in the evidence handle `hE8`; the contract `ct hE8 …` written twice | 2: `fixedImpl` again in the evidence handle `h8`; the subject literal `"e8:fixedImpl"` written twice |
| **sum** | **40** | **36** |
| sum without the post-mismatch `distinct` variants of E7 | 34 | 29 |

- **Result.** The difference is 4, or 5 without the variants, so on this count C′ would be smaller.
- **Where the margin comes from.** It is mostly B's `fit` proof per admitted record: 7 of B's 20 obligations.
  The per-tier restatement of the implementation contributes 1, and B's design-provided fixture supplied that
  record, so the E7 diff never writes it.
- **One more charge is possible.** B also added `E5Outcomes` inside E5 "so that E8 restates them". Charged to E8,
  it raises B's sum by 1.

### 2.6 Step 6, product delta of a minimal proposal (for information: tie)

**What the minimal proposal is.** It is the design and adapter declarations that E1–E12 and T1–T8 reach, on top
of P0's core, which both designs need alike [code].

| | B (X) | C′ (Y) |
|---|---|---|
| files added | 2 (design, adapter) | 2 (design, adapter) |
| declarations added (= public names; none is private) | 13: `CandidateRealization`, `.Statement`, `toCandidate`, `toCandidate_statement`, `.withProof`, `toSub`, `ofSub`, `ofSub_toSub`, `CFit`, `fit_iff`, `reqOfCandidate`, `AdoptedE`, `AdoptedE.meets_of_proven` | 11: `Impl'`, `Contract'`, `Contract'.Holds`, `implOf'`, `contractOf`, `contractOf_holds`, `realizationOf`, `realizationOf_implOf'`, `reqOfLink`, `LinkE`, `LinkE.meets_of_proven` |
| existing product declarations changed | **0** | **0** |
| whole design and adapter files, excluding the restated controls and fixtures | 22 | 17 |

- **Result.** The difference is 2, which is at the threshold, so this step ties.
- **Whole files would differ more.** Moving the whole files gives a difference of 5, which is not a tie: the
  design files carry an unused product-only adoption, nine declarations in B and six in C′.

### 2.7 Step 7, fewer user information items (for information, post hoc: C′ fewer)

- **No committed script exists for this measure**, although `PREREG-P1.md` §11.4 requires one. This is a gap in
  the protocol.
- **The count used here** [meas, post hoc]. It is taken from the counters' rows: every written value except a
  reference to a declaration by name (class C1). So it counts ids, strings, intervals, proof terms and
  assumption names.

| | B (X) | C′ (Y) |
|---|---|---|
| items, counter 1 / counter 2 | 412 / 416 | 395 / 400 |
| of which unchecked (U + U0) | 71 | 80 |
| of which proof terms (C3), counter 1 | 123 | 98 |

- **Result.** The difference is 16 or 17, against a tie threshold of 3, so C′ has fewer items. The excess is B's
  proof terms, mostly the `CFit` proofs.
- **Reading the counters' totals as the items reverses the direction.** On those totals, counter 1 gives 712
  against 706 and counter 2 gives 706 against 711. The third counter's resolution gives 712 against 710, which is
  a tie.

### 2.8 Step 8, declarations and lines (for information)

The counts are [code], by `grep` and `wc` on the build files.

| | B (X) | C′ (Y) |
|---|---|---|
| declarations, all `P1b` files | 171 | 144 |
| lines, all `P1b` files | 1290 | 1190 |
| examples file: declarations / lines | 83 / 530 | 76 / 537 |
| design + adapter (+ B's fixtures): lines | 217 | 173 |

### 2.9 Summary of the steps

| step | registered result | value |
|---|---|---|
| 1 exclusion | **C′ excluded** (invalidated twice). B kept | decides |
| 2 UUF | B 71, C′ 80 | would decide for B |
| 3 properties | 49 = 49 | tie |
| 4 clarity | 12.0 = 12.0; `denote_iff` 4 = 4 | tie |
| 5 extensibility | B 40, C′ 36 (post hoc) | would decide for C′ |
| 6 product delta | 13 against 11 | tie |
| 7 information items | 412 against 395 (post hoc) | would decide for C′ |
| 8 declarations / lines | 171 / 1290 against 144 / 1190 | — |

**HA4 (no product change) is not refuted for either design** [code]. **HA5 holds:** the comparison is labelled
"not blind".

## 3. The registered prediction against the outcome

**The prediction [hyp]** (`PREREG-P1-AMEND.md` §10): "Under P0's core, both designs reach step 2, where C′ is not
worse. The decision falls at step 5, in C′'s favour, because B restates the implementation per tier in E7."

| part | outcome |
|---|---|
| both designs reach step 2 | **refuted.** C′ is excluded at step 1, for a procedural cause (§2.1) |
| C′ not worse at step 2 | **refuted** as registered: 80 against 71. It is also refuted without labels (15 against 10, and 14 against 8). It holds only if labels are dropped *and* file placement is normalised (§4c), and then step 2 ties |
| decided at step 5 for C′ | **not reached.** For information, C′'s E7 + E8 diff is smaller (36 against 40, post hoc) |
| the mechanism named | **weak.** B's E7 does use two records of one implementation (`fixedB`, `fixedWideB`), but the second came from B's fixture, so it contributes 1 to the diff. Most of the margin is B's per-record `fit` proof |

## 4. Sensitivity

Each reading below changes one assumption. No winner is picked here.

**(a) The self-coined token is not counted.**

- **Step 1.** C′ has one invalidation, so HA5 is not triggered and the comparison is blind. Neither design is
  excluded: no safety property is refuted, and both product deltas are 0.
- **Step 2.** UUF are 71 against 80, a difference of 9, so this reading **decides at step 2 for B**.

**(b) Convention labels in theorem statements are not counted.**

- **With the token counted**, step 1 still excludes C′.
- **With (a) as well**, step 2 compares UUF without labels:
  - counter 1: B 10, C′ 15 (difference 5);
  - counter 2: B 8, C′ 14 (difference 6).

  So it **decides at step 2 for B**.

**(c) File placement is normalised.** The builders placed values differently, and the counting input covers the
example sections only [code]:

- **B kept some values outside the counted sections.**
  - T8 and the helpers are in `Basic.lean`: `Adoption`, `admitted` and `refused`, and the binary32 evidence
    helpers `claimOfG` and `runG`, whose `scope`, `premises` and `ev` are parameters.
  - Its mixed-subject record `mixedB` and `fixedWideB` (domain written by hand) are in the design-provided
    adapter and fixtures.
- **C′ wrote the same kinds of value inside the counted sections.**
  - Its binary32 claim helper `f32Claim` is in E2, with three U values.
  - Its own `implMixed` is in E9, with `name` and `site` (2 U), although its adapter provides `implMixedC`.
  - T8 is in E9 (1 label).

Two ways to normalise:

- **(c-i)** Remove C′'s placement-only values (6) and compare: 71 against 74.
- **(c-ii)** Add B's out-of-section values (4) and compare: 75 against 80.

Each reading then gives:

- **(c) alone, the token counted:** step 1 still excludes C′.
- **(a) + (c):**
  - (c-i): a difference of 3, so it **decides at step 2 for B, narrowly**;
  - (c-ii): a difference of 5, so it decides at step 2 for B.
- **(a) + (b) + (c):** UUF without labels are about equal:
  - (c-i): B 10 against C′ 10 (counter 1), and B 8 against C′ 9 (counter 2);
  - (c-ii): B 14 against C′ 15, and B 12 against C′ 14.

  Under this reading:

  1. All four comparisons are within 2, so **step 2 ties**.
  2. Step 3 ties (49 = 49).
  3. Step 4 ties (12.0 = 12.0; `denote_iff` 4 = 4).
  4. **Step 5 decides for C′** on the post-hoc count (36 against 40, or 29 against 34).

  This is the only reading that reproduces the registered prediction. It needs all three relaxations, and its
  deciding step rests on a count rule written after the results.

## 5. Findings both builders made independently

Both builders reported the same three items, in their first runs and again in their re-runs [code].

1. **E6.** It is a SPEC MISMATCH: `within 1` on `[0, 65535]` is **refused** at `tested`, where the spec predicted
   admitted. The estimate (status `unknown`) is filed under the same id and subject as the run, over the same
   range, and the product reads the weakest record over a range.
2. **E7.** It is a SPEC MISMATCH: `[65536, 93623]` is **refused** at `tested` with only `env:a` allowed, where the
   spec predicted admitted. The sampled run carries `env:b`, which is not allowed, under the same id over the same
   range.
3. **T6, read literally.** Both builders wrote a SPEC READING. In each design, "the computed ask" depends on the
   witness, because `askFor` takes its id from the evidence. Admission also needs `Serves` and the witness's own
   serving claim. So T6 is stated as: some witness serves, and the product gives no refusal for its ask.

**Both resolved E6 and E7 the same way** [proof]. Each filed the record under a distinct id (`E6_distinct`,
`E7_distinct`), and the predicted outcome then holds.

**The comprehension harness met the same mechanism, at Q10** [proof]. The exhaustive run under `env:a` defeats the
sampled run under `env:b`. So the spec author's key was wrong at three places, all for this one reason.

**C′'s adoption record carries no fit and no site** [code].

- The C′ builder states that the core reads neither the name nor the site of an `Impl'`. `LinkE` has no field
  relating `impl.site` to `need.sites`, and none for `covers` or `accuracy`.
- So C′'s T2 is stated over the design's own `Link'` fields, which no example constructs, and not over `LinkE`.
- B's `AdoptedE` carries `fit : CFit need chosen`, which includes the site.
- The difference is visible in E11's reverse case. B's builder notes that `fixedB` (WGSL) does not fit
  `needSmall` (Rust). C′'s record has no such check, so only the evidence refuses it.
- This is why C′'s `Impl'.site` is classed U, as committed in `COUNTING.md` §3. It accounts for 3 of C′'s UUF.

**What these findings say about the product's weakest-record rule** (F1 of `PREREG-P1.md` §0, `Requirement.Serves`).

- **The rule belongs to the core, not to either design.**
  - Both adapters compute the same `EContract`, by P0's `adapters_agree`.
  - So both designs fail and recover E6 and E7 identically.
- **Admission is not monotone in the evidence.** Under one claim id, adding a record can turn an admission into a
  refusal:
  - an estimate defeats a run (E6);
  - a run carrying an assumption name the ask does not allow defeats a run whose names it does allow (E7, Q10).
- **Whether a use is admitted depends on how the issuer filed its ids.** This is the same cost that P0 recorded
  as over-refusal (`KREF3_C_distinct`, `KF1_C_distinct`) and that P1-a recorded as CX2 and Q7.
- **The rule is hard to predict, even with both designs in hand.** The spec's author knew both designs and still
  predicted all three outcomes wrongly. Five of six reviewers noted that the product's `Requirement`/`serves`
  definitions were not in their packet, and they answered Q5, Q8 and Q10 from comments and examples.

## 6. Threats to validity

1. **Ceiling effect.** All six readers scored 12/12, so the comprehension test does not discriminate. Each
   question varies one datum of a worked example, and the examples' own SPEC MISMATCH comments describe the
   mechanism behind Q10.
2. **The packet lacked the product's definitions.** The weakest-record rule reached the readers through builders'
   comments, not through definitions, so the packet rather than the design carried it.
3. **Cross-check gap.** The mechanical count (16 or 40 for B, 93 for C′) is far from the counters' totals (about
   710), and it is skewed by style: positional arguments against `where` blocks. The UUF count rests on the
   counters alone.
   - The counters agree on every U, U0 and C2* value.
   - The counting convention, "every textual occurrence, including statements", was adopted by both counters, and
     the committed procedure does not settle it. It is what makes the labels dominate.
4. **Design C′ was created after the earlier study's results** (RE D16). The spec rebuild offsets this, but the
   spec author knew both designs.
   - J2 removed the one packet sentence that disclosed a revision.
   - Y's packet still says "Design Y as first built (an earlier study)".
5. **One builder per design.** Builder variance is confounded with design: where values are placed (§4c),
   evidence ids (C′ wrote five literal ids, B reused named ones), and the strength of T8. One build per design
   cannot separate the two.
6. **The token rule.** One token on the Y list was a word of the shared spec, so the audit's false-positive risk
   was not symmetric between the designs (§2.1).
7. **Post-hoc count rules.** Steps 5 and 7 have no committed script. Their values here are informational, and
   their direction at step 7 depends on whether references count as items.
8. **Spec coverage.** RE P1–P10, EC9 and EC10 were not instantiated per design, which `PREREG-P1.md` §10 asked
   for. E7 uses P0's `Kind` only, not P1-a's method data (`P1-BRANCH.md` §2).
9. **Re-integration and axioms.** The builds are not yet re-integrated into the full tree (BUILDER-BASE §7). No
   axiom listing is recorded for the re-run builds; only a grep for `sorry`, `axiom` and `native_decide` was run.
10. **Sequential runs** (INT-D9). The X builder ran before the Y builder. The order follows the labels, and
    neither builder saw the other's output.

## 7. Decisions for the author

1. **Accept or reject the registered outcome.** It is: C′ excluded at step 1, "not blind", B remaining. If a
   corrected token rule is wanted, it needs a new registration and a fresh run of both designs; this run cannot
   be re-scored under it.
2. **Whether to run P1-b again**, and on what terms. The candidate changes are:
   - a token list holding only identifiers the shared materials do not suggest;
   - the product's `Requirement`/`serves` definitions in the reviewer packets;
   - questions that are not near-copies of the worked examples;
   - committed scripts for steps 5 and 7;
   - more than one builder per design.
3. **The convention label.** `convName` dominates UUF in both designs: 63 and 66 values. Decide whether the
   adapters should compute it or drop it from the records.
4. **The site check.** Decide whether an adoption record should check the need's site, as B's `CFit` does and
   C′'s `LinkE` does not.
5. **The weakest record under one id** (E6, E7, Q10). Decide whether this is accepted product behaviour, or
   whether ids that separate methods should be pursued (P1-a's S).
6. **Product.** Neither minimal proposal changes a product declaration. Whether anything moves into the product
   stays the author's decision.
7. **Builds still owed.** The full-tree re-integration build and the axiom listing are pending until a build
   slot is free.
