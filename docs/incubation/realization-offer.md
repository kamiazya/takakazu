# Incubation record: realization offers

Status: **DRAFT** of `docs/incubation/realization-offer.md`. Rows marked `«PENDING: …»` are
filled from the trial and its review. Nothing here is a result yet.

This is the incubation record of one feature, under [Incubation](../placement-policy.md#incubation)
of placement policy version 7. It is added by the pull request that places the first unit of
the feature, and kept afterwards. A later change is made by a pull request with an independent
review, as the policy says.

The feature has two parts:

- **The own requirement of a candidate.** `Selection.Candidate.own` and the new
  `Candidate.profile`, a change to the placed unit `realization-selection/select`. Draft pull
  request #828, branch `claude/realization-offers`.
- **Offers.** Candidates derived from realizations, the selection of an offer, the check of its
  plan, and the selection among offers that can pass the check. Draft pull requests #828 and
  #844 (branch `claude/selection-to-plan`), and the feasible path, draft pull request #847
  (branch `claude/feasible-selection`).

The combination with two other drafts that edit or read `Select`, #829 (`selectWithAllowing`)
and #834 (`SelectChecks`), is on the integration branch, draft pull request #848 (branch
`claude/integration-828-829-834`, based on `claude/feasible-selection`). Its findings are
recorded below and back neither unit. The maintainer decided that the fixes go back into #829
and #834 themselves (each re-stacked on #828 by a merge, using the shared `Candidate.asked`), and
that #848 stays a research record and the earlier integration reference.

Both parts were developed at their destination paths, on branches of this repository with draft
pull requests. That is route 3. Their trial is a research directory on a further branch with a
draft pull request, also route 3. No directory under `experiments/` was added for it.

## Relation to `realization-quality-selection.md`

The record [`realization-quality-selection.md`](realization-quality-selection.md) is the record
of the feature that placed `realization-selection/select` (its unit 4, by #839), with trials 1
to 3. It is kept unchanged. This record does not re-judge any of its trials, and refers to it
for everything about unit 4 that the change leaves as it was.

| | From the earlier record, reused | Newly evaluated here (trial 4) |
| --- | --- | --- |
| `realization-selection/select` | The quality side of `selectWith`, its refusals, duplicates, `bestCandidates`, `admitted` (trial 2, P2 to P12, read per unit); findings 1 to 3 of unit 4 (empty profile; weaker record over the same range; hand-written claims). They hold for candidates whose `own` is empty, by `Candidate.profile_of_own_nil` and trial 4's P2. | The change only: `Candidate.own`, `Candidate.profile`, the three new theorems, the three restated statements, and the four theorems whose "profile" now includes own requirements (trial 4, P1 to P10). |
| `realization-plan/check` | `Plan.check` and its refusals, the texts and their accuracy (trial 3). Used as an independent reference. | Nothing; not a unit of this feature. |
| `realization-offer/select` | Nothing. The earlier record lists `Offer` and a use's own requirements among the features not incubated by its trials. | All of it: without the feasible path at C2, and with it at C6a (trial 4, P11 to P24, tags O and F). P25 is a context row about unit 3 and backs neither unit. |

The numbering of trials continues from the earlier record: the trial of this record is trial 4.

## Units, in placement order

Each unit has one responsibility (`common.responsibility`) and one owner that holds all of its
modules. Both are units of `Evidentc`. The changed unit is placed first, since `Offer` uses
`Candidate.own`. Each is placed by its own pull request.

| # | Unit | Destination | Owner | Modules | Responsibility (one sentence) | Depends on | Placed by |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 4 (changed) | `realization-selection/select` | `evidentc-core` | `Evidentc.Realization` | `Evidentc.Realization.Select`, `Evidentc.Realization.SelectControls` | «PENDING: the maintainer's decision whether the responsibility and scope of unit 4 are restated for `own`. The placed sentence says each candidate's evidence is judged "under one profile"; this record does not restate it.» | unit 2; `Evident.Verification.Assurance` | «PENDING: #» |
| 5 | `realization-offer/select` (proposed name) | `evidentc-core` | `Evidentc.Realization` | `Evidentc.Realization.Offer`, `OfferExamples`, `Feasible`, `FeasibleExamples` «PENDING: whether `Feasible` and `FeasibleExamples` are in the unit» | Building selection candidates from realizations (name, subject, values and own requirement computed by `Offer.toCandidate`; trial 4's P11 and P23 test that the trial's use path writes none of them), selecting among them with `selectWith`, optionally only among offers whose plan can pass `Plan.check`, and handing the chosen offer to `Plan.check`; it defines no selection rule, plan check, quality order or target. | unit 4 (changed); unit 3; `Evidentc.Backend.Count` | «PENDING: #» |

## Trial 4: `realization-offer-trial`

### Location

| | |
| --- | --- |
| Route | 3: a branch of this repository with a draft pull request |
| Repository | `kamiazya/takakazu` |
| Commit | `3c92aab91aacaa7c5588ee7308b4cb34a3349289`: the trial code of `c82823c746c072d26f4f9ed0d23c1548d5c2fd02` with deviations D1 to D9 as run, and the run log; `25be6a01331baff46295e528f4cbb4e5d36c5b33` keeps the package files as templates (D10, no built input changed). The preregistration and the oracles were committed alone, before any trial code, at `5511130e6a4169244aadc24919516f8c227b21dd`; Amendment 1 (before any run) names the ported heads and the moved heads of the stack. The run log was committed at `3c92aab91aacaa7c5588ee7308b4cb34a3349289`. |
| Kept reachable by | draft pull request #850 (branch `claude/realization-trial-offer`), whose head was `25be6a01331baff46295e528f4cbb4e5d36c5b33` when D10 was committed; the record was then corrected after its review. C1, C2, C6a and C6b-fix are heads of draft pull requests #828, #844, #847 and #848, and C3-fix and C4-fix are heads of #829 and #834 after the port; all six are also tagged as they were at the run. The commits the trial created carry tags `trial/realization-offer/<combination>`: C3-raw `218547cf242c0ade4b985b8ffa23f8a22035d216`, C3-min `b10ffe49a605efe08a039bf4a5c60864fab0c314`, C4-raw `c39095a6e218fb962d4ec2eb8d99386b54278755`, C4-min `3335e58764f04b118096ee3bf6e9d7f0d9215d60`, C5-raw `f5d74c57aa8331dad73735bfd71e0bf0d4098a69`, C5-fix `ac8e5566a101af09cf9f02b0a94dc5bda18bf51f`, C6b-raw `1276bc2f8e993b51c18ae3f421803bc02a1e7b33`, C6c `8bf4668711cde444c1d3140f56c8faf3408b15a8`. The push of their tags was refused (HTTP 403), so the tags are local; the eight are kept reachable by the branch `claude/realization-trial-offer-combinations`, whose one commit `ef8c9b6d065d0abb393781851b860c1aa0c3ed51` has them as its parents and is never merged. Each can be rebuilt from the pull-request heads above by the merge rule of Amendment 1, and C3-min and C4-min by applying `results/C3-min.patch` and `results/C4-min.patch` to C3-raw and C4-raw; a rebuilt commit is checked by its tree: C3-raw `c08be318dd7600189b59c6c603a25474a7836958`, C3-min `eb0759cc5bd702b4ba20c2409f32fa63d489a770`, C4-raw `7f4cc003877c5ddf873c997d5a83e6ba5f216351`, C4-min `ea7d8c554b90135dd7e9612ce68e2a90404b28c0`, C5-raw `188aa3268003c7405a62fed95c896d6a681f322a`, C5-fix `23e1e654f04e6f2f6bc850d8312c497fe6d6ba64`, C6b-raw `fdda05c9d6318a94d11f98f4fd81bb7e819aad07`, C6c `5a881627486db80f3fbb8e1614d4d8bb6d8ef1b9`. For C3-raw, C5-raw, C6b-raw, C5-fix and C6c the trial regenerated the axiom shard of `Select` in its worktree before building (deviation D1) and did not commit it, so the tree that was built differs from the tagged tree in that shard. The maintainer decided to keep them on that branch. |
| Path | `research/realization-offer-trial/` |
| Result at that commit | Under trial, by combination (preregistration, Combinations): C1 `140d63b9212e8b6d8ec798c681d7fd10f7749b9a` (#828), C2 `5033e8012ef3e1d66ef24fbc33b1fa04e2b94c2f` (#844), C6a `c97b816dae44866d933214413355db09cd3775d0` (#847), C6b-fix `04d801f334831c7663f617e4ee985643ba126793` (#848, the earlier integration reference, I rows only); C3-fix `ff60cbd27b3f0cfc63a8ab00f7f423b4d1f7b7ba` (head of #829 after the port), C4-fix `41917da6a5acc49d2d92be35bc8259d4600de179` (head of #834 after the port), both re-stacked by merge on `eb2b02f`, the head of #828 after the preregistration (Amendment 1). `Evidentc/Realization/Select.lean` blob `901c1f1973cc2792de2551173937caea0b6a23bd` and `SelectControls.lean` blob `1feca24f7ec2e26beabf265ed1c664eec2dbad0e` at C1, C2 and C6a; at C2 and C6a `Offer.lean` `5a78d7ea0ad0d8c8049a6ed57e39864464a708d2`, `OfferExamples.lean` `c0c26935cdf1efbe3c3e64c2d7bf2fd6fa3b5eac`; at C6a `Feasible.lean` `cafd815948eb936e26efbc5e24858cf168252e55`, `FeasibleExamples.lean` `7b5a70162ad952f7df7394792e5945ba25fc8860`. Confirmed by `check.sh` at the run (the `blob` lines of the log); the comparison with the files placed by each placing pull request is made by those pull requests. |

### Results

**Question** (preregistered in `research/realization-offer-trial/PREREGISTRATION.md` at
`5511130e6a4169244aadc24919516f8c227b21dd`, amended before any run at `3ad4706` and `db4f1d8`). (S) Does the own requirement act as `Select`'s documentation says, changing nothing
for a candidate without one? (O) From offers, does a use reach generated code with the
candidate's fields computed by the product, a use path that writes none of them, and a claim
about another realization's code never counted? (F) Does the selection among feasible offers
agree with an independent brute force on a finite grid, and does every offer it returns pass
`Plan.check`? (I) In which form do the known defects of the combinations with #829 and #834
appear, and do the fixes, as ported into #829 and #834, remove them without changing anything
else?

**Verdicts, per unit, by the preregistered rule.** The rule is fixed per unit in the
preregistration, so these are not readings after the result.

| Unit | Critical predictions | Verdict |
| --- | --- | --- |
| 4 (changed) `realization-selection/select` (S) | P1, P2, P3, P4, P5, P7, P8, P10 at C1 | **Refuted as registered** by the controls: M7 and M8 do not build, and under Amendment 2 (strict reading: no failing theorem states the property P4, P3(c) names) they count as not caught. Under the rule that a control not caught falsifies the prediction it serves, P4 (M7) and P3(c) (M8) are falsified; every guard of the S predictions holds; P1 is incomplete (tool E's self-test). The review confirmed the strict reading (Negative results, 1). |
| 5 `realization-offer/select` (O), at C2, without the feasible path | P11, P12, P13, P15, P16, P18-O, P23-O, P24-O; P14 as the control of P13 | **Holds** at C2 (M1, M2 caught by proof; extra-axiom controls flagged; oracle A and `compare.py` pass) |
| 5 `realization-offer/select` (O), at C6a | the same, at C6a | **Holds** at C6a |
| 5, the feasible path (F), at C6a | P18-F, P19, P20, P21, P22, P23-F, P24-F, with O holding at C6a | **Holds** (M3, M4, M5 caught by proof) |
| none (integration with #829 and #834) | P26 to P32, none critical; P26, P27, P29, P30 confirm defects already observed | P26 to P31 confirmed; P32 (a), (c), (e) confirmed; P32(b) confirmed at C6c, not as worded at C6b-fix; P32(d) not as worded |
| none (context: unit 3) | P25 | Holds (context) |

S, O and F are judged at C1, C2 and C6a, which contain neither #829, #834 nor the fixes of #848.
What those fixes change in the modules of S and O is listed under
[Integration findings](#integration-findings-with-829-and-834) and backs neither unit.

| Prediction | Tag | Kind of evidence | Status | Evidence at `3c92aab` (the trial code of `c82823c` with deviations D1 to D9; log `research/realization-offer-trial/results/c82823c.log`) |
| --- | --- | --- | --- | --- |
| P1 the changed declarations are exactly the listed ones | S | statement diff (tool E) | incomplete | tool E at 7a527f6 and C1: 18 differing constants, every one listed or generated for `Selection.Candidate` (after deviation D3, `mk._flat_ctor`); tool E's self-test failed at step 4 (the expected text predicted the infix form `a = b`, the tool prints Lean's `Eq a b`; the difference found is exactly the scratch change; this direction was stated the other way round until the correction below), so the row is incomplete. Reading P1 as passing needs deviation D3, a change to the classifier made after its output was seen (post hoc); with the committed classifier P1 fails on `mk._flat_ctor` |
| P2 conservativity for `own = []` | S | proof; single cases; exhaustive check | holds | (a) 12 theorem instances (`OfferTrial/S.lean`); (b) trial 2's guards with literal subjects (24 guards, 24 twins caught); (c) twins' records at 7a527f6 and C1 byte-equal (30,720 lines) |
| P3 an own requirement is asked as written | S | single cases; proof | falsified by a control (P3(c): M8 not caught; Controls, first rule); P3(a), P3(b) hold | guards P3.a, P3.b, P3.c (twins caught); `Candidate.excluded_of_no_own_claim_about` instantiated (`P3b_excluded`) |
| P4 own requirements beside a profile of two | S | single cases | falsified by a control (M7 not caught; Controls, first rule); its guards hold | 8 guards, 8 twins caught |
| P5 the first excluding step alone is recorded | S | single cases | holds | 2 guards, twins caught |
| P6 the record states `p`, not the own requirements | S | single case; proof | holds | guard and theorem `P6_profile` |
| P7 reordering claims needs `own` kept | S | proof; single case | holds | `P7_perm` (theorem) and the necessity guard |
| P8 "the profile" includes own requirements | S | proof | holds | `P8_chosen_meets`, `P8_admitted_meets`, `P8_supported` |
| P9 `realizesAbout_as_written` needs its hypothesis | S | single case | holds | guard, twin caught |
| P10 build, theorems, axioms at C1 | S | build; shards | holds | C1 builds; `tests/library/check.sh` passes; shards `Select` 102, `SelectControls` 37, each on the three axioms; imports as predicted |
| P11 every field of a derived candidate is computed | O | single cases; proof | holds | 20 guards (twins caught) at C1, C2, C6a; the spec and values theorems instantiated |
| P12 an unfit offer gives nothing | O | proof or single cases | holds | rfl theorems on `toCandidate` (C1+) and on `Offer.check` (C2+) |
| P13 another realization's claim is never counted | O | single cases; proof | holds | 4 guards (twins caught); `P13c_foreign` (`Offer.foreign_claim_unused`) |
| P14 the id is a convention (control) | O | single case | holds | guard, twin caught |
| P15 the protection comes from derivation (ablation) | O | single case | holds | guard, twin caught |
| P16 `Offer.select` then `Offer.check`, against the brute force | O | exhaustive check (102,400 lines, 51,200 per mode); single cases | holds | plain grid equal to oracle A at C2 and C6a (51,200 cells, 0 differ); check and `Plan.check` on 21,504 chosen cells; 8 guards, twins caught |
| P17 decisions other than `chosen` | O | proof; exhaustive check | holds | `P17_of_chosen`, `P17_error`; 51,200 cells |
| P18-O a chosen impostor has its own evidence | O | exhaustive check; proof | holds | 4,096 impostor cells, each with `K5`; `P18_chosen_supported` |
| P23-O the use path writes nothing by hand | O | mechanical scan | holds | scan of `OfferTrial/Path.lean`: nothing found; glue `plainUse` (5 lines) |
| P24-O build, theorems, axioms, imports | O | build; shards; import walk | holds | C2 and C6a build; shards `Offer` 13, `OfferExamples` 2 (10 and 2 at C1); imports as predicted |
| P18-F a returned impostor has its own evidence | F | exhaustive check | holds | feasible grid at C6a: every returned impostor with `K5` |
| P19 `selectFeasible` equals the brute force | F | exhaustive check | holds | feasible grid equal to oracle A at C6a (51,200 cells, 0 differ) |
| P20 a returned offer passes `Plan.check` | F | (a) proof for all inputs (library theorem, instantiated); (b) exhaustive check | holds | (a) five library theorems instantiated for `L1`; (b) every returned offer passes the check on the grid |
| P21 metamorphic relations | F | exhaustive check | holds | (a) L1 and L2 agree; (b) a plain choice that passes is the feasible offer; (c) R1 without K7 gives no offer |
| P22 named cases (ties, GPU only, unavailable site, further requirement, own guarantee, mixed evidence, mix-up, repeated name, none applicable, empty list) | F | single cases | holds | guards at C6a, twins caught |
| P23-F the feasible use path writes nothing by hand | F | mechanical scan | holds | scan: nothing found; glue `feasibleUse` (5 lines) |
| P24-F build, theorems, axioms, imports | F | build; shards; import walk | holds | shard `Feasible` 19; imports as predicted |
| P25 generated code | none (context: unit 3) | Rust run; validation only (WGSL) | holds (context) | at C2 and C6a: texts equal the pinned SHA-256; oracle B accepts `direct` and `split` at `within:2`; naga validates the WGSL of `fixed` (validation only) |
| P26 to P32 integration | I (none) | build; single cases; exhaustive check; tool E | see Integration findings | P26 to P31 confirmed; P32 (a), (c), (e) confirmed, (b) confirmed at C6c and not as worded at C6b-fix, (d) not as worded |

**Combinations.** For each: build, existing theorems, axiom records, selection result, refusal
reasons, generated code.

| # | Commit | Build | Existing theorems | Axiom records | Selection and refusals | Generated code |
| --- | --- | --- | --- | --- | --- | --- |
| C1 #828 | `140d63b` | builds | `tests/library/check.sh` passes | 102 / 37 / 10 / 2, three axioms | guards of S, O | not run at C1 |
| C2 #828 + #844 | `5033e80` | builds | passes | `Offer` 13, `OfferExamples` 2 | plain grid = oracle A | P25 holds |
| C3-raw, C3-min #828 + #829; C3-fix #829 after the port | C3-raw `218547cf242c0ade4b985b8ffa23f8a22035d216`; C3-min `b10ffe49a605efe08a039bf4a5c60864fab0c314`; C3-fix `ff60cbd` | C3-raw: error set {`Candidate.factsAllowing_nil`, `Candidate.check_met_of_adopted_nil`}; C3-min builds with the least change (`selectRecordAllowing_nil`, `selectWithAllowing_unconditional` take the hypothesis); C3-fix builds | C3-fix passes | C3-fix: three axioms | C3-fix: allowing record = `selectWith` on every cell | not built (raw) / not run |
| C4-raw, C4-min #828 + #834; C4-fix #834 after the port | C4-raw `c39095a6e218fb962d4ec2eb8d99386b54278755`; C4-min `3335e58764f04b118096ee3bf6e9d7f0d9215d60`; C4-fix `41917da` | C4-raw: error set of P29 exactly; C4-min builds with the least change (`checks_claims_perm` takes `ho`; six theorems take `c.own = []`); C4-fix builds | C4-fix passes | C4-fix: three axioms | C4-fix: flagged exactly when the check is not met | not built (raw) / not run |
| C5-raw #828 + #829 + #834 + #844; C5-fix the ported heads merged into the new head of #844, `2ae12ed` (Amendment 1; plain lines only) | C5-raw `f5d74c57aa8331dad73735bfd71e0bf0d4098a69`; C5-fix `ac8e5566a101af09cf9f02b0a94dc5bda18bf51f` | C5-raw: error set of P26 only (`SelectChecks` not elaborated: its import failed); C5-fix builds | C5-fix passes (shard regenerated) | three axioms | C5-fix plain grid = C2 and oracle A | not run |
| C6a feasible path (#847) | `c97b816` | builds | passes | `Offer` 13, `OfferExamples` 2, `Feasible` 19 | plain and feasible grids = oracle A | P25 holds |
| C6b-raw (C6a + #829 + #834, merged in the trial) and C6b-fix (#848, the earlier integration reference) | C6b-raw `1276bc2f8e993b51c18ae3f421803bc02a1e7b33`; `04d801f` | C6b-raw: error set of P26 only (as C5-raw); C6b-fix builds | C6b-fix passes | 149 / 41 / 14 / 3 / 19 / 50 | grids = C6a | not run |
| C6c (C6a + the ported #829 and #834, merged in the trial; compared with C6b-fix) | `8bf4668711cde444c1d3140f56c8faf3408b15a8` | builds | passes (shard regenerated) | three axioms (counts recorded) | grids = C6a and C6b-fix | not run |

For a combination that does not build, "build" is the set of declarations that report an
error, and the other columns read "not built".

**Negative results.**

1. (S) M7 and M8 do not let the library build: the theorems that stop it stay true under each
   mutation, so the trial's guards of P4 and P3(c) were never run against them. Under
   Amendment 2's strict reading they count as not caught, which refutes S as registered by its
   controls: P4 (M7) and P3(c) (M8) are falsified by those controls, though every guard of them
   holds. The review found the strict reading to be the one Amendment 2 fixes: its example
   `Candidate.profile_eq` has the form of `Candidate.profile_of_own_nil`, which stops M7 and
   stays true under it, and M8's Must-fail entry names P3(c) alone.
2. (S) Tool E's self-test failed: the expected text predicted the infix form `a = b`, the tool
   prints Lean's `Eq a b`; the difference it found is exactly the scratch change. P1 is
   therefore incomplete. (Corrected; see Correction below.)
3. (none) P32(d): when `Select` fails, Lake does not elaborate `SelectChecks`, so a merge of
   both raw pull requests shows only #829's errors.
4. (none) P32(b) at C6b-fix: renumbered private matcher constants count as differences under
   the registered wording.
5. (none) The union resolution of the axiom shard dropped the continuation lines of a wrapped
   report (C5-fix, C6c); the merge rule's regeneration restored them.

Known before the trial and confirmed: #829's merge errors (P26); #834's merge errors (P29). The defects of P27 (#829's allowing path) and P30 (#834's assurance item) are confirmed. Already stated in the result's documentation and not
re-observed here as defects: an unmet own requirement is recorded only when no earlier step
excludes the candidate (P5 holds); the record's `profile` states `p` (P6 holds).

### Reproduction

From a full clone of this repository at `3c92aab91aacaa7c5588ee7308b4cb34a3349289` (the run; at `25be6a0` and later the package files are templates, which `tools/modules.py` copies):

```sh
cd research/realization-offer-trial
RUSTUP_TOOLCHAIN=1.97.1 LEAN_NUM_THREADS=1 ./check.sh
```

- **Lean:** `leanprover/lean4:v4.36.0`, in `lean-toolchain` at every combination and in the
  research directory.
- **Lake packages:** `lake-manifest.json` of the root and of `std/`, and the template
  `lake-manifest.json.in` of the research directory (copied as `lake-manifest.json` into each
  combination);
  path packages only, no mathlib and no git dependency.
- **Rust:** `rustc` 1.97.1, called directly, with no Cargo and no `Cargo.lock`.
- **Other tools:** naga-cli 30.0.2; Python 3 run as `python3 -I`.

`check.sh` checks out each combination in a worktree, so it needs the full history; CI does not
run a research directory, and a checkout of depth 1 cannot run it. The log is
`research/realization-offer-trial/results/c82823c.log`. It was not taken from a clean working
tree: the run used the trial code of `c82823c` with deviations D1 to D9 uncommitted, and the
result was committed afterwards as `3c92aab`, a deviation from the reproduction plan. Every
combination's step was run on its own (`check.sh comb <name>` and the S, O, F and I phases),
not as one `./check.sh`; the PASS, FAIL and INCOMPLETE lines of each step are in the log.

### Independent review

https://github.com/kamiazya/takakazu/pull/850#issuecomment-7895146639, by a reviewer that did
not write the trial, naming the trial commit `3c92aab` and the record commit `9231f0d`, with its
finding per unit: S refuted as registered (P4 and P3(c) falsified by M7 and M8, P1
incomplete); O holds at C2 and at C6a; F holds at C6a; I as above. The review's two rounds of
findings were fixed in `d8244d8` and `9231f0d`.

### Correction

Until this correction, the P1 row and negative result 2 stated the direction of tool E's
self-test failure the other way round. `oracle/stmtdiff/selftest.sh` runs
`diff "$expected" "$tmp/diff"`, so in `results/c82823c.log` (step 4) the `<` lines are the
expected text and show the infix form `… = …`, and the `>` lines are the tool's output and show
`Eq … …`. The tool prints `Eq a b` and the expected text had `a = b`. The verdict (P1
incomplete) and every other result are unchanged; the evidence is unchanged.

### Mapping

See [Mapping of the change to unit 4](#mapping-of-the-change-to-unit-4) and
[Mapping of unit 5](#mapping-of-unit-5). The trial does not import `OfferExamples` or
`FeasibleExamples`; it re-declares the cases it needs.

### Licence and provenance

«PENDING: the SPDX lines of the trial's files.» None of the trial's files is placed.

## Trial 4 and the change to unit 4

> **Policy** (`docs/placement-policy.md:86`): "each theorem marked changed or new stays within
> the responsibility that a trial tried; where it does not, a further trial is due before the
> unit is placed."

The earlier record lists as not tried for unit 4 "a requirement of a profile that states a
subject" and "a profile with more than one requirement", and `Candidate.profile` as not used by
the trials' code. An own requirement always states a subject and always stands beside the
profile, so the change is outside what trials 1 to 3 tried, and trial 4 is the further trial
for it. Trial 4 was preregistered with each prediction mapped to one unit, so its verdict for
unit 4 is the preregistered one.

| Theorem of unit 4 | Mark | Tried before (earlier record) | Tried by trial 4 |
| --- | --- | --- | --- |
| `Candidate.profile_of_own_nil` | new | — | P2(a), holds |
| `Candidate.facts_of_own_nil` | new | — | P2(a), holds |
| `Candidate.excluded_of_no_own_claim_about` | new | — | P3(b), holds |
| `Candidate.facts_claims_perm` | changed: added `ho : c.own = c'.own` | no | inside P7, holds |
| `selectWith_claims_perm` | changed: `(f c).own = c.own` added to the hypothesis | no | P7, holds |
| `SelectControls.realizesAbout_as_written` | changed: added `h : c.own = []` | no (no trial imports `SelectControls`) | P9, holds (an instance of the hypothesis' need only) |
| `Candidate.excluded_of_unmet`, `Candidate.meets_of_exclusions_nil`, `selectWith_chosen_meets`, `Selection.Admitted.meets` | same statement; the profile they state includes own requirements | the first by trial 1; the others no or inside proofs | P8, holds |
| `Candidate.excluded_of_no_claim_about`, `selectWith_chosen_supported` | same statement, proof changed; the second covers the requirements of `p` only | inside proofs; no | P8, holds |
| every other theorem of unit 4 | same (trial 4, P1) | as in the earlier record | not a target |

## Mapping of the change to unit 4

«PENDING: added by the pull request that places the change.» It lists, for the files placed
against blobs `901c1f1973cc` and `1feca24f7ec2`: every declaration that differs from the placed
unit (`ec2f2b94debb`, `a698571d16d7`), as trial 4's P1 reports it, with its trial declaration
and whether it is the same, changed (and how) or new; the update to
`governance/units/realization-selection/select.json` (three theorems added; whether the scope is
rewritten is the maintainer's decision recorded under Units); and, if the change is placed with
the fixes of #848, the declarations those fixes change (Integration findings), each mapped as
changed or new, with the `:86` check applied to them; and what
the trial tried that is not placed, and why. Every other declaration keeps the mapping of the
earlier record.

## Licence and provenance of the change to unit 4

| | |
| --- | --- |
| Licence of the placed files | «PENDING» |
| Licence of the destination | `AGPL-3.0-only` with the takakazu Output Exception, as the other files of `Evidentc/` «PENDING: confirm» |
| Copied, adapted or written anew | «PENDING» |
| Authors | «PENDING» |
| Third-party code | «PENDING» |
| Relicensing | «PENDING» |

## Mapping of unit 5

«PENDING: added by the pull request that places unit 5.» The theorems of the unit, as the
library suite's shards list them at C6a (preregistration, Trial targets of O and F): 13 in
`Offer`, 2 in `OfferExamples`, 19 in `Feasible` (one private), 34 in all. At C6b-fix the shards
list 14 in `Offer` and 3 in `OfferExamples` (`Offer.chosen_supported_allowing`,
`impostor_evidence_allowing`); those two are not targets of S, O or F. To be regenerated from
the shards at the placing head.

| Theorems placed | Trial declaration | Statement | Used by trial 4 |
| --- | --- | --- | --- |
| `errorBound_holds`, `Offer.ownRequirement_eq`, `toCandidate_spec`, `toCandidate_own`, `toCandidate_subject`, `values_of_program`, `toCandidate_values` | «PENDING» | «PENDING» | «PENDING: P11» |
| `Offer.excluded_of_no_claim_about_code`, `foreign_claim_unused`, `chosen_supported` | «PENDING» | «PENDING» | «PENDING: P13, P18-O» |
| `Offer.select_ok`, `select_of_chosen`, `select_error` | «PENDING» | «PENDING» | «PENDING: P16, P17» |
| `OfferExamples.directFull_no_candidate`, `impostor_evidence` | «PENDING» | «PENDING» | «PENDING: re-declared counterparts in P12, P18-O» |
| `Offer.feasibleCandidate_spec`, `feasibleCandidate_of_code`, `check_of_feasible`, `feasible_iff_check`, `check_of_admitted` | «PENDING» | «PENDING» | «PENDING: P20» |
| `Offer.eq_of_feasible_name`, `findFeasible_spec`, `findFeasible_isSome`, `findFeasible_perm`, `feasible_names_nodup`, private `found_admitted` | «PENDING» | «PENDING» | «PENDING: inside proofs, or P21(a)» |
| `Offer.selectFeasible_ok`, `selectFeasible_code`, `selectFeasible_refuse`, `selectFeasible_tieBroken`, `selectFeasible_further`, `selectFeasible_perm`, `selectFeasible_of_chosen`, `selectFeasible_of_tieBroken` | «PENDING» | «PENDING» | «PENDING: P19 to P22» |

**Not incubated by a trial.** «PENDING: checked by search at the trial commit.»

**What the trial tried that is not placed, and why.**

| Tried | Not placed because |
| --- | --- |
| All files under `research/realization-offer-trial/`, the oracles and the run harness | Code that uses the result in a trial; the policy does not place it. |
| The combinations with #829 and #834, and their fixes | Not part of this feature; each draft is placed, if at all, by its own pull request with its own trial. |

## Licence and provenance of unit 5

| | |
| --- | --- |
| Licence of the placed files | «PENDING» |
| Licence of the destination | «PENDING» |
| Copied, adapted or written anew | «PENDING» |
| Authors | «PENDING» |
| Third-party code | «PENDING» |
| Relicensing | «PENDING» |

## Integration findings with #829 and #834

Not part of either unit. Recorded because they decide whether the change can be combined with
those drafts without losing the own requirement. The defects were observed before the trial and
fixed first on the integration branch (#848, head `04d801f334831c7663f617e4ee985643ba126793`),
then ported into #829 and #834 themselves; trial 4 confirms their form and checks the ported
heads, with #848 as the reference (tag I).

| Finding | Draft | Combination | Prediction | Status | Fix on #848 (ported into the draft) |
| --- | --- | --- | --- | --- | --- |
| Merged as is, `Candidate.factsAllowing_nil` and `Candidate.check_met_of_adopted_nil` do not elaborate | #829 | C3-raw | P26 | confirmed: the error set is exactly the two declarations | `f78a004` |
| `Candidate.allowingProfile` is `p.map …` without `c.own`, so the allowing path does not check a derived candidate's own requirement | #829 | C3-min | P27 | confirmed: on all 51,200 plain cells the allowing path admits every candidate whose own requirement is unmet (26,624 cells where `selectWith` excludes one); single case of `[oI]` with `K2` | `f78a004`, `5e8fae0` (P28) |
| Merged as is, `checks_claims_perm`, `assuranceStatus_flagged`, `exclusion_matched` and `checks_length` do not elaborate (`facts_claims_perm` called with the hypotheses before #828) | #834 | C4-raw | P29 | confirmed: the error set is exactly the four declarations | `c76bf91` |
| `assuranceStatus` is `notApplicable` when `p` is empty, whatever the own requirements | #834 | C4-min | P30 | confirmed: on 44,032 cells a derived candidate excluded with `unmetAssurance` has `assurance` `notApplicable`; 2 single cases | `c76bf91` (P31) |
| The fixed integrations change nothing else in the grid, and the ported heads agree with #848 | #829, #834 | C5-fix, C6b-fix, C6c | P32 | (a) confirmed: C5-fix plain = C2, C6b-fix and C6c = C6a in both modes, C6c = C6b-fix; (b) confirmed at C6c; at C6b-fix not as worded: besides `Candidate.profile`, 11 private matcher constants of `OfferExamples` present at C6a (`match_N`, `_sparseCasesOn_N`) are absent, renumbered by the inserted examples (reading them as generated is post hoc); (c) confirmed (149, 41, 14, 3, 19, 50; C6c recorded); (d) not as worded: at C5-raw and C6b-raw the error set is that of P26 only, since `SelectChecks` imports the failing `Select` and was not elaborated; (e) confirmed | — |

**What the fixes change in the modules of S and O** (from `git diff c97b816 04d801f`; these
back neither unit, and the placing pull request maps them if they are placed):

- `Select` (S): new `Candidate.asked`, the one construction of what a candidate is asked;
  `Candidate.profile` defined as `c.asked id retarget p`, with the new theorem
  `Candidate.profile_eq` stating it equal to `c.own ++ p.map (retarget c.subject)`; new
  theorems `own_prefix_profile`, `profile_domains`, `profile_required`; proofs of
  `profile_of_own_nil`, `facts_claims_perm`, `excluded_of_no_own_claim_about` changed, with
  `profile_of_own_nil` now on `propext` and `Quot.sound`.
- `SelectControls` (S): proof of `realizesAbout_as_written` changed, now on `propext` and
  `Quot.sound`.
- `Offer` (O): new `Offer.chosen_supported_allowing`; proofs of `chosen_supported` and
  `select_ok` changed.
- `OfferExamples` (O): new theorem `impostor_evidence_allowing` and its fixtures.
- `Feasible` (F): proof of `check_of_admitted` changed.

## Placements

| Unit | Pull request | Record at its placing commit |
| --- | --- | --- |
| 4 (changed) `realization-selection/select` | «PENDING» | this file, at the commit that merges that pull request; the earlier record is unchanged |
| 5 `realization-offer/select` | «PENDING» | this file, at the commit that merges that pull request |
