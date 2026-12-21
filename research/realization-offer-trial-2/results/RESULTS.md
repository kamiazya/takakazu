# Trial 5: results

The reported run is `results/5dfdbac+worktree.log` (run 2): the trial code as listed with its
SHA-256 at the head of that log, in the working tree at `5dfdbac` (the preregistration with
Amendments 1 and 2), not yet committed (D2). Run 1, `results/5dfdbac+worktree.run1.log`, is kept: it
differs from run 2 only where D3 and D4 changed the trial code (diff of the two logs with the times,
hashes and free-disk lines removed: the four text checks of integrity, one descriptive line of W6-P8,
build times, the summary).

Pinned objects: main `357c838`, E `eb2b02f`, C1 `140d63b`, C2 `5033e80`, C6a `c97b816`, H2 `2ae12ed`,
H3 `3cfcbcb`, M51 `f33f1d8`, all present (integrity). Lean `v4.36.0`, `LEAN_NUM_THREADS=1`, one build
at a time, no Mathlib.

Every line `PASS`/`FAIL` below is quoted from the reported log; "log L<n>" is its line number.
Summary line of the log: `PASS: 109  FAIL: 4  INCOMPLETE: 0`. The four FAIL lines are the
library mutations not caught under the registered counting rule.

## Verdicts

| Tag | Verdict |
| --- | --- |
| **S (trial 5)** | **Refuted as registered.** Part (a) is falsified: L6 is caught for P3 only; L6 for P4, L6 for P8, L7 for P4 and L8 for P3(c) are **not built, not caught**. Part (b) holds in every row. This is the outcome the preregistration stated in advance. |
| **Unit 5 mapping** | **Holds** (P1b, U1, U2 hold; tool E's self-test passes), with the caveat of D3 below: the text checks P1b(a), U1(a), U2(a) and U3(a) pass in run 2 only, after a post hoc fix of how the script ran them. Trial 4's "O holds at C2", "O holds at C6a" and "F holds at C6a" map to H2 (O) and H3 (O, F) in the scope of the preregistration. |
| **U3** | **Holds**: `Metrics.maxError`, `Metrics.divisions` are renamed-same (same full names, same type lines, the same values by `rfl` at E and M51). |
| U4, P6, P9, P41(ii), exact error sets, exact W sets | Descriptive (below). |
| Rule F | Post hoc, enters no verdict (own section below). |

Trial 4's verdicts are unchanged by this trial.

## S, part (a): the library mutations at E (log L600 to L746)

Each mutation is trial 4's `tools/mutate.py` M6, M7, M8 (the registered replacement text, checked
to occur once), applied to a scratch worktree of E. None of the three libraries builds. The error
sets, with statements and first errors, are quoted in the log by trial 4's `tools/errset.py --quote`.

| Mutation | Error set as `errset.py` reports it | Pair | Outcome |
| --- | --- | --- | --- |
| L6 (`p.map (retarget c.subject)`) | `Candidate.excluded_of_no_claim_about`, `Candidate.excluded_of_no_own_claim_about`, `Candidate.profile_eq`, `Selection.retarget_same`*, `selectWith_chosen_supported` | L6, P3 | **caught**: `excluded_of_no_own_claim_about` is in the set (first error `Select.lean:1771:40: Application type mismatch`) and N6-P3 elaborates on `[propext, Classical.choice, Quot.sound]` (log L360 and L319) |
| | | L6, P4 | **not built, not caught** (no negation theorem registered) |
| | | L6, P8 | **not built, not caught** (`selectWith_chosen_supported`, named by P8, stays true; overriding rule) |
| L7 (`p.map (retarget c.subject) ++ c.own`) | `Candidate.excluded_of_no_claim_about`, `Candidate.excluded_of_no_own_claim_about`, `Candidate.profile_eq`, `Selection.retarget_same`*, `selectWith_chosen_supported` | L7, P4 | **not built, not caught** (`profile_eq` does not count, Amendment 2) |
| L8 (`c.own.map (retarget c.subject) ++ p.map (retarget c.subject)`) | `Candidate.excluded_of_no_own_claim_about`, `Candidate.profile_eq`, `Selection.retarget_same`* | L8, P3(c) | **not built, not caught** |

\* **Instrument finding (attribution).** `Selection.retarget_same` is listed by trial 4's
`errset.py`, which attributes an error to the nearest declaration line above it. The error is
`Select.lean:1403:0: Not a definitional equality: the left-hand side Candidate.profile p c is not
definitionally equal to the right-hand side c.own ++ List.map (Selection.retarget c.subject) p`
(L6's build log); line 1403 of `Select.lean` at E is the first line of the docstring of
`Candidate.profile_eq` (declared at line 1405), and `retarget_same` is declared at line 1396. The error
belongs to `Candidate.profile_eq`. Read so, each error set is the one the preregistration states:
L6 = {`profile_eq`, `excluded_of_no_claim_about`, `excluded_of_no_own_claim_about`,
`selectWith_chosen_supported`} (derived by reading the proofs), L7 = `profile_eq` and three theorems
that stay true, L8 = `profile_eq` and one theorem that stays true. The error sets are descriptive;
the attribution changes no pair above (`retarget_same` is named by no prediction). `errset.py` is
trial 4's and was not changed.

Unlike trial 4 at C1, `Candidate.profile_of_own_nil` and `Candidate.facts_claims_perm` are not in any
error set at E: both now rewrite with `Candidate.profile_eq`, which Lean adds (with `sorryAx`) after its
own failure.

## S, part (b) (all hold)

| Row | Kind | Evidence (log) | Result |
| --- | --- | --- | --- |
| Tool E's self-test | instrument | L116 to L141: steps 1 to 4 `ok`; ENV_A's build files changed by ENV_B's build: 0 | PASS |
| Classifier's self-test (i) to (v) | instrument | L142 to L150 | PASS |
| Blob table, full blobs of S, R1, `lean-toolchain` | text check | L48 to L81 | PASS |
| **P1** | statement diff (tool E, main vs E, `Select`, `SelectControls`) | L566 to L589: 19 differing constants; 10 listed (every entry of `P1.txt`, `own._default` to `own`), 9 generated for `Selection.Candidate` (`casesOn`, `mk`, `mk._flat_ctor`, `mk.inj`, `mk.injEq`, `mk.noConfusion`, `mk.sizeOf_spec`, `rec`, `recOn`), none not listed, no equation lemma | PASS |
| **P1b** | (a) text check (L90); (b) tool E C1 vs E | (b) L590 to L599: one differing constant, `Candidate.profile_eq` (added) | PASS |
| **P2** | (a) 12 theorem instances; (b) 24 guards with twins; (c) exhaustive | (a) L331 to L342; (b) guards elaborate (L266), twins L270 to L284; (c) L544: twins' records at main and E byte-equal, 30,720 lines, sha256 `864517fe…f6f5` (the same as trial 4's at `7a527f6` and C1) | PASS |
| **P3** | guards (4) and theorem `P3b_excluded` | trial 4's `S.lean`, unchanged, at E | PASS |
| **P4** | 8 guards | as above | PASS |
| **P5**, P6, **P7**, P9 | guards; `P6_profile`, `P7_perm` | as above | PASS |
| **P8** | 3 theorems; new single cases P8.a, P8.b, P8.c with twins | L346 to L348; guards elaborate; twins caught | PASS |
| **P10** | build | L235 to L260: library builds; `tests/library/check.sh` passes (2267 theorems); shard of `Select` 103 = main's 99 + the four new; `SelectControls` 37; each on the three axioms at most; `profile_eq` and `profile_of_own_nil` depend on no axiom; `Select`, `SelectControls` import neither `Plan`, `Offer` nor `Feasible` | PASS |
| **P40** | proof | L349 to L351: the three derivations elaborate | PASS |
| **P41(i)** | single case at each commit | guard `P41.main` at main and `P41.E` at E elaborate, each twin caught (L167 to L172, L270 to L284); printed L177 and L490 | PASS |
| Identity check | text | L109 to L112, L369 to L373 | PASS |
| B1 | proof | L352 | PASS |
| B2 | 15 single cases with twins | guards elaborate, twins caught | PASS |
| Guard twins | | main 1 of 1, E 60 of 60 caught | PASS |
| W6, W7, W8, W6-P8, W8-P8 | scratch controls | L374 to L488 (below) | all caught |
| D0, D0-P8, D6, D7, D8, D6-P8, D8-P8 | proof | L353 to L359, axioms L285 to L329 | all elaborate |
| N6-P3 | proof (Amendment 1) | L360; axioms `[propext, Classical.choice, Quot.sound]` | elaborates |
| Extra axiom | build | L764 to L789: `tests/library/check.sh` exits 1 and names `trialScratchAxiom` | PASS |

Axioms of the trial's theorems at E: 42 theorems, none with another axiom than `propext`,
`Classical.choice`, `Quot.sound` (L285 to L329).

### The W controls (`mains/T5W.lean`, log L374 to L488)

All 15 registered values hold under the product's profile. Under the mutant profiles:

| Control | Values that fail | Caught | Expected set (descriptive) |
| --- | --- | --- | --- |
| W6 (`profileM6`) | P3.b, P3.c.about; P4.ftt, P4.fft, P4.ftf, P4.fff | for P3 and for P4 | the same |
| W7 (`profileM7`) | P4.fft, P4.ftf, P4.fff | for P4 | the same |
| W8 (`profileM8`) | P3.c.about, P3.c.bare | for P3(c) | the same |
| W6-P8 (`profileM6`) | P8.a, P8.b | for P8 | the same as the P8 table (D4) |
| W8-P8 (`profileM8`) | P8.b | for P8 | the same |

These model L6 to L8 only under the stated assumption that `selectWith` reads claims only through
`Candidate.facts`, tied to the wrapper by B1 (all inputs) and checked by B2 on the cases used. They
count in addition to the L mutations, never in place of them; they do not change part (a).

**Boundary.** No guard of trial 4 or trial 5 ran against a library built with M7 or M8 (L7 or
L8), because no such library builds.

## Unit 5 mapping and U1 to U4

| Row | Evidence (log) | Result |
| --- | --- | --- |
| P1b(a) | L90 (run 2) | PASS (D3) |
| U1(a), U2(a), U3(a) | L91 to L93 (run 2) | PASS (D3) |
| U1(b) | L790 to L810: tool E on `Offer`, `OfferExamples` at C2 and H2, 197 lines each, same sha256 `8ac24542…`; 0 differing constants; the value line of `Selection.Candidate.profile` is the same | PASS |
| U1(c), U2(c), U3(d) shards | L94 to L101 | PASS |
| U1(d) | H2 builds; `tests/library/check.sh` passes (2270 theorems) | PASS |
| U2(b) | L811 to L831: tool E on the four modules at C6a and H3, 281 lines each, same sha256 `aea2ab5d…`; 0 differing constants | PASS |
| U2(d) | H3 builds; `tests/library/check.sh` passes (2289 theorems) | PASS |
| U3(b) | L866 to L872: tool E lines on `Offer`, `OfferExamples` at E equal those on `Offer`, `OfferExamples`, `Metrics` at M51 (164 lines, same sha256); `Metrics` declares exactly `Metrics.divisions`, `Metrics.maxError` | PASS |
| U3(c) | `U3_maxError`, `U3_divisions` by `rfl` at E and at M51, no axiom | PASS |
| U3(d) | M51 builds; `tests/library/check.sh` passes | PASS |
| U4 (descriptive) | L873 to L879: between E and M51 on `Select`, `SelectControls` only `Example.divisions` and `Example.maxError` differ (removed); no type line changed (the expectation also allowed type lines naming them; none of the printed type lines mentions them) | finding |

## Descriptive results

- **P41(ii)** (log L547 to L565). `xr`: at E with `, own := []` removed equals main. `cD`, `cS`,
  `cF`: the printed forms wrap over several lines; at E the field is printed as `,\n  own := [] }`,
  so the literal removal of `, own := []` does not equal main; with runs of white space read as one
  space, it does. Finding of the change: the printed form of every candidate written without `own`
  changes; the selection, its record and its facts do not (P2).
- **P1's expectation** (reported, not judged): the 18 constants trial 4 found at C1 and
  `Candidate.profile_eq`; no equation lemma of `Selection.Candidate.profile` appears in tool E's output
  at main or at E.
- **P6, P9**: hold.

## Rule F (post hoc; never counted)

> Built after the L7/L8 error sets were seen; it can only add information and enters no verdict.

From log L747 to L763, with the attribution finding above applied by hand to `retarget_same`
(listed there as "unclassified"):

| Mutant | Theorem | Class | Shown by |
| --- | --- | --- | --- |
| L6 | `Candidate.profile_eq` | F | `F2_6` elaborates (`[propext]`) |
| L6 | `Candidate.excluded_of_no_own_claim_about` | F | `N6_P3` (registered evidence by Amendment 1, not rule F) |
| L6 | `Candidate.excluded_of_no_claim_about`, `selectWith_chosen_supported` | B | |
| L7 | `Candidate.profile_eq` | F | `F2_7` elaborates (`[propext, Classical.choice, Quot.sound]`) |
| L7 | `Candidate.excluded_of_no_claim_about`, `Candidate.excluded_of_no_own_claim_about`, `selectWith_chosen_supported` | B | |
| L8 | `Candidate.profile_eq` | F | `F2_8` elaborates (`[propext]`) |
| L8 | `Candidate.excluded_of_no_own_claim_about` | B | |
| L6, L7, L8 | `Selection.retarget_same` (as `errset.py` reports) | — | misattributed; the error is `Candidate.profile_eq`'s |

The F2 theorems for `Candidate.profile_eq` hold trivially (it restates the definition) and
discriminate no property. Trial 4's M6, read by this registration, would not be caught for P8
(recorded in the preregistration; trial 4's verdict is not re-judged).

## Deviations

- **D1 (before any run).** Disk: the machine of the run had about 410 MB free. `check.sh` sets
  `TMPDIR` to `TRIAL_TMPDIR` (here a tmpfs, `/dev/shm/t5tmp`), so the copies that
  `tests/library/discovery-test.sh` makes go there; and the copy of ENV_A's root build that tool E's
  self-test gives ENV_B (trial 4's D4, kept by the preregistration) is made with `cp -a` under
  `TRIAL_TMPDIR`, and ENV_B's `.lake` is a symbolic link to it. The copy's content is the same; it is
  deleted afterwards. Free disk stayed at 382 MB or more during the run (the `disk:` lines).
- **D2 (before any run).** The implementer of the run may not commit. The run is from the working
  tree at `5dfdbac` with the trial code uncommitted, not from a clean working tree at a trial commit;
  the log is named `5dfdbac+worktree.log` and lists the SHA-256 of every trial file at its head. A
  commit of these files with the same hashes is the code that ran. README.md and this file were
  written after the run.
- **D3 (post hoc, after run 1's output was seen).** In run 1 the four text checks P1b(a), U1(a),
  U2(a), U3(a) ran `git diff <A> <B> -- <paths>` from the trial directory, where the repository paths
  match nothing; the diff was empty and the four checks printed FAIL. `check.sh` was changed to run
  them from the top of the repository (`git -C <top>`), and run 2 printed PASS for all four. The
  registered command, with the repository's paths, was not run in run 1; so run 1's FAIL lines are not
  observations of a differing text. The same commands were also run by hand from the top of the
  repository before run 1, while the trial code was written, and were byte-equal (not logged). Under
  the rule that a post hoc deviation changes no verdict, a reviewer may hold these four rows, and with
  them the unit 5 mapping and U3, **incomplete** rather than holding; this file reports them as
  holding on run 2 and flags the dependence.
- **D4 (post hoc, after run 1's output was seen).** `tools/judge.py` wrote the descriptive expected
  difference set of W6-P8 as {P8.a} (from the W table's "fails on P3(b)'s candidate"), not as the P8
  table's {P8.a, P8.b}; run 1 reported the observed {P8.a, P8.b} as "a different set (finding)". It
  was corrected to the P8 table. Descriptive only; W6-P8 is caught in both runs.
- **D5 (before any run).** Reuse beyond the preregistration's reuse table: trial 4's files, used by
  path and checked unchanged since `d495026` (integrity, log L46): `OfferTrial/Base.lean`,
  `Twins.lean`, `Fixture.lean`, `S.lean` (P2(a), P2(b), P3 to P9 at E: the same inputs, expected
  values and falsifiers, by using the same file), `mains/Twins.lean`, the package templates, and the
  tools `modules.py`, `twins.py`, `errset.py`, `shards.py`, `imports.py`, `mutate.py` (M6 to M8 are
  L6 to L8's text; its printed label "commit C1" is relabelled in the log). Instruments and fixtures
  only; no result of trial 4 enters a verdict here.

**Not deviations, recorded.** (i) While the trial code was written, the trial package was compiled
at E and `mains/T5W.lean`, `mains/T5Print.lean` were run once with their output discarded (exit code
only); every guard passed at the first compile, and no expected value was changed after. (ii)
Reading of the classifier: the patterns of `P1-generated.txt` that start with `<constant>` are the
equation lemmas of rule 4, not patterns of rule 3 (the file says they are attributed to the constant
they are about). No differing constant of this run was an equation lemma, so the reading did not
decide anything.

## Not run, or not checked

- No guard ran against a library built with L6, L7 or L8: none builds.
- Oracle A's grids were not run (out of scope); unit 5 rests on trial 4's runs at C2 and C6a through
  P1b, U1 and U2.
- That `selectWith` reads claims only through `Candidate.facts` on inputs other than the cases of B2
  is not tested (the W controls' assumption).
- P40 is local to the trial; it does not meet the policy's requirement for restated theorems.
