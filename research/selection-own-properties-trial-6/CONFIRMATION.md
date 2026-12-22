# Preregistration: trial 6, a confirmation run of the fixed trial code

Status: **REGISTERED.** This file is registered only at the commit that adds it in
the form described under [Registration](#registration-procedure), after an independent review.
Later edits are only appended under [Amendments](#amendments), each dated and marked "before
results" or "after results".

Notation: `T6` is `research/selection-own-properties-trial-6/`. "PREREGISTRATION.md" is
`T6/PREREGISTRATION.md` as registered (Amendment 0), and section names in quotation marks are its
sections. "The analysis" is `T6/confirmation/ANALYSIS.md`, written for this confirmation, with
the Lean files and tools it cites under `T6/confirmation/lean/` and `T6/confirmation/tools/`
(paths of the machine replaced by `<scratch>` and `<trial>`). It is under independent review.
Every statement here that rests on it is marked **(analysis, under review)**. If the review
withdraws such a statement, the dependent text is amended before registration.

## Relation to run 1 and run 2

- **Run 1** (trial commit `52eec87cc30e0fed7505e116c8ae4814c328d504`, record `T6/results/RUN1.md`)
  is the registered run of PREREGISTRATION.md. Its verdict, **refuted as registered**, is
  unchanged. Nothing in this file re-reads it, narrows it or replaces it. Trial 6's registered
  result stays run 1's.
- **Run 2** (trial commit `ad8902670f21d1e3e13b0cead5affd9b32a603da`, record `T6/results/RUN2.md`,
  168 PASS, 0 FAIL, 0 INCOMPLETE) is supplementary and post hoc. Its successes are kept as
  **additional experimental evidence only**. No row of run 2 is reused as a row of this
  confirmation (see [The run](#the-run-a-full-re-run-of-checksh)).
- **This file** registers a new, separate confirmation: one run of the trial code as fixed for
  run 2, pinned byte for byte, judged by PREREGISTRATION.md's criteria unchanged. Its result is a
  result of this registration. It is **not** a rerun to overturn run 1. Whatever its outcome,
  the record keeps both run 1's refutation and this confirmation's outcome, each with its own
  registration.
- **What kind of test this is.** Run 2's outcomes are known. The pinned code is run 2's code. This
  confirmation is therefore a **registered reproducibility check** of a deterministic computation
  from a clean, pinned state. It is not a blind test of a new prediction, and it is reported as
  such.

## Decisions in force

The maintainer fixed these, and this file follows them:

1. Run 1's registered refutation is kept.
2. Run 2's 168 successes are accepted as additional experimental evidence only.
3. It is confirmed independently that the four-line fix changed no judgment condition and no
   theorem's meaning (see [The four-line fix](#the-four-line-fix-what-it-changes-and-what-it-does-not)).
4. The design approach of the five public theorems is approved. This decides no adoption and no
   merge; those stay as in "Needs the maintainer", item 1.
5. The correspondence with the independent specification `profileSpec` (COR, the soundness rows,
   SC) is kept as registered.
6. A formal confirmation is preregistered and run with the fixed trial code pinned. **Repeating
   trials is not a goal in itself**: this registration permits one run, and no further
   confirmation is planned by it (see [Decision rule](#decision-rule)).
7. No criterion is loosened. A mutation that makes a statement **false** is kept apart from one
   that only makes a **proof break**.

## Pinned inputs

### Commits and toolchain

| Object | Value |
| --- | --- |
| Trial code (reference) | `ad8902670f21d1e3e13b0cead5affd9b32a603da`, the code-only commit of the fix (see below) |
| Registration commit R | a commit whose only parent is `dae03448c1546c253dbd49a2bb802d5ef7b115e6`, which **adds** `T6/CONFIRMATION.md` and the files of `T6/confirmation/` listed below, and changes nothing else |
| E′ | `b64ae728afa2c8b8702df9f1d35c2fee06b2f264` (parent E), as in "Exact objects" |
| E | `eb2b02f8156515ef665b7b2bde70d38dd0d526eb` |
| main, REG, T5, T5PREREG, T4PREREG | as pinned in `T6/check.sh` (`PINNED`), unchanged |
| Lean | `leanprover/lean4:v4.36.0`; `lean --version` must print `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`; `lake --version` must print `Lake version 5.0.0-src+611c117 (Lean version 4.36.0)` |
| Python | `python3 -I --version` must print `Python 3.13.18` |
| Threads | `LEAN_NUM_THREADS=1`, one Lean build at a time on the machine ("Resources") |
| `check.sh` | blob `0611999783140dcb486207a4afdf6fc42eaed967`, SHA-256 `6f1ce20a5a19cf8abe0bac826033fe28175bd37f998625e8df5a58b8b9581b70` |
| `run.sh` | blob `88d4f7204c05042e38a78782742e0c3c91924692`, SHA-256 `a2c9df59ebbe11b323705b99606ed47918af802a78ed4c3e8f3153c3f5537604` |

**Why `ad89026` is the reference, and why R descends from `dae0344`.** The run must start from
the registration commit, so that the registration exists before any outcome and the log's first
line (`trial commit:`) names it. `ad89026` is the commit that introduced the fixed code; it
contains nothing but the fix on top of run 1's record. `dae0344` is the head of the research
branch: it adds only the run records under `T6/results/` (`git diff --quiet ad89026 dae0344 -- .
':!T6/results'` succeeds, checked for this draft). Building R on `dae0344` keeps run 1's and
run 2's records unchanged in the tree and keeps the branch history linear. The choice of
ancestor does not matter for the code, because the code is pinned by blob, not by commit: every
blob below must be byte-identical at R and at `ad89026`.

### Trial-code blobs (must be identical at `ad89026` and at R)

Every file tracked under `T6/` at `ad89026`, except `T6/results/`, is listed (41 files). At R,
`git ls-tree -r R -- T6` with `T6/results/`, `T6/CONFIRMATION.md` and `T6/confirmation/` removed
must equal this list exactly, with no file added or missing. Outside `T6/`, R's tree must equal
`ad89026`'s (`git diff --quiet ad89026 R -- . ':!T6'`).

| Blob | Path under `T6/` |
| --- | --- |
| `b4df00a9b3c0d696df130eca3f20ce1a0f7d1395` | `.gitignore` |
| `0225fe841fe1e0bf58d0f884dd6c92471433d8ba` | `ANALYSIS.md` |
| `e50cbd435041e6e44ae47c5d3c86e3ae49946613` | `OfferTrial/T6.lean` |
| `68ef090e0e588dc04dcf656d86c8db0c494a116f` | `OfferTrial/T6Scratch.lean` |
| `8e65d9a943ae1f61461129b7ef51e5ef6186456e` | `OfferTrial/T6Spec.lean` (the pinned specification) |
| `d90bf8bf8c76ea815f7d6ac69b6fb7c412efbb35` | `PREREGISTRATION.md` |
| `0611999783140dcb486207a4afdf6fc42eaed967` | `check.sh` |
| `cceb2d6c291d07be87944614b2c575fc8de48ac0` | `expected/P1-generated.txt` |
| `eb5cace3532f32b04b299de2e3ef40cb23c4a1b6` | `expected/P1.txt` |
| `9205655bd01f652535e6be0a2eee4809d62f3f89` | `expected/es_selftest.txt` |
| `9a7c8cb4033a5190de0798bd8f0bb9a17f646726` | `expected/hunks-E-E′.diff` |
| `4e0f9bdd6b7c5564af2536f32d53f82428f175da` | `mains/T6Meta.lean` |
| `88d4f7204c05042e38a78782742e0c3c91924692` | `run.sh` |
| `4987c2ef41342ba9cd84b6a8967e037193d86c23` | `tools/classify.py` |
| `bd6fc420b660637c3ce72535cdb3dfe2600e3dda` | `tools/errset.py` |
| `513d12cb9a63a3dbb3d0dff0c57d4181c32b9ae5` | `tools/identity.py` |
| `b5062fa2f38ac3268acecdd63008bf266c7eb1bd` | `tools/judge.py` |
| `91bc14d9d245177b818719f51315e5e7247bf944` | `tools/mutate.py` |
| `d5f33af0eac8fbb01e53d7f690418ad5fef801a0` | `tools/package.py` |
| `e6444b45db20c72d1ae53f8df9f47a147413d0cc` | `amendment-0/NOTES.md` |
| `8ecf3d325df1c8f757d58a05f3ad4f31c9b8bca9` | `amendment-0/axioms-five.txt` |
| `65d31a50bf5a982f7c97cbc26f67ad07288a846e` | `amendment-0/blobs.txt` |
| `7659af54e61876f52fdeb5e062afe6aa54cf4181` | `amendment-0/logs/build-E-2.log` |
| `8302051ffc6248e01ee7a6ed2426f32d21f50f43` | `amendment-0/logs/build-E.log` |
| `01e1caf1cf58987d7b0b6a012114ec70f38df342` | `amendment-0/logs/build-Ep-select.log` |
| `489682c85657f1fb269d62539d23e4c9715e65a6` | `amendment-0/logs/build-Ep.log` |
| `98ca2300032fd6ce653393e6867f666499e84196` | `amendment-0/logs/library-check-update-Ep.log` |
| `26c392d20a333aad1db16019d4d4ebc8f5983274` | `amendment-0/logs/resources.log` |
| `e69de29bb2d1d6434b8b29ae775ad8c2e48c5391` | `amendment-0/logs/t6spec-elab.log` |
| `9d512cbfd6456fc96abfe5cbc7bec8166cd3fdc9` | `amendment-0/toolE/generated-E.txt` |
| `9d512cbfd6456fc96abfe5cbc7bec8166cd3fdc9` | `amendment-0/toolE/generated-E′.txt` |
| `3387b969df2a5db938a9787b89ec657d99b4ce90` | `amendment-0/toolE/patterns.txt` |
| `e69de29bb2d1d6434b8b29ae775ad8c2e48c5391` | `amendment-0/toolE/stmtdiff-S-E.err` |
| `6211c57091b2b550948f5468e7c6f6714d113603` | `amendment-0/toolE/stmtdiff-S-E.txt` |
| `e69de29bb2d1d6434b8b29ae775ad8c2e48c5391` | `amendment-0/toolE/stmtdiff-S-E′.err` |
| `cdd8f5c90a796e54703d7682d760ef3ba1ab2ddb` | `amendment-0/toolE/stmtdiff-S-E′.txt` |
| `83603d312fd4a9dd60bd342fa318d1358273b851` | `amendment-0/toolE/toolE-diff-E-E′.txt` |
| `7faa2b5a57894f17a9f877a866bf25221ddac643` | `amendment-0/tools/bytecheck.py` |
| `8d44f31237a1b3af07120685fefdb8ee5a9a4627` | `amendment-0/tools/hunkcheck.py` |
| `6fa24b93358bbcd1859d5d2686f0d5b30d310d7b` | `amendment-0/tools/make_select.py` |
| `edf29b5e5678afad41010a0a953c68bcf3cc9ac6` | `amendment-0/tools/memrun.py` |

The same 41 files appear, with SHA-256 values, in the list that `run.sh` prints at the head of
its log (run 2's log, lines 4 to 44; the SHA-256 of those 41 lines is
`fdd382496634aa7dd2d8f71100b9c99fd0eed7b06b8d6a9a5366670ed0998fd6`). In the confirmation's log,
that list with the lines of `CONFIRMATION.md` and `confirmation/` removed must equal those 41
lines byte for byte.

The files of trials 4 and 5 are pinned by `check.sh` itself (taken from T5 by `git archive`, with
the `SHA256SUMS` checks of its integrity step), unchanged.

### Files added by R (`T6/confirmation/`)

R adds exactly these files besides `T6/CONFIRMATION.md`. `confirmation/prerun.sh` checks every
committed file of `confirmation/` against this table and fails if one is missing from it or
differs.

| File | Purpose | SHA-256 |
| --- | --- | --- |
| `confirmation/prerun.sh` | the pre-run checks PR1 to PR3 | `6b46a2deeaf1e5effbb26a31f27c40d4a53a85e0248f2fba61d9baa56b348f89` |
| `confirmation/ParseOnly.lean` | the parse-only gate of PR2 (core `Lean` syntax only) | `bb9343c4e6e1258e7f66c7015e60332ecf9c13bfbe5191946019bce2492e6b8d` |
| `confirmation/fix-52eec87-ad89026.diff` | the expected text of the fix (FX1) | `6bf0fb8b378c16eb5f9be2129c318e29890c616f23fcf0e540bd935c3ab8b4f7` |
| `confirmation/FixNeutral.lean` | the post-run check F | `084a3300e8f0cab80d5da02691f707914d91ad7ee378ec8bb8050116e4dd8dad` |
| `confirmation/postrun.sh` | after the run: the log's SHA-256, F, the K3 analysis, the section comparison, copies into `results/` | `163ee5f0c057c7d02199bea2ec0f89ef8f392beba7b882f75534ba607a9e5c7b` |
| `confirmation/ANALYSIS.md` | the analysis (under review; not registered as evidence) | `feab91ea5beaca1471a03fe04564959a42b6f2c37148ecbef95f96361fd52ee2` |
| `confirmation/lean/K3.lean` | the K3 analysis, re-run after the run (not evidence) | `f27ddf731509fc97cb184ad4997a4054465e32895cb535c80f23949ed99b1726` |
| `confirmation/lean/K3.out` | its output in the analysis | `7f9a29a37e5549492e23650f9c34dcc394193f892cb7e38bf456ae1b599e638c` |
| `confirmation/lean/PlanClosure.lean` | the analysis's walk from `Plan.check`, re-run after the run (not evidence) | `2fddae596d403cfc9cd3eb0e8919597fa22d566460163437d47f2d1143157cac` |
| `confirmation/lean/PlanClosure.out` | its output in the analysis | `4947c8458ecf56476326d457a77ba2699f8726900ed5b9b67795ab12d96d9b4e` |
| `confirmation/lean/MaxRec.lean` | the analysis's check of the option (cited) | `0e4a8449c9435832e02b97c25780d6821acf749f557c6c25f64e1923cf23dc29` |
| `confirmation/lean/MaxRec.out` | its output in the analysis | `cbec627c27b77f4411abc508634b09d51b209ce7308582f27bd6886160b78654` |
| `confirmation/lean/Calibrate.lean` | the analysis's calibration (cited; **not** run by this confirmation) | `752ddbb1af21c5837fd1da9a80135b295ed0817b4a7ca9207bce27cfe1daacd6` |
| `confirmation/lean/Calibrate.out` | its output in the analysis (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `confirmation/lean/ParseOnly.lean` | the analysis's version of the gate (cited) | `11d8385c9ccbd3d407c35c4ae2073f878e777422780502f62217389c11520ebd` |
| `confirmation/lean/ParseOnly.out` | its output in the analysis | `3feb11d3bfb3473c9b6a3f5ef6f5b09543817c32ef5658047e1b0add9b236423` |
| `confirmation/tools/sections.py` | the descriptive section comparison | `474a3028d282c549e51b7d804703235e3aca01084ecc27bd6becfe36f959220a` |
| `confirmation/tools/bodycmp.py` | the analysis's text check of `selectWithVia` (K3) | `2f7f003afc16aec59fbe0c305bfb0604c58193481ff8838ec7912fbc04a8e7c5` |
| `confirmation/tools/memrun.py` | the analysis's memory watcher (cited) | `930fc58cc5dc242960933ada5b2bcb548efbd2f63ddb634d833ecaeecf73de79` |

`run.sh` hashes these files into the log as well. `check.sh`, `run.sh` and `tools/package.py`
read none of them. If the analysis is corrected by its review before registration, the files
of the analysis are copied again and this table is updated before R is committed.

### Clean start

- The run starts in a **fresh full clone** at R (with `origin` set, so that the integrity row's
  `git ls-remote` can run), or in a checkout where nothing ignored exists under `T6/`.
- Before the run, these are recorded (into a file **outside** the checkout, see PR1):
  `git rev-parse HEAD` (must be R), `git status --porcelain` (must be empty),
  `git status --porcelain --ignored -- T6` (must be empty: no `T6/out/`, `T6/.work/`,
  `T6/.lake/`), and `git worktree list` (only the clone itself).
- **Why ignored files matter.** `check.sh` reuses what is under `T6/.work/` and `T6/out/`: an
  existing `.work/<name>` worktree is reused as it is (`wt_add`), `.work/reuse` is not
  re-extracted, `.work/cache-at` steers the build cache, and later steps read
  `out/status/*` written by earlier steps (for example `out/status/toole`, read by P1′ and
  P1b′). A left-over file from run 1 or run 2 could therefore stand in for a step of this run.
  None of this is visible to `git status --porcelain`.
- `run.sh` names the log `results/<commit>.log` only when `git status --porcelain` is empty, and
  this test is **not** filtered (unlike `check.sh`'s). Nothing may therefore be written inside
  the checkout between the clean-start record and the end of `run.sh`.
- The build cache `TRIAL_CACHE_HOME` may be warm. Lake's trace hashes decide what is rebuilt.
  It is recorded only: its path and the size of its `.lake` and `std/.lake` (`du -sm`), by
  `prerun.sh`. `TRIAL_TMPDIR` is set outside the checkout and recorded.

## The four-line fix: what it changes and what it does not

`git diff 52eec87 ad89026` changes two files of trial code and nothing else (checked for this
draft):

- `OfferTrial/T6.lean`: `set_option maxRecDepth 8192 in` is added before `P50_T3m_P3a`,
  `P50_T8_P8c` and `NK1_T4a`.
- `OfferTrial/T6Scratch.lean`: one structure-instance field line of `SCneg_h` is re-indented;
  `git diff -w` of the file is empty.

**What it cannot have changed (text, checked before the run, FX1 to FX3; outcome-free).**

- **FX1.** `git -C <top> -c core.quotePath=false diff --no-color --no-ext-diff --src-prefix=a/
  --dst-prefix=b/ -U3 52eec87 ad89026 -- T6 ':!T6/results'` equals
  `confirmation/fix-52eec87-ad89026.diff` byte for byte (41 lines, SHA-256 `6bf0fb8b…`).
  `git diff --quiet 52eec87 ad89026 -- . ':!T6'` succeeds.
- **FX2.** The judgment conditions are unchanged: `check.sh`, `run.sh`, every `tools/*.py`, every
  `expected/*`, `mains/T6Meta.lean`, `OfferTrial/T6Spec.lean`, `PREREGISTRATION.md` and
  `amendment-0/` have equal blobs at `52eec87`, `ad89026` and R. The library under test (E′, and
  the five theorems in it) is not touched by the fix: E′ is a pinned commit outside the trial
  directory.
- **FX3.** In `T6.lean`, every line other than the three added `set_option` lines is equal at
  `52eec87` and `ad89026`, so the statement and proof text of every trial theorem is unchanged.
  `git diff -w` of `T6Scratch.lean` is empty, so its tokens are unchanged.

**What the option is, and what RUN2.md says wrongly (analysis, under review).** `set_option … in`
applies to one declaration. In Lean 4.36, `maxRecDepth` bounds the elaborator **and** is passed
to the kernel (`Kernel.Environment.addDecl` calls `addDeclCore env maxHeartbeats (maxRecDepth.get
opts) decl`, `src/lean/Lean/AddDecl.lean:23-28`). So `RUN2.md`'s sentence "the option bounds the
elaborator's recursion only" is **not accurate**, and this confirmation does not rely on it. The
option is a resource bound: it can make a check fail or succeed; it is not part of a declaration's
type or value; it cannot make a false statement provable and cannot add an axiom. The analysis
found, post hoc on run 2's code, that for the three declarations the stored types are
`Expr.equal` to the same statements elaborated without the option, that their axioms are
`propext`, `Classical.choice` and `Quot.sound`, and that the kernel accepts the stored terms at
the default limit 512.

**F, the post-run check of the fix (registered here; it can only make the outcome stricter).**
After `run.sh` has finished, and never before, `confirmation/postrun.sh` runs
`confirmation/FixNeutral.lean` against the trial package assembled from R by
`tools/package.py Ep` on E′, in a scratch worktree under `TRIAL_TMPDIR` (not under
`T6/.work/`). It prints `F PASS F1 <name>` or `F FAIL F1 <name>`, and likewise for F2, then
`F: HOLDS` or `F: DOES NOT HOLD`. **F holds only when all six lines `F PASS F1|F2 <name>` are
present**; a missing line (an early stop of `postrun.sh` included) counts as failing. For each of
`P50_T3m_P3a`, `P50_T8_P8c` and `NK1_T4a`:

- **F1 (registered).** The stored type is `Expr.equal` to the declaration's statement text
  (copied from `T6.lean`; `prerun.sh` checks that the copy equals it, with runs of white space
  read as one space) elaborated as a `Prop`
  under the default options, outside any `set_option … in`.
- **F2 (registered).** `#print axioms` lists at most `propext`, `Classical.choice` and
  `Quot.sound`.
- **F3 (descriptive).** The kernel alone accepts the stored type and value under a fresh name at
  the default `maxRecDepth`; and the same proof without the option fails as in run 1 (inside
  `#guard_msgs`, on an `example`, which adds nothing to the environment).

If F does not hold, for **any** of the three declarations (`NK1_T4a`, which serves only a held-out
pair, included), the rows of that declaration are **Incomplete** (the statement shown is not
shown to be the registered one), as a failing identity check makes a pair Incomplete in "The
counting rule", and **the confirmation is Incomplete** unless it is refuted. F never turns a FAIL
or an Incomplete row of the run into a PASS.

**Re-running `postrun.sh` (decided in advance).** `postrun.sh` observes nothing that the run did
not already fix: it rebuilds the same pinned package and reads it. If an attempt stops for the
environment before `FixNeutral.lean` has printed its output (a `STOP` line: free disk under
500 MB, a missing cache or reuse directory, a failed worktree; or a killed process), `postrun.sh`
alone may be run again; `run.sh` is never re-run. An attempt in which `FixNeutral.lean` printed
its output is final for F, whatever it printed; an attempt killed after `FixNeutral.lean` wrote
any line counts as one that printed its output. Every attempt writes to its own directory, is
copied into `results/`, and is listed in the report. A worktree left by a stopped attempt is
removed by the next one, after its build cache is moved back.

**Checked before registration (tool), 2026-12-22** (commands and exit codes in the draft's
`NOTES.md`): `FixNeutral.lean`, unchanged, against the package the analysis had built at
`ad89026`'s code: six `F PASS` lines (exit 0); a copy with `ty_NK1_T4a` changed: `F FAIL F1
NK1_T4a`. `prerun.sh` and `postrun.sh` end to end in a throwaway clone, with a local commit in
place of R (never pushed) and a copy of run 2's log as a fake log: `F: HOLDS`, the K3 analysis
re-ran (exit 0), and every section equals run 2's; an attempt without `.work/reuse` stopped and
printed `F: DOES NOT HOLD` (exit 1); an attempt after a simulated crash returned the cache and
removed the left worktree first.

**Review item.** The independent reviewer confirms, from FX1 to FX3 and the diff, that the fix
changes no judgment condition and no statement, before registration.

## Criteria kept unchanged

Every criterion of PREREGISTRATION.md applies to this run **as worded there**. Nothing below
restates them with a different meaning; where a row is named here, the section of
PREREGISTRATION.md governs.

| What | Where in PREREGISTRATION.md |
| --- | --- |
| E′'s allowed changes (i) to (iv), the proof-style rule, the blob table, R1, the integrity row (E′ on the remote branch) | "Exact objects"; "What E′ may change relative to E" |
| The five statements `Stmt3x`, `Stmt3m`, `Stmt4a`, `Stmt4b`, `Stmt8`, the identity check IS and its three negative controls, the wrapper `factsVia` and B1 | "The statements Stmt_j, fixed now" |
| `profileSpec` and its pinned blob; the soundness rows Spec-T_j; SC with its direct and transitive negative controls; the axiom bound; COR and NCOR-k and how they are counted (class C, never a catch) | "The specification `profileSpec`, fixed now" and its subsections |
| Protected scope; what the five do not state | "Protected scope"; "What the five do not state (a boundary)" |
| The mutants L6, L7, L8 (critical) and K1, K2, K3 (held out, descriptive), the `mutate.py` diff and self-test, the verdict row "the mutated definition itself elaborates" | "Mutations" |
| The cases | "Cases" |
| P1′, P1b′, P2, P3, P4, P5, P7, P8, P10, P40, P41(i) and P50 (19 instances), exactly the list of part (b) (P6 and P9 are not in it); trial 5's part (b) controls (B1, B2, D0 to D8-P8, W controls, guard twins, extra axiom) | "Predictions", "At E′, without mutation" |
| The six critical pairs, their theorems, negation theorems and inputs; "for L6, P3, the only path is T3x" | "The critical pairs" |
| The expected classes F, B, "—" (descriptive) | "Expected class of each new theorem under each mutation" |
| K1, K2, K3 predictions and negation theorems | "Held-out mutations K1, K2" |
| The selectivity theorems and the negative control `StmtEq` (a failing control makes every pair not caught) | "Selectivity theorems and their negative control" |
| Conditions 1 to 5; the overriding rule; build failure is class B; both theorems of a row; when a pair is not caught and when it is Incomplete; DP descriptive; W controls in addition; COR, NCOR and Spec-T_j never make a pair caught | "The counting rule" |
| ES with its expected self-test output; DP; the reused tools | "Instruments" |
| (a), (b), refuted as registered, Incomplete, what is descriptive, post hoc readings | "Verdict, fixed in advance" |
| One build at a time; 350 MB disk stop; clean tree | "Resources" |

In particular:

- A pair is **caught only if its negation theorem proves the mutated statement false** (condition
  3 with the overriding rule), with conditions 1, 2, 4 and 5 also met. An error-set entry alone
  (a proof that breaks) is class B and catches nothing.
- **Incomplete precedence** is as registered: a failure of condition 2, 3 or 5 makes a pair **not
  caught** (stricter than Incomplete); a failure of condition 4 or of an instrument self-test
  makes it Incomplete; an Incomplete pair never makes S hold; S is Incomplete unless a critical
  part is refuted, and refuted takes precedence.

**Nothing is loosened.** Explicitly:

- no criterion, mutant, pair, case, control, instrument, expected file or counting rule is
  changed, removed or reinterpreted;
- no "void" or "instrument fault" class is added: a build failure caused by a resource limit, a
  parse error or a timeout counts exactly as PREREGISTRATION.md counts it (a FAIL or an
  Incomplete row). The reason: a false negation theorem can also stop at the recursion limit, so
  voiding such failures could hide a refutation;
- no file-level or other new `set_option` is added, and the trial code is not restructured;
- no row of run 1 or run 2 is reused;
- K1, K2 and K3 stay descriptive, as Amendment 0 records;
- F and the pre-run checks only add ways for the run not to start or to be Incomplete; none can
  produce a PASS.

**Statement false versus proof broken.** The report keeps them in separate columns for every
mutant and theorem: "in the error set" (the proof breaks; class B; counts nothing alone) and
"negation theorem elaborates within the axiom bound" (the statement is false under the mutation;
class A when conditions 1 to 5 hold).

## Pre-run checks (they produce no outcome rows)

Run by `confirmation/prerun.sh`, in this order, immediately before `run.sh`, with every output
written **outside** the checkout (in a new `TRIAL_TMPDIR/prerun-<UTC time>/` for each attempt;
`TRIAL_TMPDIR` and `TRIAL_CACHE_HOME` must be absolute paths outside the clone) and copied into `T6/results/`
only after `run.sh` has finished. They build and elaborate **no** trial module and **no**
registered row: no P50 instance, negation, selectivity, `StmtEq`, soundness, COR, NCOR, B, D, W
or guard; no mutant; and no `decide` calibration on any subgoal. They do not run `check.sh`.

- **PR1, inputs and environment (text and hash checks only).**
  - The caller's `LC_ALL` is `C` (read before `prerun.sh` sets its own locale).
  - HEAD is R; R's only parent is `dae0344`; R adds only `T6/CONFIRMATION.md` and the files of
    `T6/confirmation/`, with the SHA-256 values above.
  - The 41 trial-code blobs at R equal the table above, and R's tree outside `T6/` equals
    `ad89026`'s.
  - `check.sh` and `run.sh` have the SHA-256 values above.
  - FX1, FX2 and FX3 hold.
  - The pinned commits of `check.sh` are present; E′'s parent is E.
  - `lean --version`, `lake --version` and `python3 -I --version` print the pinned lines;
    `LEAN_NUM_THREADS=1`.
  - The clean-start record above: `git status --porcelain` empty, `git status --porcelain
    --ignored -- T6` empty, `git worktree list` shows the clone only.
  - `git ls-remote origin` of the research branch answers with a commit of which E′ and R are
    ancestors: R was pushed before the run (a reachability check; the registered integrity row
    runs again inside the run).
  - The statement texts of F1 in `confirmation/FixNeutral.lean` equal those of `T6.lean`.
- **PR2, parse-only gate.** `confirmation/ParseOnly.lean` (run with `lean --run`, which
  elaborates nothing of the parsed files) parses every command of `OfferTrial/T6.lean`,
  `OfferTrial/T6Scratch.lean`, `OfferTrial/T6Spec.lean`, `mains/T6Meta.lean` and
  `confirmation/FixNeutral.lean` with the syntax of core `Lean` only, and reports every parse
  error. This is sound because no file of trials 4, 5 and 6 declares syntax, and the syntax
  declared in the library at E′ (`table_simp`, `issue_simp`, `model_frontend`,
  `declare_outcomes`, `#private_names_exist`; `prerun.sh` holds the exact list of declaring
  lines and fails if the library's list differs) is used by none of the parsed files; all of
  this is checked by `grep` in PR2 itself. (Trial 4's `OfferTrial/Fixture.lean` uses `model_frontend`;
  it is reused code, pinned by `check.sh` and unchanged since trial 4, and is not parsed here.)
  No project module is built for the gate. (The analysis's version of the gate
  imported `OfferTrial.T5S`, whose build elaborates trial 5's rows; that import is not used
  here.) **Checked before registration (gate), 2026-12-22:** on the four trial files at
  `ad89026` the gate parsed 98, 16, 5 and 36 commands with no parse error (exit 0), and on
  `confirmation/FixNeutral.lean` 17 commands with none; on run 1's `T6Scratch.lean` (`52eec87`),
  the control, it reported `48:45: unexpected identifier; expected '}'` (exit 1), run 1's
  defect. No project module was built for this.
- **PR3, resources.** On the file systems of the checkout, of `TRIAL_CACHE_HOME` and of
  `TRIAL_TMPDIR`: at least **1000 MB** free (`df -m`). `MemAvailable` at least **4 GiB**. **No
  other Lean build running on the machine** (no `lean` or `lake` process); the run is started
  only then. (The registered 350 MB stop inside the run is unchanged.) Why 1000 MB: in runs 1
  and 2, free disk fell by 143 MB and 146 MB from the first probe to the lowest (1242 and
  1229 MB), so a start at 1000 MB stays well above the 350 MB stop.

**If any pre-run check fails, `run.sh` is not started, and nothing is recorded as a result.** The
report states only which check failed and its output. Then:

- a failure of the **environment** (PR1's toolchain, Python, clone state or remote reachability;
  PR3) may be corrected and the pre-run checks repeated, because no outcome has been observed;
- a failure of the **pinned inputs** (a blob, a SHA-256, FX1 to FX3, or a parse error in PR2)
  cannot be corrected under this registration, since the code is pinned. The registration lapses
  without a result; any corrected code needs a new registration.

## The run: a full re-run of `check.sh`

The run is **one** invocation of `T6/run.sh` from the clean clone at R, with `LC_ALL=C`,
`LEAN_NUM_THREADS=1`, and `TRIAL_CACHE_HOME` and `TRIAL_TMPDIR` set to absolute paths outside
the clone. `run.sh` runs every step of
`check.sh` in its registered order: integrity, the four self-tests, comb main, comb Ep, p2c, p41,
p1, p1b, mutation L6, L7, L8, K1, K2, K3, extra-axiom, pairs, cache-return.

**No section of run 1 or run 2 is reused.** The reasons:

- Steps of `check.sh` read state left by earlier steps (`out/status/*`, `.work/`). Mixing
  sections from different runs would join outputs that no single run produced.
- The integrity row reads the remote branch head and the clean-tree state at run time; it cannot
  be reused.
- The trial-package part of comb Ep and the pairs read `T6.lean` and `T6Scratch.lean`, which
  differ between run 1 and run 2; run 1 has no such rows and run 2's are post hoc.
- Not everything is logged (the build cache state, the OS), so identity of an earlier section's
  inputs cannot be shown from the logs alone (analysis, under review).
- A full run takes a few minutes (3 to 4 minutes in both earlier runs), so reuse saves little.

Run 1's and run 2's sections serve only as **descriptive** reference outputs: after the run,
`confirmation/tools/sections.py` compares the confirmation's sections with them after normalizing clock
times and `disk:` lines, and the report lists every difference. A difference changes no verdict;
it is reported as possible drift of the environment.

## K3

**As registered.** K3 is held out and descriptive (Amendment 0). No negation theorem is
registered for any (K3, P_j) pair. Under the counting rule, a pair without a negation theorem is
not caught. The pairs (K3, P3), (K3, P4) and (K3, P8) are therefore **expected to be not caught
(0 of 3)**, and this is **not counted against the hypothesis**: K3 enters neither part (a) nor
part (b), and "What the five do not state" records it as a boundary (the multiplicity of the own
requirements). Under K3 the five are expected in the library's error set (their proofs break,
class B); that counts nothing. `NCOR-K3` is class C, counted apart. No negation theorem for K3 is
added by this registration.

**K3 analysis (not registered, outside the verdict).** The report gives, in a section titled
"K3 analysis (not confirmation evidence)", the results of `confirmation/lean/K3.lean` (with its
text check `confirmation/tools/bodycmp.py`) and `confirmation/lean/PlanClosure.lean`, re-run by
`postrun.sh` after the registered run against the same assembled package, with their exit codes
and axiom lines. They come
from the analysis (analysis, under review) and are recorded as analysis only:

- **Preserved under K3** (proved for every input on E′'s definitions, through the wrapper):
  - the verdict met or unmet;
  - whether a candidate is excluded (`exclusions … = []` under K3 exactly when under E′);
  - the number of reasons per candidate, and the reasons when every own requirement is met;
  - the record's profile, considered names, comparison (ranking steps) and decision;
  - invariance of the record under permutation of the candidates;
  - the set of failing requirements (membership).
- **Changed under K3:**
  - each failing own requirement appears twice in an `.unmetAssurance` reason (the extra copy in
    front), so the failing list as a sequence or multiset differs;
  - the `excluded` reasons and whole-record equality (trial 4's P4 guard `fff` would read
    `[r4, r4, rA', rB]` in place of `[r4, rA', rB]`);
  - the difference arises only for a candidate that has a failing own requirement and is
    excluded at the assurance step.
- **The five statements stay true under K3:** each `Stmt_j (factsVia profileK3)` is proved,
  directly and through the five applied to the candidate with `own` duplicated, on the three
  standard axioms. So no negation theorem for K3 can exist among the five, which is why its
  0 of 3 is expected. Only the statements stay true; the proofs break.
- **`Plan.check`:** a transitive walk from `Plan.check`, verified on E′'s environment, reaches no
  constant of `Select`, nor `Candidate.profile` or `Candidate.facts`; `Plan.lean`'s blob is equal
  at main and E′. So K3 changes no verdict of `Plan.check`.
- **Not shown:** `bestCandidates` and `admitted` under K3.

These results are never cited as confirmation evidence and enter no row. If the independent
review of the analysis withdraws one, the report says so.

## Decision rule

The outcome of this confirmation is read from the single log of the run, by applying "Verdict,
fixed in advance" of PREREGISTRATION.md **as worded**, plus F:

- **Confirmed** if and only if all of these hold:
  - the pre-run checks passed and `run.sh` ran once to its summary line, from R, with the
    clean-tree log name `results/<R>.log` (not `+worktree`);
  - the log's header (commit, file list, toolchain lines) matches the pins above;
  - S (trial 6) **holds** by the registered verdict: (a) each of the six critical pairs is
    caught, and (b) every row of part (b) holds;
  - every registered row is present in the log (a row missing from the log is Incomplete, never a
    PASS);
  - F holds: all six lines `F PASS F1|F2 <name>`, for the three declarations, are present.
- **Refuted** if any part of (a) or (b) is falsified as worded, or a control serving it is not
  caught. Refuted takes precedence over Incomplete.
- **Incomplete** otherwise: a row whose method is not met (as registered), a log header that does
  not match the pins, a run that stops before its summary (the 350 MB disk stop, a killed
  process, a machine failure), or a failing or missing F.
- K1, K2, K3, NCOR-K1 to NCOR-K3, DP, F3, the expected classes, the comparison with run 1's and
  run 2's sections, and the K3 analysis are descriptive.

**What each outcome means.** "Confirmed" means: the fixed trial code, pinned and run once from a
registered commit, meets every criterion of PREREGISTRATION.md. It does not change run 1's
verdict, it is not an assurance of E′ or of the product, and it decides no adoption. "Refuted"
or "Incomplete" means that the confirmation did not confirm, for the reasons recorded.

**On a failure.** There is **no fix-and-rerun** under this registration. Once `run.sh` has
started, the run is the run: a FAIL, an Incomplete row, a stop or a crash is reported as it is,
with its log. A further attempt would need a new registration, would be decided by the
maintainer, and would not replace this outcome. A narrower reading formed after the result is
labelled post hoc and replaces no outcome.

## Registration procedure

1. **Before registration.** The files of `T6/confirmation/` are written (done in staging, with
   the SHA-256 values above). The independent reviewer reviews this file, those files, FX1 to
   FX3 (the review item above) and the gate's soundness argument. The gate was dry-run, labelled
   "checked before registration (gate)" (see PR2), and the tools were tested, labelled "checked
   before registration (tool)" (see F). **Nothing beyond run 2 and the analysis is built before
   the run.** What was built before registration, all at code whose outcomes run 2 already shows:
   run 1 and run 2 in full (main, E, E′, the six mutants, and the trial package with
   `OfferTrial.T6` at `52eec87`'s and at `ad89026`'s code); the analysis's copy of E′ (`Select`,
   `Plan`) with the trial package built at `ad89026`'s code (`OfferTrial.T6` included), on which
   the analysis ran `MaxRec.lean`, `K3.lean`, `Calibrate.lean` and `PlanClosure.lean`; and, for
   the tool tests, `FixNeutral.lean` on that same package and one trial package at the same code
   built by `postrun.sh` in a throwaway clone. No trial code other than the pinned files and the
   files of `confirmation/` was elaborated.
2. **Registration.** The Status line is changed to "REGISTERED" and nothing else is edited. The
   commit R is made with exactly the files listed under "Pinned inputs", as a child of
   `dae0344`, and **pushed to the research branch before the run** (`prerun.sh` checks it).
   **R's commit SHA is the registration.** It is the only value of this file not fixed in it,
   with the run-time values (log SHA-256, free disk, cache size).
3. **The run.** In a fresh clone at R, with no other Lean build running on the machine:
   `LC_ALL=C confirmation/prerun.sh`; if it prints `PRERUN: PASS`, `LC_ALL=C ./run.sh` once, at
   once, from the same shell. `run.sh` lists the trial files with `sort -z` under the caller's
   locale, and run 2's list is in C order; `prerun.sh` fails if the caller's `LC_ALL` is not `C`.
4. **Right after the run,** before any edit, the SHA-256 of `results/<R>.log` as written by
   `run.sh` is recorded. If a line must be redacted (for example a path of the scratch directory
   that the tool cut before `run.sh`'s rewriting matched it, as in run 1), only that prefix is
   replaced, and the report gives both SHA-256 values and the changed line numbers.
5. **After the run:** `confirmation/postrun.sh` (F, then the K3 analysis, then the section
   comparison), building outside the checkout, then copying its outputs into `results/`.
6. **The report** is `T6/results/CONFIRMATION-RUN.md`, committed with `results/<R>.log`,
   and the copies `postrun.sh` makes of every attempt, `results/<R>-prerun-<time>-prerun.txt` and
   `results/<R>-postrun-<time>-{postrun,fix-neutrality,k3-analysis,sections}.txt` (`<R>` is R's
   7-character prefix, as `run.sh` names the log), in one commit whose parent is R and which changes only
   `T6/results/`. It states: the outcome under the decision rule; the pairs table with the
   columns "in the error set" and "negation theorem" kept apart; part (b) row by row; the
   "Correspondence" table (COR, NCOR) counted apart; the held-out pairs; F; the K3 analysis
   section, labelled as such; the descriptive differences from run 2; and the log's SHA-256.
   It is reviewed independently after the run.

## Out of scope

- The verdict of run 1 and the verdicts of trials 1 to 5, which are unchanged.
- Adoption of E′ or of the five theorems into the product, and any merge.
- Any change to E′, to the trial code, to an instrument or to a criterion.
- Mutations outside the body line of `Candidate.profile` ("Protected scope").
- Further confirmations.

## Amendments

### 2026-12-22, before results: the registration lapsed

The registration at `a2b075257cb703a2e1d0391f1268ade87a3841f7` lapsed at pre-run check FX1
(`git diff` abbreviated the blob ids of two `index` lines to 8 characters in a fresh clone, where
the registered file has 7; `results/CONFIRMATION-1-LAPSED.md`). As "Pre-run checks" requires for
a pinned input, it lapsed without a result: `run.sh` was not started and no outcome was observed.
It is superseded by the registration at the commit that adds `CONFIRMATION-2.md`.
