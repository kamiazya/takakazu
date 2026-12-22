# Preregistration (DRAFT): trial 6, a confirmation run of the fixed trial code, second registration

Status: **REGISTERED.** This file is registered only at the commit that adds it, R2,
as described under [Registration](#registration-procedure). Later edits are only appended under
[Amendments](#amendments), each dated and marked "before results" or "after results".

Notation as in `T6/CONFIRMATION.md` ("CONFIRMATION.md"): `T6` is
`research/selection-own-properties-trial-6/`, "PREREGISTRATION.md" is `T6/PREREGISTRATION.md`, and
section names in quotation marks are sections of CONFIRMATION.md unless another file is named.

## Relation to the first registration, to run 1 and to run 2

- **The first registration** of this confirmation, CONFIRMATION.md at
  `a2b075257cb703a2e1d0391f1268ade87a3841f7`, **lapsed without a result** at its pre-run check FX1
  (`T6/results/CONFIRMATION-1-LAPSED.md`; its Amendment of 2026-12-22). `run.sh` was not
  started, and no outcome was observed. That classification is kept as written.
- **This file is the second registration of the same confirmation.** It reuses CONFIRMATION.md
  **by reference**: every section of CONFIRMATION.md applies to this registration as written,
  among them "Relation to run 1 and run 2", "Decisions in force", "Pinned inputs", "The
  four-line fix", "Criteria kept unchanged", "Pre-run checks", "The run", "K3", "Decision rule"
  and "Registration procedure", **except for the changes listed under [Changes](#changes)**,
  which are the only ones.
- Run 1's registered refutation stays trial 6's result. Run 2 stays supplementary. This
  registration, like the first, is a registered reproducibility check, not a rerun to overturn
  run 1.

## Changes

Each change either fixes an environment dependence of a check, or adapts a name to the second
registration. None changes a criterion, a mutant, a pair, a control, a counting rule, the
precedence of Incomplete, the decision rule or the pinned trial code.

### C1. FX1 compares full blob ids

FX1 (CONFIRMATION.md, "The four-line fix") is replaced by:

- **FX1′.** `git diff --full-index` of the trial code between `52eec87` and `ad89026`, made with
  the options and settings of `confirmation-2/prerun.sh` (`G` and `FD`: `--no-color
  --no-ext-diff --no-textconv --no-renames --full-index --diff-algorithm=myers
  --indent-heuristic --inter-hunk-context=0 --src-prefix=a/ --dst-prefix=b/ -U3`, with
  `core.quotePath`, `diff.noprefix`, `diff.mnemonicPrefix`, `diff.relative` and
  `diff.suppressBlankEmpty` set on the command line), equals
  `confirmation-2/fix-52eec87-ad89026.full-index.diff` byte for byte (41 lines, SHA-256
  `6536ff8ab98db89b4155a49a7c0a3c43943ab2916e65bae75b54c8a287737037`). `git diff --quiet 52eec87
  ad89026 -- . ':!T6'` succeeds, as before.

The new expected file differs from the first registration's
(`confirmation/fix-52eec87-ad89026.diff`, `6bf0fb8b…`) only in its two `index` lines, which now
hold the full blob ids (`90c2d23c854f343cb286e57c349623aa429e306f..e50cbd435041e6e44ae47c5d3c86e3ae49946613`
and `741caa0bfddfed15463414b7756f9c18e705b8bd..68ef090e0e588dc04dcf656d86c8db0c494a116f`).
It was made in the working repository and checked to be byte-identical in the fresh clone in
which the first registration lapsed. **FX1′ is stricter than FX1:** it pins 40 characters of each
blob id where FX1 pinned 7, and it no longer depends on git's choice of abbreviation.

### C2. The commits

- **L** (the lapse-record commit) has the single parent `a2b0752`. It adds
  `T6/results/CONFIRMATION-1-LAPSED.md` and changes `T6/CONFIRMATION.md` only by replacing the
  line `(none)` under "Amendments" with the appended Amendment entry. Nothing else.
- **R2** (this registration) has the single parent L. It adds only `T6/CONFIRMATION-2.md` and
  the files of `T6/confirmation-2/` listed below. Nothing else; in particular `confirmation/` is
  unchanged since `a2b0752`.
- Wherever CONFIRMATION.md says R, this registration reads R2: the clean start at R2, the log
  `results/<R2>.log`, "R2 is on the remote research branch (pushed before the run)", and "R2's
  tree outside `T6/` equals `ad89026`'s".
- The 41 trial-code blobs are as in "Pinned inputs"; the files left out of that comparison are
  `results/`, `CONFIRMATION.md`, `CONFIRMATION-2.md`, `confirmation/` and `confirmation-2/`. In
  the log's file list ("Decision rule"), the lines of those four paths are removed before the
  comparison with run 2's 41 lines.

### C3. The scripts

`confirmation-2/prerun.sh` and `confirmation-2/postrun.sh` take the place of
`confirmation/prerun.sh` and `confirmation/postrun.sh` for this registration. Every other file of
`confirmation/` (`ParseOnly.lean`, `FixNeutral.lean`, `lean/`, `tools/`, `ANALYSIS.md`) is used
unchanged, at its SHA-256 in CONFIRMATION.md's table, which `confirmation-2/prerun.sh` checks
again. `confirmation-2/postrun.sh` differs from `confirmation/postrun.sh` only in its header
comment and in `df -P`. The report is `T6/results/CONFIRMATION-2-RUN.md`.

| File | Purpose | SHA-256 |
| --- | --- | --- |
| `confirmation-2/prerun.sh` | the pre-run checks PR1 to PR3 of this registration | `f92e24eec37a0600ad9eeb5075ed30ad8216cdae05934d5205623884c68805af` |
| `confirmation-2/postrun.sh` | after the run: the log's SHA-256, F, the K3 analysis, the section comparison, copies into `results/` | `ef96ef6130438656f036ec8c8e006bb7ee4bd1f89c0d097189032b1272edc8ef` |
| `confirmation-2/fix-52eec87-ad89026.full-index.diff` | the expected text of FX1′ | `6536ff8ab98db89b4155a49a7c0a3c43943ab2916e65bae75b54c8a287737037` |
| `confirmation-2/fresh-clone-prerun.txt` | the record of C6 | `a97e80f9c24ad389b2fdb76af630f54a47d790e60e486118112caee288ca3121` |

### C4. Environment requirements made explicit (environment checks, correctable)

The audit below found that `check.sh`, which is pinned, compares text that git abbreviates:
P1b′'s text check compares `git diff E E′` with `expected/hunks-E-E′.diff`, whose `index` lines
hold 7-character blob ids, and the mutation sections print `git diff`. In the fresh clone of the
first attempt, git abbreviated those ids to 8 characters. `check.sh` cannot be changed, so the
environment must reproduce the one in which the expected file was made. These are **environment**
requirements in the sense of "Pre-run checks" (a failure may be corrected and the pre-run checks
repeated, since no outcome is observed):

- **E1.** The clone's own configuration sets `core.abbrev` to 7 (`git config core.abbrev 7`, set
  before the pre-run checks), and no other configuration sets it.
- **E2.** The four blob ids of the `index` lines of `expected/hunks-E-E′.diff` abbreviate to 7
  characters in the clone (they are unambiguous at that length).
- **E3.** No git setting of `diff.*`, `color.*`, `grep.*`, `status.*`, `interactive.*`, `log.*` or
  `format.*` is in effect (each could change the text that `check.sh`, `run.sh` or the pre-run
  checks compare, or what `git status --porcelain` lists).
- **E4.** `df -m /` prints one data line, whose fourth field equals `df -P -m /`'s (the disk stop
  of `check.sh` reads it).
- **E5.** No environment variable whose name starts with `GIT_` is set when `prerun.sh` starts
  (`GIT_DIFF_OPTS` would override `check.sh`'s `-U3`; `GIT_CONFIG_COUNT`, `GIT_CONFIG_KEY_*`,
  `GIT_CONFIG_PARAMETERS`, `GIT_CONFIG_GLOBAL` and the like would set configuration that E3 does
  not see in files). `run.sh` and `postrun.sh` are started from the same shell.
- **E6.** No global excludes: `git config --get core.excludesFile` prints nothing, and
  `${XDG_CONFIG_HOME:-$HOME/.config}/git/ignore` does not exist (either would hide files from
  `git status --porcelain` and from `run.sh`'s `--exclude-standard` file list).

E1 to E6 only make the run's environment equal to the one in which every expected file was made;
they add ways for the run not to start and none for a row to pass.

### C5. The audit of the pre-run and post-run checks

Every check of `confirmation/prerun.sh` and `confirmation/postrun.sh` was read for text that
depends on the environment. What was found, and what `confirmation-2/` does:

| Dependence | Where | Change |
| --- | --- | --- |
| Abbreviated blob ids in `index` lines | FX1 | C1: `--full-index`, new expected file |
| Abbreviated blob ids in pinned code | `check.sh` (P1b′'s text check, the logged mutation diffs) | C4: E1, E2 |
| Git configuration changing diff text (`diff.algorithm`, `diff.renames`, `diff.noprefix`, `diff.mnemonicPrefix`, `diff.relative`, `diff.suppressBlankEmpty`, `diff.interHunkContext`, colour) | FX1; `check.sh`'s diffs | explicit options and `-c` settings on every compared git command (`G`, `FD`); E3 for the pinned code |
| Rename or copy detection in `--name-status` | the checks of the commits' files | `--no-renames` |
| `git grep` settings (`grep.column`, `grep.lineNumber`, `grep.fullName`, colour) | PR2's list of the library's syntax | `-c` settings on the command |
| `git ls-tree -- .` paths relative to the working directory | the 41-blob check | `--full-tree` with the trial path |
| `git ls-files` output split on white space | the tables of files | `-z` |
| `git worktree list` human format | the clean start | `--porcelain` |
| `status.showUntrackedFiles` hiding files from `git status --porcelain` | the clean start; `run.sh`'s log name | E3 |
| `GIT_` environment variables (`GIT_DIFF_OPTS` overriding `-U3`; `GIT_CONFIG_*` setting configuration outside files) | every git command, `check.sh`'s diffs | E5 |
| Global excludes (`core.excludesFile`, the default global ignore file) hiding files | the clean start; `run.sh`'s file list and log name | E6 |
| Locale of `run.sh`'s `sort -z` | the log's file list | unchanged: the caller's `LC_ALL` must be `C` (already in the first registration) |
| `df` wrapping a long file-system name onto two lines | PR3; `postrun.sh`'s disk check; `check.sh`'s stop | `df -P` in the scripts; `/` measured as well; E4 for `check.sh` |
| Time zone | every time stamp | none needed: every `date` is `-u` |
| Absolute paths of the machine | every output | none needed: no compared text holds one; outputs are redacted (`<trial>`, `<clone>`, `<cache>`, `<tmp>`, `~`) |
| Git version | every git output | recorded (`git --version`); no compared text depends on it beyond the formats fixed above |
| Sort orders | the blob lists, the tables | none needed: `git ls-tree` orders by bytes, the tables are compared as sets or by fixed files |
| Toolchain and Python lines | PR1 | none: they are pinned on purpose |

### C6. A pre-registration test in a fresh clone

The first registration's pre-run checks had been tried only in a clone of the working repository.
Before this registration, `confirmation-2/prerun.sh` is run in a **fresh clone** (a clone that
holds only the objects reachable from its refs, as a clone of the remote does), at stand-in
commits for L and R2 made locally and never pushed. Its checks are outcome-free. It must fail only
on checks that need the pushed R2 (the remote checks). The result is recorded under
[Checked before registration](#checked-before-registration-fresh-clone).

## Nothing is loosened

Compared check by check with CONFIRMATION.md's pre-run and post-run checks:

| Check in CONFIRMATION.md | Here |
| --- | --- |
| Caller's `LC_ALL` is `C` | same |
| R's parent is `dae0344`; R adds only `CONFIRMATION.md` and `confirmation/` | replaced by C2: L's and R2's parents and files, all exact; `confirmation/` unchanged since `a2b0752` (stricter: one more commit constrained) |
| Files of `confirmation/` match CONFIRMATION.md's table | same, and files of `confirmation-2/` match this file's table |
| 41 trial-code blobs, equal to `ad89026`'s; outside `T6/` equal to `ad89026` | same (the left-out paths add `CONFIRMATION-2.md` and `confirmation-2/`) |
| `check.sh` and `run.sh` SHA-256 | same |
| FX1 (abbreviated `index` lines) | FX1′ (full blob ids): stricter |
| FX2, FX3, the F1 text check | same |
| Pinned commits present; E′'s parent is E | same, and `a2b0752` present |
| Toolchain, Python, `LEAN_NUM_THREADS=1` | same |
| Clean start, worktree list | same (worktree list read in porcelain format) |
| Remote research branch answers with E′ and R as ancestors | same with R2 |
| PR2: the library's syntax list, no syntax in trial files, the gate | same |
| PR3: 1000 MB, 4 GiB, no other Lean build | same, and `/` measured too |
| — | new: E1 to E6 (stricter) |
| `postrun.sh`: F holds only with all six `F PASS` lines; re-run rule; 500 MB stop | same |

The verdict, the decision rule, F, every row and every criterion of PREREGISTRATION.md are read
from CONFIRMATION.md unchanged.

## Registration procedure

As in CONFIRMATION.md, "Registration procedure", with these readings:

1. Commit L (C2), then R2 with this file's Status changed to "REGISTERED" and nothing else
   edited. **R2's commit SHA is the registration.** Push both to the research branch before the
   run.
2. In a **fresh clone** of the remote at R2: `git config core.abbrev 7`; then, from `T6/`, in a
   shell with no `GIT_` variable set,
   `LC_ALL=C confirmation-2/prerun.sh`; if it prints `PRERUN: PASS`, `LC_ALL=C ./run.sh` once, at
   once, from the same shell.
3. After the run: `LC_ALL=C confirmation-2/postrun.sh`, then the report
   `results/CONFIRMATION-2-RUN.md`, committed with the log and the copies that `postrun.sh` makes,
   in one commit whose parent is R2 and which changes only `T6/results/`.

## Checked before registration (fresh clone)

On 2026-12-22, in a clone made with `git clone --no-local` of the working repository (17425
objects packed, 18 loose after the two local commits: the state in which the first registration
lapsed), at `a2b0752` with two local commits that were never pushed: a stand-in for L (this
registration's `results/CONFIRMATION-1-LAPSED.md` and amended `CONFIRMATION.md`) and a stand-in
for R2 (this file and `confirmation-2/` as they then stood, with the record of an earlier attempt
in place of the record below). `core.abbrev` was set to 7 and no `GIT_` variable was set. The
clone's `origin` is the working repository, which holds no branch of the research branch's name.

| Attempt | Result | Failing checks |
| --- | --- | --- |
| as registered (E1 to E6 met) | `PRERUN: FAIL (2)`, 46 PASS | the two remote checks only: "the remote research branch answers, with E′ as an ancestor" and "R2 is on the remote research branch" |
| control: `GIT_` variables left set | `PRERUN: FAIL (3)` | E5 and the two remote checks |
| control, earlier script without E5 and E6: `core.abbrev` not set | `PRERUN: FAIL (4)` | E1; E2 (the blob ids abbreviated to 8 characters, as in the lapse); the two remote checks |

The two remote checks need the pushed R2 and cannot pass before registration. Every other check
passed, FX1′ among them, and the parse-only gate (exit 0). The output of the first attempt is
`confirmation-2/fresh-clone-prerun.txt` (redacted as the script redacts). The controls show that
E1, E2 and E5 stop before the run. `run.sh` and `postrun.sh` were not run.

## Amendments

(none)
