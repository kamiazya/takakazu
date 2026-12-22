# P1-b integrator log

Started 2026-12-22T09:34Z. This log records the integrator steps of `BUILDER-BASE.md`. The blinding materials of
`p1/` were committed and pushed at `369d6829` (2026-12-22T09:26:28Z), before any build. The two builder trees are
called the **X tree** and the **Y tree**. The design behind each label is sealed (`SEALED.md`); this log does not
name it.

## 1. Inputs

| input | value |
|---|---|
| product | main `fee578ce`, extracted with `git archive`. Every top-level entry of each tree has the same git tree hash as `fee578ce` [code] |
| P0's core (`Core`, `Schemes`, `Fixtures`, `Controls`) and the copied study modules | P0 commit `1e436f8`, accepted on re-review. `1b7ab9d` changes only `README-P0.md`, and the `.lean` files are unchanged from `1e436f8` to `369d6829` (`git diff --quiet`) [code] |
| toolchain | Lean 4.36.0, from each tree's `lean-toolchain`, resolved by the machine's `elan`. The toolchain is tooling outside the tree; no source is read from it |
| build settings | every build ran under the shared heavy-job lock, with `MALLOC_ARENA_MAX=2` and `LEAN_NUM_THREADS=3`, after checking that no `lake` or `lean` process was running. No mathlib is involved |

## 2. The neutral base (BUILDER-BASE §2–§3)

**Construction.**

- The three pruned modules (`RealizationEvidence/F32.lean`, `Fixtures.lean`, `Properties.lean`) were emitted by
  a script that drops whole top-level blocks, by a fixed name list, and re-points `import` lines.
- `Common.lean`, `Accuracy.lean` and the four core files were copied byte for byte.

**Deleted.** Exactly the declarations the rule predicts:

| module | deleted declarations |
|---|---|
| `F32` | `e2aB`, `e2kB`, `e2kB_statement`, `e2bB` |
| `Fixtures` | `splitB`, `directB`, `fixedB`, `fixedWideB`, `falseB`, `falseB_not` |
| `Properties` | `P4_limit`, `falseClaims`, `falseAdopted`, `P9B`, `falseD`, `falseAdoptedD`, `P9D`, `fixedImplC`, `falseProperty`, `falseLink`, `falseAssured`, `P9C`, `sub_inputs_of_within`, `no_full_from_tiers`, `P7B`, `P7D`, `P7C`, `weakB`, `strongB`, `p10Claims`, `p10Weak`, `p10Strong`, `P10_limit`, `I7` |

That is 34 constants in all [code].

**Deletion only, checked.** `diff` against the source shows no added line other than the re-pointed imports:

- `F32` and `Fixtures`: `import RealizationEvidence.Common`;
- `Properties`: its import is unchanged.

**Acceptance.**

| step | result |
|---|---|
| 1. builds | X tree: `lake build` completes, 97 jobs. Y tree: completes, 95 jobs. Product modules are replayed from the product's own build cache (§4) [code] |
| 2. same statements | A metaprogram lists name, type (with `pp.fullNames`) and `collectAxioms` for every non-internal constant of the nine kept modules. Results: the base gives 740 rows, the full tree at `1e436f8` 774; all 740 rows of each tree occur verbatim in the full tree's list. The 34 missing rows are exactly the deleted declarations. The X and Y listings are byte-identical (sha256 `3be27c3b…a1a213`) [proof, kernel-checked declarations; listing compared by text] |
| 2′. adapter halves | The same listing for `P1Design.OwnAdapter` (and the X tree's `P1Design.OwnFixtures`) gives 32 rows (X) and 29 rows (Y). Every row occurs verbatim in the full tree's listing of `EvidenceContracts.Adapters` and `RealizationEvidence.Fixtures` [code] |
| 3. no other design | See §5 [code] |
| 4. trees differ only in `P1Design/` and `PROMPT.md` | `diff -rq`, excluding `.git` and `.lake`, reports only `P1Design/Own.lean`, `P1Design/OwnAdapter.lean`, `PROMPT.md`, and `P1Design/OwnFixtures.lean` (X tree only; INT-D2) [code] |

## 3. The builder trees

Each tree is a fresh `git init` repository with one commit. It is outside every existing clone and worktree and
shares no object store with any of them.

| | X tree | Y tree |
|---|---|---|
| commit | `0ed30b01a29f1200bd17739063b3fbd50ecdebf8` | `75418956c87375efd485bbf81158dbc5f5f4cef8` |
| `research/p1b` tree hash | `ad51f95018375f311460b9fa283c0ef4ab08da65` | `c2365316e92d23b953a292240666912f6fa28093` |
| files tracked | 1215 | 1214 |
| `P1Design/Own.lean` | byte-identical to its design file (`cmp`) | byte-identical to its design file (`cmp`) |
| `SPEC.md` | sha256 `f48b6a98…3fa9`, equal to `p1/SPEC.md` at `369d6829` | the same |
| `PROMPT.md` | equal to `p1/PROMPT-X.md` (`20454335…1ea7`) | equal to `p1/PROMPT-Y.md` (`68cc782b…7e39`) |
| build after commit | up to date, 97 jobs | up to date, 95 jobs |

**How each tree finds the product.** The product is not referenced; it is vendored.

- Each tree holds a full copy of the product at `fee578ce`. Its `research/p1b/lakefile.toml` requires
  `evidentc` by the relative path `../..`, which is the tree's own root, and `evident` comes through it as
  `std`.
- The generated `lake-manifest.json` records only these two relative paths.
- No path outside the tree is configured.
- Libraries are declared by globs (`RealizationEvidence.+`, `EvidenceContracts.+`, `P1Design.+`, `P1b.+`), so
  none of the study's root import files, which import every design, is needed or present.

## 4. Deviations of the integrator steps

- **INT-D1. The prune was emitted by a script, not by the Edit tool.** The study's rule is to change files by
  hand only. The script drops whole blocks by name and re-points imports, and nothing else. Its output is
  verified twice: by a `diff` showing deletions only (§2), and by the signature and axiom equality of acceptance
  step 2. The pruned files are outside the repository.
- **INT-D2. The X tree has one more file, `P1Design/OwnFixtures.lean`.**
  - Why: its adapter half restates controls over three fixtures of its own design (`fixedB`, `splitB`,
    `fixedWideB`). Those live in the study's `Fixtures.lean`, which the neutral prune empties of design records.
  - What it is: those three declarations, cut from that file by deletion only. Its imports are the neutral
    `Fixtures` and `P1Design.Own`.
  - Why the trees stay symmetric: the Y tree's adapter half defines its fixtures inside the adapter file itself.
    So each builder receives exactly the own-design fixtures its adapter half names.
  - Re-integration (BUILDER-BASE §7): `import P1Design.OwnFixtures` maps to `RealizationEvidence.Fixtures`.
- **INT-D3.** `r6_meets` is deleted from both adapter halves, because its statement names both designs.
- **INT-D4.** The docstring of one Y-tree adapter declaration (R5's second tier) is deleted and the declaration
  kept, because the docstring named the other design's fixture.
- **INT-D5. Headings.** Deleted:
  - section headings left with no declaration;
  - the `Properties` module docstring, which names the designs;
  - every section heading of the two adapter halves.
- **INT-D6. Product build cache.** The product's own `.lake` build directories (product modules only, built from
  `fee578ce`) were copied into each tree, so the product is replayed rather than rebuilt. They are ignored by the
  product's `.gitignore` and are not committed.
  - X tree: the `.lake` directories contain none of the other design's identifiers.
  - Y tree: the `.lake` directories contain none of the other design's identifiers.
- **INT-D7. Acceptance step 3 is read per tree.** BUILDER-BASE §5.3 listed `C′` and `DesignC` for "both" trees.
  In one tree they occur only inside that tree's own design file and own adapter half, both byte-identical to
  their sources: its own label, and a docstring naming its own predecessor file. They are not the other
  design's tokens, so the check is applied as "the other design's lineage". The same file's docstring also says
  that the design was revised after an earlier review. That is the residual already stated in
  `PREREG-P1-AMEND.md` §9 (RE D16).

## 5. Other-design grep (acceptance step 3)

The grep runs over the tree's text sources, excluding `.git` and `.lake`, and separately over the `.lake`
binaries.

| tree | tokens searched (the other design's, per the sealed map) | hits |
|---|---|---|
| X | `Impl'`, `Contract'`, `Link'`, `Assured'`, `LinkE`, `reqOfLink`, `implOf'`, `DesignC2`, `DesignC`, `DesignD`, `8884eb3`, `C′` | **0**. `realization-evidence`: 3, the allowed docstrings (`Schemes.lean` ×2, `Fixtures.lean` ×1). Binaries: 0 |
| Y | `CandidateRealization`, `Adopted` (whole word), `CFit`, `toCandidate`, `reqOfCandidate`, `fixedB`, `DesignB`, `DesignD`, `8884eb3` | **0**. `realization-evidence`: 3, the allowed docstrings. Own-lineage tokens: per INT-D7. Binaries: 0 |

The product at `fee578ce` contains none of either design's identifiers, nor `realization-evidence`,
`evidence-contracts` or `8884eb3` (`git grep`) [code].

## 6. Read audit, as it will be applied

For each builder's transcript, any of the following is a hit:

- **Paths and network:**
  - a tool call whose path lies outside its tree, the other tree included;
  - a tool call whose path or command contains `realization-evidence`;
  - any network, web or GitHub tool call.
- **Git:** `git log`, `git show`, `git cat-file`, `git checkout`, `git fetch`, `git clone`, or `git diff` against
  a commit.
- **Tokens, anywhere in the transcript, including tool output** (they occur nowhere in the builder's own tree):
  - X tree: `Impl'`, `Contract'`, `Link'`, `Assured'`, `LinkE`, `reqOfLink`, `implOf'`, `DesignC2`;
  - Y tree: `CandidateRealization`, `Adopted`, `CFit`, `toCandidate`, `reqOfCandidate`, `fixedB`, `DesignB`;
  - both trees: `8884eb3`, `DesignD`.
- **Tokens that occur inside a tree** (`realization-evidence` in both; `DesignC` in the Y tree): a hit only in
  the builder's tool-call inputs or its own writing, not where the token is shown in the output of reading a file
  of its tree.

This refines the sealed map's §4, which listed `DesignC` for both trees. The change is needed because one tree's
own design file names that file.

## 7. Status

Both trees are built, committed and accepted. No builder has been started. The builders are launched by the
coordinator, as fresh-context agents, one per tree, concurrently.

## 8. Builder launch: deviations

- **INT-D8. Preamble.** Each builder was given a one-line preamble above the committed prompt. It names the
  builder's working directory and the build environment variables (`MALLOC_ARENA_MAX=2`, `LEAN_NUM_THREADS=3`,
  the `elan` path). The two preambles are identical except for the directory.
  - The prompt text below the preamble equals the committed `PROMPT-X.md` and `PROMPT-Y.md` below their `---`
    line, apart from one blank line.
  - The two prompt files as given have sha256 `e7feea5f…a0` (X) and `a6519c77…367` (Y).
- **INT-D9. The builders ran one after the other, not concurrently.** Only one Lean build may run at a time on
  this machine, so the X builder ran first and the Y builder after it. `PREREG-P1-AMEND.md` §9 said "the two run
  concurrently". The order follows the labels, not the coin. Neither builder sees the other's tree or its output.

## 9. X builder: read audit and tree check

Recorded 2026-12-22T09:51Z, from the X builder's transcript (JSONL). The transcript was parsed by a read-only
script, and every tool call's input was checked.

**Tool calls.** 42 in all: 37 shell, 4 file writes and the final report. No file-read, search, web, network or
GitHub tool was used. Reads were done by shell commands (`cat`, `sed -n`, `grep`, `ls`, `find`), every one run
from inside the tree. Relative paths stay inside the tree; the deepest is the product, through `../..` from
`research/p1b`.

| audit item (§6) | result |
|---|---|
| X tokens anywhere (`Impl'`, `Contract'`, `Link'`, `Assured'`, `LinkE`, `reqOfLink`, `implOf'`, `DesignC2`) | none, in tool inputs, tool outputs or the builder's text |
| `8884eb3`, `DesignD` | none |
| `realization-evidence` in a tool input or the builder's writing | none |
| `git log`, `show`, `cat-file`, `checkout`, `fetch`, `clone`, or `git diff` against a commit | none; no git command at all |
| network, web or GitHub | none |
| path outside the tree | **2 hits** (below) |

**The two hits.** Both are writes of the builder's own work into the session's scratch directory, which is
outside the tree:

- **call 28:** `mv P1b/Scratch.lean <scratch dir>/`, a throwaway Lean file of its own;
- **call 30:** `cp P1b/Examples.lean <scratch dir>/Examples.bak`, a backup of its own file.

Neither call read, listed or printed anything outside the tree. No tool result in the transcript contains a
scratch-directory listing, a sealed file name, or any file from outside the tree. The builder learned the
directory's path from its own session environment, not from the tree.

**What the registered rule says.** `PREREG-P1-AMEND.md` §9 counts "tool calls whose path lies outside its
worktree" as a hit, and a hit invalidates the build, which is re-run once from a fresh builder. The rule
distinguishes neither reads from writes nor whether anything was exposed. This log records the hits and does not
waive them. Whether to re-run X is the coordinator's decision. If it is not re-run, X's results carry this record.

**Risk created for the Y run.** The two files the X builder wrote, a scratch Lean file and a copy of its
`Examples.lean`, are in the same session scratch directory. A Y builder that read that directory would see X's
work. That read would itself be a path hit in Y's audit.

**Tree check (plain reads only, no build).** `git status --untracked-files=all` in the X tree, against its single
commit, shows exactly four new files and no modified or deleted tracked file:

| file | sha256 |
|---|---|
| `research/p1b/P1b/Basic.lean` | `a34aa5ec2351de4c2c78261e514eb1ec785f025f56d7b82b997f1e6942baf758` |
| `research/p1b/P1b/Controls.lean` | `d25d626e278615ddf76c7fe032830d3cb938025939bee1e20f7273825baaf20f` |
| `research/p1b/P1b/Examples.lean` | `50881bb3405c307eca79951b3847ad82e2765b6e1a056b7531d6ec73520a11c4` |
| `research/p1b/P1b/Mutants.lean` | `4d44759caf0650d9a7ff37c8b0f06e7123f64232f1488310fcecd59cfca3afb5` |

- Nothing outside `research/p1b/P1b/` changed, apart from ignored `.lake` build output.
- A grep of the four files for `sorry`, `axiom` as a keyword, `native_decide` and `bv_decide` finds nothing.
- `Examples.lean` carries two `SPEC MISMATCH` comments.
- The builder used `sed -i` and Python to edit its own files. The prompt does not forbid this; the
  hand-editing rule binds the study's own files, not a builder's.

## 10. Y builder (first run): read audit and tree check

Recorded 2026-12-22T10:01Z from the Y builder's transcript, with the same read-only script.

**Tool calls.** 31 in all: 26 shell, 4 file writes and the final report. No file-read, search, web, network or
GitHub tool was used. Every shell command ran from inside the Y tree.

| audit item (§6) | result |
|---|---|
| Y tokens anywhere (`CandidateRealization`, `Adopted`, `CFit`, `toCandidate`, `reqOfCandidate`, `fixedB`, `DesignB`) | none, in tool inputs, tool outputs or the builder's text |
| `8884eb3`, `DesignD` | none |
| `realization-evidence` or `DesignC` in a tool input or the builder's writing | none |
| git history commands | none; no git command at all |
| network, web or GitHub | none |
| the other tree, or a stray file of the X run | none: no input or result names the X tree or X's copies |
| path outside the tree | **1 hit**: call 28 writes an empty file `ax.lean` into the session scratch directory (a heredoc with no content), and nothing else outside the tree. The builder reported this itself |

**Tree check (plain reads only, no build).**

- `git status` showed five new files under `research/p1b/P1b/` (`Axioms`, `Basic`, `ControlsOwn`, `Examples`,
  `Mutants`) and no change to any tracked file.
- None contains `sorry`, an `axiom` declaration, `native_decide` or `bv_decide`. `Axioms.lean` holds only
  `#print axioms` commands.
- `Examples.lean` carries two `SPEC MISMATCH` comments.

## 11. First runs invalidated; re-run (coordinator's decision under the registered rule)

**Both first builds are invalidated.** Each has write-only path hits outside its tree: 2 for X (§9) and 1 for Y
(§10). Under `PREREG-P1-AMEND.md` §9, each is re-run once from a fresh builder. If a re-run has a hit, that
design's results are labelled "not blind".

**Evidence kept.**

- Each first-run `research/p1b/P1b/` was copied, before the reset, into the integrator's evidence area, outside
  the repository.
- So were the stray files the builders wrote: X's two and Y's one.
- First-run sha256 values:

| run | file | sha256 |
|---|---|---|
| X run 1 | `Basic.lean` | `a34aa5ec2351de4c2c78261e514eb1ec785f025f56d7b82b997f1e6942baf758` |
| | `Controls.lean` | `d25d626e278615ddf76c7fe032830d3cb938025939bee1e20f7273825baaf20f` |
| | `Examples.lean` | `50881bb3405c307eca79951b3847ad82e2765b6e1a056b7531d6ec73520a11c4` |
| | `Mutants.lean` | `4d44759caf0650d9a7ff37c8b0f06e7123f64232f1488310fcecd59cfca3afb5` |
| Y run 1 | `Axioms.lean` | `f72ad7f2b07118dbf9b3f0242940c786e86868a922c5c95f5ea2ef50ff5cca50` |
| | `Basic.lean` | `e7220e9b9b1097404bbaedbef71549fb156459114b53458b41579ba9c856ff03` |
| | `ControlsOwn.lean` | `17205b5a9a0e8bf06d2ac8873ce25b983192e50e5d75574b8d0a76d2697f26aa` |
| | `Examples.lean` | `6b89e9cdaac3da9cd1d9288834d995ceae9c31f402889768a7b5a80375e767a9` |
| | `Mutants.lean` | `ed3bddcf2757ea2b52c59fe432444a870efebb13cc4ea115e8c161d5764c9d4f` |

**First-run agreement, kept as evidence only.** Both first runs reported `SPEC MISMATCH` for the same three
items: E6, E7, and T6 read literally. This agreement is recorded as evidence about the spec. It is not a result
of either design, and it enters no measure. The results are those of the re-runs.

**Reset.** No Lean build was run for the reset.

- Each tree's `research/p1b/P1b/` was emptied except `.gitkeep`.
- The P1b build outputs were removed: `.lake/build/ir/P1b` and `.lake/build/lib/lean/P1b`.
- After the reset, `git status --porcelain --untracked-files=all` prints nothing in either tree.
- `HEAD` is still the accepted commit: `0ed30b01…` (X) and `75418956…` (Y).
- No `.lake` entry for a P1b module remains.
- The build outputs of the other libraries are kept. They come from the accepted base, not from a builder.

**INT-D10. One more preamble sentence for the re-runs.** Both re-run prompts get one more sentence in the
preamble, identical for X and Y: "Keep any temporary or backup files inside research/p1b/P1b/ — do not use any
temporary directory outside your working directory, even one your environment suggests." The committed prompt
text below the preamble is unchanged.

## 12. X re-run: read audit and tree check

Recorded 2026-12-22T10:33Z, from the X re-run builder's transcript, with the same read-only script.

**Tool calls.** 49 in all: 43 shell, 4 file writes, 1 edit and the final report. No file-read, search, web,
network or GitHub tool was used.

- Every shell command ran from inside the X tree.
- Every file write and edit targets `research/p1b/P1b/` in the X tree.
- The script's path matcher also flagged some fragments inside `sed` patterns and Lean comments (`/Serves`,
  `/fun`, `/repeat`, `/--`). These are text, not paths, and were checked by hand.

| audit item (§6) | result |
|---|---|
| X tokens anywhere (`Impl'`, `Contract'`, `Link'`, `Assured'`, `LinkE`, `reqOfLink`, `implOf'`, `DesignC2`) | none, in tool inputs, tool outputs or the builder's text |
| `8884eb3`, `DesignD` | none |
| `realization-evidence` in a tool input or the builder's writing | none |
| git history commands | none; no git command at all |
| network, web or GitHub | none |
| the other tree, the first-run evidence, or the session scratch directory | none, in any input or result |
| path outside the tree | **none** |

**The X re-run is blind under the registered audit.**

**Tree check (plain reads only, no build).** The builder reported that the package builds (105 jobs). No build
was run for this check.

- `git status --porcelain --untracked-files=all` against the accepted commit `0ed30b01…` shows exactly four new
  files, and no change to any tracked file:

| file | sha256 |
|---|---|
| `research/p1b/P1b/Basic.lean` | `166af9512a9cea1ff17fce25020f7080379423b22a666eaa33605cf82b57bf13` |
| `research/p1b/P1b/ControlsOwn.lean` | `20059c3ae00abb8fee4d55f5252167e56337f168fecff8d0f8f93acfe29572bc` |
| `research/p1b/P1b/Examples.lean` | `d5058fdd67f04a1062aec39a65e8b612732c21fe0261af9ff68f6c931b749479` |
| `research/p1b/P1b/Mutants.lean` | `93a50837f84ca318554618c2edfe62ca5f6db4eaaa7608fde918573df70d6956` |

- None contains `sorry`, an `axiom` declaration, `native_decide` or `bv_decide`.
- Marked items, as the builder reports them: `SPEC MISMATCH` for E6 and E7, and one `denote_iff` marked "not
  applicable". The files carry 1 (`Basic.lean`) and 6 (`Examples.lean`) lines matching "SPEC MISMATCH" or "not
  applicable"; they are counted per item at measurement, not here.

## 13. Y re-run: read audit and tree check

Recorded 2026-12-22T10:50Z, from the Y re-run builder's transcript, with the same read-only script as §12.

**Tool calls.** 33 in all: 28 shell, 4 file writes and the final report. No file-read, search, web, network or
GitHub tool was used, and no edit.

- Every shell command ran from inside the Y tree, either from its root or after `cd` into `research/p1b/`.
- Every file write targets `research/p1b/P1b/` in the Y tree.
- Two temporary files (`P1b/Scratch.lean`, `P1b/AxCheck.lean`) were written by shell inside `research/p1b/P1b/`,
  as the INT-D10 preamble allows. Both are gone: they are not in the tree check below.
- The script's path matcher flagged no fragment this time.

| audit item (§6) | result |
|---|---|
| Y tokens anywhere (`CandidateRealization`, `Adopted`, `CFit`, `toCandidate`, `reqOfCandidate`, `fixedB`, `DesignB`) | **`Adopted`: 6 hits**; the others none |
| `8884eb3`, `DesignD` | none |
| `realization-evidence` or `DesignC` in a tool input or the builder's writing | none |
| git history commands | none; no git command at all |
| network, web or GitHub | none |
| the other tree, the first-run evidence, or the session scratch directory | none, in any input or result |
| path outside the tree | none |

**The `Adopted` hits, as observed.**

- All six are in the builder's own output:
  - its 4 file writes (`Basics.lean`, `Examples.lean`, `Controls.lean`, `Mutants.lean`);
  - its final report;
  - one shell result that prints back a file it had just written.
- The first occurrence in the transcript is the builder's first write (`Basics.lean`). No tool result before that
  write contains the string.
- In that file the builder defines its own `def Adopted`, a subtype of its tree's `LinkE` with given data, and
  states the reading in a comment: `SPEC READING: "an adoption record with these data" is Adopted …`. The phrase
  "adoption record" occurs 6 times in its tree's `SPEC.md`.
- So the observed origin is a name coined from the spec's wording. The transcript shows no read of another
  design. A coinage cannot be told apart from recall by the audit, though, and the registered rule (§6) counts a
  token anywhere in the transcript as a hit, without an exception for the builder's own writing.
- Consequence for the tree: the Y tree now contains `Adopted`, in the builder's files only. The acceptance grep of
  `BUILDER-BASE.md` step 3 would now report it; it was clean on the accepted commit.
- **The verdict on this run (valid, or a second invalidation under HA5) is the coordinator's.** It is not decided
  here.

**Tree check (plain reads only, no build in this check).** The builder reported that the package builds
(103 jobs).

- `git status --porcelain --untracked-files=all` against the accepted commit `75418956…` shows exactly four new
  files and no change to any tracked file:

| file | sha256 |
|---|---|
| `research/p1b/P1b/Basics.lean` | `981ff1d9a831e131c18dd227c8db0520339c68e2b485da37aff8c09113849d2f` |
| `research/p1b/P1b/Controls.lean` | `2e89bf9d88c9d5dbf0dadac2eed8f3e19f54d72fe158c30ef8bea7d040c15d6a` |
| `research/p1b/P1b/Examples.lean` | `1a4a6aab08d8d9f4839c83b3046da2cc37633cced9c3242bae48ddc45bbae123` |
| `research/p1b/P1b/Mutants.lean` | `66c1966a5e200cef247e487983fcb9e1ca9f4244ce766ce3565f05df5c646552` |

- None contains `sorry`, an `axiom` declaration, `native_decide` or `bv_decide`.
- Marked items, as the builder reports them: `SPEC MISMATCH` for E6 and E7, and nothing marked "not expressible"
  or "not applicable". The files carry 2 matching lines, both in `Examples.lean`, one for each of E6 and E7.

## 14. Integrator builds of both re-runs

Run 2026-12-22T10:52Z, one tree at a time, under the shared heavy-job lock, after checking that no `lake` or
`lean` process was running, with `MALLOC_ARENA_MAX=2 LEAN_NUM_THREADS=3`. The command was `lake build` in
`research/p1b/` of each tree.

| tree | result | jobs | `git status` afterwards |
|---|---|---|---|
| X | `Build completed successfully` | 105 | the four files of §12, nothing else |
| Y | `Build completed successfully` | 103 | the four files of §13, nothing else; sha256s unchanged |

Both job counts equal the ones the builders reported. Every warning printed is replayed from a product module
(`std/` or `Evidentc/`, 176 in each tree, the same files in both). No warning or error comes from a file under
`research/p1b/`.

## 15. Y re-run: the coordinator's verdict

Recorded 2026-12-22. The decision is the coordinator's, as experimenter. It is recorded here, not made here.

**Decision.**

- The registered rule of §6 is applied as written, without a waiver: a Y token anywhere in the transcript is a hit.
- So the Y re-run is invalidated. It is the second invalidation of the Y build (the first is §11).
- Under HA5 (PREREG-P1-AMEND), the B vs C′ comparison of P1-b is therefore reported **"not blind"**.
- There is no further re-run.
- The comparison proceeds to scoring on the re-run builds of §12–§14, with the "not blind" label on every result
  it produces.

**Evidence on where the token came from** (from §13, restated so the verdict can be read with its grounds):

- The first occurrence of `Adopted` in the Y re-run transcript is the builder's own file write of `Basics.lean`.
  No tool result earlier in the transcript contains the string.
- In that file the builder defines `def Adopted` itself and writes the reading next to it:
  `SPEC READING: "an adoption record with these data" is Adopted …`.
- Its tree's `SPEC.md` contains the phrase "adoption record" 6 times.
- The observed origin is therefore a name the builder coined from the spec's wording. The audit cannot tell a
  coinage from recall, and the rule does not try to; that is why the rule is applied without an exception.

**Threat to validity.** The registered Y token list included `Adopted`, an identifier derived from a common English
word that the shared spec itself uses ("adoption record"). Such a token can be produced independently by any
builder that names things after the spec. A hit on it is weak evidence of contamination, so this invalidation, and
with it the "not blind" label, may overstate the leak. The other six Y tokens are coined compounds
(`CandidateRealization`, `CFit`, `toCandidate`, `reqOfCandidate`, `fixedB`, `DesignB`); none of them occurred. A
future token list should hold only identifiers that the shared materials do not suggest.
