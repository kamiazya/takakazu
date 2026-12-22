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
