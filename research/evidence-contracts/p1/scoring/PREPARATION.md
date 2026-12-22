# P1-b blinded inputs: reviewer packets and counting inputs

Prepared 2026-12-22. This file is for the integrator. It names which tree each label came from, so it must not
go to a reviewer or a counter. Labels are [code] (file reading) or [exh] (an exhaustive grep or token diff over
the listed files). Nothing was built, run or evaluated. Sources were read only and copied with `cp`. Every edit
was made with the Edit or Write tool. `RENAMING.md` was read and not modified: its sha256 is
`f3c949f01ce51168d8edec148f303fc54e5794ad94020e438a1a76f9ae8e7d7c` before and after. `QUESTIONS-KEY.md` was
not opened.

**Label assignment.** X is tree `<tree X>`, Y is tree `<tree Y>`. This matches the sealed coin
(107, odd, so X = design B and Y = design C′). The builders' own headers also say "design X" and "design Y".

## 1. Files

### Reviewer packets (QUESTIONS.md: common core, the design's records, its adapter, worked examples E1–E12)

| file | sha256 | source |
|---|---|---|
| `packet-X/EvidenceContracts/Core.lean` | `30d7b9d6104fb7df485be92dcb4e6472a788d197afc3b100dcbdd613424658de` | tree X core, unchanged |
| `packet-X/EvidenceContracts/Schemes.lean` | `23a80893d876f67151b68a7ddfed5ff208825f8314829a4e81ac20c9ece680e5` | tree X core, path renamed |
| `packet-X/EvidenceContracts/Fixtures.lean` | `8be50b8a0c9d8811257d83409aacf5251be4e17873b5a734a4083f15fd682be5` | tree X core, path renamed |
| `packet-X/EvidenceContracts/Controls.lean` | `c1ffed7c3dae6630d50e8b79759eef2a172b5e2614e76aa19535a7b31ae4e5c3` | tree X core, unchanged |
| `packet-X/P1Design/X.lean` | `6494154fd49061325eaa177bc757ed42a1e94c628ece8ef0c74c438b626c4fab` | tree X `P1Design/Own.lean` |
| `packet-X/P1Design/XAdapter.lean` | `d7cdb7af271413c031fea3bcd6c147c5e170ff4653ae04e6704474edfe5af17a` | tree X `P1Design/OwnAdapter.lean` |
| `packet-X/P1Design/XFixtures.lean` | `e903d3afc35161e070d068042460462d3a6fe05e6b52d2b5df43433c11369e6a` | tree X `P1Design/OwnFixtures.lean` |
| `packet-X/P1b/Basic.lean` | `bba27b62b86c85747adb27ac5e166f3bd7f13167dd948d4b53853c11c2a21e4d` | tree X `P1b/Basic.lean` |
| `packet-X/P1b/Examples.lean` | `6351a1d5549187651283896cee7f6063dd692e3b177582c273e05de86af5d85c` | tree X `P1b/Examples.lean` |
| `packet-Y/EvidenceContracts/Core.lean` | `30d7b9d6104fb7df485be92dcb4e6472a788d197afc3b100dcbdd613424658de` | tree Y core, unchanged |
| `packet-Y/EvidenceContracts/Schemes.lean` | `23a80893d876f67151b68a7ddfed5ff208825f8314829a4e81ac20c9ece680e5` | tree Y core, path renamed |
| `packet-Y/EvidenceContracts/Fixtures.lean` | `8be50b8a0c9d8811257d83409aacf5251be4e17873b5a734a4083f15fd682be5` | tree Y core, path renamed |
| `packet-Y/EvidenceContracts/Controls.lean` | `c1ffed7c3dae6630d50e8b79759eef2a172b5e2614e76aa19535a7b31ae4e5c3` | tree Y core, unchanged |
| `packet-Y/P1Design/Y.lean` | `35671c526a3dcd13a4e402f5061bfed4d01860e1129d942402d2f68dc73955fd` | tree Y `P1Design/Own.lean` |
| `packet-Y/P1Design/YAdapter.lean` | `134892b2ffab90539883312e9740f38dc66701de6583abba1912449b07877535` | tree Y `P1Design/OwnAdapter.lean` |
| `packet-Y/P1b/Basics.lean` | `79ec161a075aca5f515fd208e69136d90853929200df11f90c3899803cbebb3f` | tree Y `P1b/Basics.lean` |
| `packet-Y/P1b/Examples.lean` | `8cb306190572041203c549b7c1770cc76701a2f9cf80709bbeec4f487ccb94ee` | tree Y `P1b/Examples.lean` |

The two trees' `EvidenceContracts/` directories are byte-identical (`diff -r`), so the two packets' core files
are identical after renaming.

### Counting inputs

| file | sha256 | content |
|---|---|---|
| `count-X/Examples.lean` | `c0a19d275027e37b028ca604cc903d527eac49befcd5e099cf25424a32480a3d` | `packet-X/P1b/Examples.lean` plus 38 comment-only marker lines (§3) |
| `count-X/Basic.lean` | `bba27b62b86c85747adb27ac5e166f3bd7f13167dd948d4b53853c11c2a21e4d` | = `packet-X/P1b/Basic.lean`, for reference, unmarked |
| `count-X/CLASSIFICATION-X.md` | `c031cff2b9402c3a962d65e8e18d33f36ef9700d4ad089cdc2a032898fbee455` | COUNTING §2 classes, design B's §3 rows and the shared rows, renamed |
| `count-Y/Examples.lean` | `e5d68924f47db7506922d5456c1b57884df66f96bb5a2daa3042a1120f884b99` | `packet-Y/P1b/Examples.lean` plus 32 comment-only marker lines (§3) |
| `count-Y/Basics.lean` | `79ec161a075aca5f515fd208e69136d90853929200df11f90c3899803cbebb3f` | = `packet-Y/P1b/Basics.lean`, for reference, unmarked |
| `count-Y/CLASSIFICATION-Y.md` | `c5fbc36fedb8bd3ffde9c9ea460e6d179114456ccb7144a7c1fea68feed5c651` | COUNTING §2 classes, design C′'s §3 rows and the shared rows, renamed |

`diff packet-<d>/P1b/Examples.lean count-<d>/Examples.lean` shows only added lines, and each added line is
`-- section E<k>` or `-- end E<k>` [exh].

The source hashes, so the copies can be traced back: tree X `Own.lean` `b8c1fd42…3acea`, `OwnAdapter.lean`
`1969ee9f…d729`, `OwnFixtures.lean` `a9c2b20a…33ef`, `Basic.lean` `166af951…bf13`, `Examples.lean`
`d5058fdd…9749`; tree Y `Own.lean` `f165e35d…b15b`, `OwnAdapter.lean` `a1f80e11…dbda`, `Basics.lean`
`981ff1d9…d2f`, `Examples.lean` `1a4a6aab…e123`; core `Schemes.lean` `8425a6f8…6933`, `Fixtures.lean`
`2a9ae144…49f1` (full values: `sha256sum` on the source paths).

## 2. Renamings applied

The list below comes from a token-level alignment of each source file against its renamed copy. The script is
`<scratch>/scripts/tokdiff.py`, which reads
the files and writes only to stdout. Every changed token is listed below. No other token changed [exh].

**Core (both packets).** In `Fixtures.lean` (1) and `Schemes.lean` (2), `` `research/realization-evidence/` ``
→ `an earlier study`. `Core.lean` and `Controls.lean` are unchanged.

**X (B map).**

| source | target | where (count) |
|---|---|---|
| `CandidateRealization` (incl. `.Statement`, `.ask`, `.withProof`, `.denote_iff`) | `RecX1` (`.StmtX`, `.ask`, `.withProofX`, `.denote_iff`) | X 14, XAdapter 3, XFixtures 3, Basic 10, Examples 8 |
| `AdoptedE` | `RecX3` | XAdapter 5, Basic 18, Examples 1 |
| `Adopted` | `RecX2` | X 14, Basic 2 |
| `CFit` | `FitX` | X 3, XAdapter 1, Basic 9, Examples 4 |
| `toCandidate` / `toCandidate_statement` | `mkX1` / `mkX1_statement` | X 4+1, XFixtures 2, Basic 3+2, Examples 3 |
| `reqOfCandidate` | `reqX` | XAdapter 6, Basic 20, Examples 4 |
| `toSub` / `ofSub` / `ofSub_toSub` / `toSub_ofSub` | `subX` / `ofSubX` / `ofSubX_subX` / `subX_ofSubX` | X, Basic, Examples |
| `withProof` | `withProofX` | X 3, Basic 2 |
| `Statement` | `StmtX` | X 9, Basic 1 |
| `fit_iff` | `fitX_iff` | X 1, Basic 1 (`T2_fit_iff` is a different identifier and is kept) |
| `mixedB` | `mixedX` | XAdapter 2, Examples 1 |
| `K1_B`, `K5b_B`, `K6_B`, `KSUP_B` | `K1_X`, `K5b_X`, `K6_X`, `KSUP_X` | XAdapter, Examples |
| `fixedB`, `splitB`, `fixedWideB`, `r6Adopted`, `t2Adopted` | `fixedX`, `splitX`, `fixedWideX`, `r6RecX`, `t2RecX` | XAdapter, XFixtures, Examples |
| builder fixtures ending in `B`: `directB`, `fixedT3B`, `fixedW1B`, `fixedFlipB`, `e8B` | `directX`, `fixedT3X`, `fixedW1X`, `fixedFlipX`, `e8X` | Examples (rule: "identifiers ending in B that name a fixture") |
| module `P1Design.Own`, `P1Design.OwnAdapter`, `P1Design.OwnFixtures`; `Own.lean`, `OwnAdapter.lean` in comments | `P1Design.X`, `P1Design.XAdapter`, `P1Design.XFixtures`; `X.lean`, `XAdapter.lean` | imports, Basic comments |
| comment words `candidate(s)`, `Candidates`, `candidate's` | `record(s)`, `Records`, `record's` | X 12, XAdapter 1, Basic 15, Examples 6 |
| comment `Design B`, `of B`, `on B.` | `Design X`, `of X`, `on X.` | X 1, XAdapter 3 |

**Y (C′ map).**

| source | target | where (count) |
|---|---|---|
| `Impl'` | `RecY1` | Y 7, YAdapter 6, Basics 9, Examples 9 |
| `Contract'` (incl. `.Holds`, `.denote_iff`) | `RecY2` | Y 6, Basics 4 |
| `Link'` (incl. `.ask`, `.evidence`, `.meets_of_proven`) | `RecY3` | Y 10, Basics 2 |
| `Assured'` (incl. `.adopts_link` → `.adoptsY`) | `RecY4` | Y 4, Basics 1 |
| `LinkE` (incl. `.meets_of_proven`, `.denote_iff`) | `RecY5` | YAdapter 5, Basics 13, Examples 18 |
| `reqOfLink` | `reqY` | YAdapter 6, Basics 15, Examples 3 |
| `implOf'` | `mkY1` | Y 3, Basics 3, Examples 6 |
| `contractOf` / `contractOf_holds` | `mkY2` / `mkY2_holds` | Y, Basics, Examples |
| `realizationOf` / `realizationOf_implOf'` | `ofY` / `ofY_mkY1` | Y, Basics, Examples |
| `implFixedC`, `implSplitC`, `implMixedC` | `implFixedY`, `implSplitY`, `implMixedY` | YAdapter |
| `K1_C'`, `K5b_C'`, `K6_C'`, `KSUP_C'` | `K1_Y`, `K5b_Y`, `K6_Y`, `KSUP_Y` | YAdapter |
| `r6Link`, `t2Link` | `r6RecY`, `t2RecY` | YAdapter |
| builder names containing `Link`: `e1Link`, `e2Link`, `e4Link`, `e6Link`, `e7Link`, `e8Link`, `e10Link`, `e11Link`, `e12Link` | `e1RecY` … `e12RecY` | Examples (token `Link` → `RecY`, as `r6Link` → `r6RecY`) |
| builder type `Adopted` (incl. `.denote_iff`) | `Adoption` | Basics 13, Examples 48 (judgement J1) |
| module `P1Design.Own`, `P1Design.OwnAdapter`; `Own.lean`, `OwnAdapter.lean` in comments | `P1Design.Y`, `P1Design.YAdapter`; `Y.lean`, `YAdapter.lean` | imports, Basics comments |
| comment `C′`, `C′'s` | `Y`, `Y's` | Y 3, YAdapter 3, Basics 3, Examples 1 |
| comment `link`, `links` (nouns for the record) | `record`, `records` | Y 5 |
| Y.lean header: `design C`, `Design C`, `` `DesignC.lean` ``, `` `C_unbound` `` | `Y`, `Design Y`, `an earlier study`, `an earlier study` | Y 1 each (judgement J2) |

Structure field names are not renamed, as the map says. `RecY4.links` therefore keeps its field `links`.

## 3. Section markers (counting inputs)

The builders' files already contain Lean `section E<k>` / `end E<k>` blocks. I added comment markers next to
them. I also added markers around the shared declarations above E1, which lie outside every Lean section.
Rule: a shared declaration is put in the lowest-numbered example that refers to it by name (found by grep inside
the builder's own sections). Each later example then reads it as a reference to an earlier example's
declaration (`C1`), so no value is counted twice. A marker pair wraps the declaration's docstring and its last
line. An example can therefore have more than one marked range. The `mem_tac` macro (X) sits outside every
range, because it is a tactic and writes no values.

**count-X/Examples.lean** (line numbers in the marked file):

| marker lines | wraps | why |
|---|---|---|
| 31–34 E5 | `directX` | used in E5 and E12; E5 is first |
| 36–40 E3 | `fixedT3X` | used only in E3 |
| 42–46 E6 | `fixedW1X` | used only in E6 |
| 48–59 E3 | `needT3`, `boundsT3` | used only in E3 |
| 61–72 E6 | `needW1`, `boundsW1` | used only in E6 |
| 74–85 E11 | `needFullW2`, `boundsFullW2` | used only in E11 |
| 87–98 E12 | `needDirect`, `boundsDirect` | used only in E12 |
| 102/116 E1, 125/167 E2, 171/200 E3, 210/245 E4, 249/293 E5, 309/336 E6, 351/394 E7, 401/436 E8, 440/449 E9, 462/508 E10, 517/533 E11, 537/566 E12 | the builder's Lean `section E<k>` … `end E<k>` | `-- section` directly before `section`, `-- end` directly after `end` |

**count-Y/Examples.lean**:

| marker lines | wraps | why |
|---|---|---|
| 21–23 E1 | `implSplit` | used in E1, E5, E8 and E11; E1 is first |
| 24–26 E3 | `implFixed` | used in E3 and E5–E11; E3 is first |
| 27–29 E5 | `implDirect` | used in E5, E8 and E12; E5 is first |
| 31–39 E6 | `level_le_of_eServes` (a lemma with no record or ask values) | used only in E6 |
| 43/61 E1, 65/116 E2, 118/157 E4, 161/192 E3, 196/255 E5, 259/313 E6, 317/381 E7, 385/441 E8, 445/466 E9, 470/503 E10, 507/533 E11, 537/567 E12 | the builder's Lean sections (in file order E1, E2, E4, E3, E5, …) | as above |

The definitions in `Basic.lean` / `Basics.lean` (X: `Adoption`, `admitted`, `refused`, `claimOfG`, `runG`; Y:
`Adoption`, `adopted`, `refused`, `wordNeed`, `wordBounds`, `intervalsSub_length`) are general helpers, not
example data, so they are unmarked. X's `fixedX`, `splitX` and `fixedWideX` live in the design-provided
`XFixtures.lean`, so they are outside the counting input.

## 4. Mechanical cross-check (COUNTING §4), on the renamed and marked copies

The committed awk range `/^section E[0-9]+/,/^end E[0-9]+/` is adapted to the comment markers as
`/^-- section E[0-9]+$/,/^-- end E[0-9]+$/`. The grep is unchanged:

```sh
awk '/^-- section E[0-9]+$/,/^-- end E[0-9]+$/' count-<d>/Examples.lean | grep -cE '^\s+[A-Za-z_][A-Za-z0-9_'\'']* :='
```

| design | adapted (markers) | committed awk unchanged (Lean sections only) | per example E1…E12 (adapted) |
|---|---|---|---|
| X | **40** | 16 | 0, 7, 6, 0, 0, 6, 0, 0, 0, 8, 6, 7 |
| Y | **93** | 93 | 5, 8, 10, 6, 20, 5, 17, 5, 0, 7, 5, 5 |

The difference for X is the 24 `where` field lines of the shared needs and bounds above E1, which only the
preamble markers bring in. This count is crude and is reported only. X passes its adoption data as positional
arguments of `Adoption …`, so this grep does not see them, while Y writes `RecY5 … where` blocks. The grep
therefore under-counts X's written values more than Y's. The gap check against the counters' totals will
probably flag it as a threat to validity.

## 5. Residual check (RENAMING.md §3)

I grepped every packet and counting input for every source token of §2 (B and C′ maps, including the patterns
`_B`, `…B` fixtures, `_C'` and `Link`), plus `DesignB`, `DesignC`, `DesignD`, `8884eb3`, `realization-evidence`
and `P1Design.Own` [exh].

- **Source tokens of the map: 0 hits** in `packet-X`, `packet-Y`, `count-X` and `count-Y`.
- **Neither packet names the other design's targets:** `packet-X` has no `RecY…`, `mkY…`, `reqY` or `ofY`, and
  `packet-Y` has no `RecX…`, `mkX…`, `reqX`, `FitX` or `StmtX`. A standalone `B`, `C′`, `C'` or `C2` appears in
  no design or P1b file. The `C2` hits in the classification files are the class name.
- **Allowed hits (P0 id-scheme labels):** `B`, `B-prev`, `B-full`, `B-full′`, `C`, `C's` and `scheme C` in the
  core's `Schemes.lean` and `Controls.lean` (19 standalone `B`/`C` words, the same count as in the source). Also
  `scheme C` in Y `Examples.lean:266`, and the core controls `K1_C`, `R5_C`, `R6_C`, `KREF3_C_distinct` and
  similar in both designs. The core names `eServesB`, `productB` and `admitB` end in `B` but are core
  functions, not fixtures.
- **Hits left as they are (judgement J3):** `"(previous study's record)"` in `Controls.lean:369`, both packets.
  It is a string literal, the evidence text `ev` of a core fixture, and not a comment or docstring. It is
  identical in both packets and names no design.
- **Field name:** `links`, in Y.lean lines 66, 67 and 71.
- **Result: PASS.** The source tokens are at 0. The remaining hits are all the allowed scheme labels, the field
  name, and the one string literal of J3.

**Build sanity, by grep only (not compiled).**

- Every renamed identifier keeps a consistent use count, by the token alignment above.
- No renamed target collides with a declaration in the builder trees or in the product (`Evidentc/`, `std/`),
  by grep.
- Imports point at the renamed modules: `P1Design.X`, `P1Design.XAdapter` and `P1Design.XFixtures` for X;
  `P1Design.Y` and `P1Design.YAdapter` for Y.
- Building would need files saved under those module names in a builder tree. The packets are not
  self-contained: `Core`, `Schemes`, `XFixtures`, `X.lean`, `Y.lean` and `Examples` import
  `RealizationEvidence.*` and the product, as QUESTIONS.md's file list implies.
- "The renamed packet must still build" is therefore **unchecked**.

## 6. Judgement calls

- **J1. Y's builder introduced a type named `Adopted`.** That is the exact token of design B's map (`Adopted` →
  `RecX2`), so the residual check requires it to go. The B substitution (`RecX`) would put X's label into Y's
  packet, and the C′ map has no entry for it. I renamed it `Adoption`, the name X's builder chose for the same
  concept, a subtype of the adapter record with its data pinned. The name stays readable, so clarity is not
  lowered for Y alone. **Flag for the read audit (PREREG-P1-AMEND §9):** `Adopted` is on Y's builder audit list
  (`RENAMING.md` §4). The identifier appears in Y's output, so a transcript search for it will hit. Whether that
  hit is a natural English word or evidence of reading design B is for the integrator to decide. I did not open
  the transcripts.
- **J2. Y.lean's header names the predecessor design.** The text reads "design C bound to …", "Design C as
  first built (`DesignC.lean`)" and "(`C_unbound`, `Properties.lean`)". `DesignC` is a residual-check token, so
  it had to go. "Design C" names a design, Y's own earlier version, so it became the label `Y`. The file
  reference `` `DesignC.lean` `` and the theorem name `` `C_unbound` `` became "an earlier study", by analogy
  with the map's path rule. The new header says "Design Y as first built (an earlier study)", which is
  grammatical but a little odd. **Left in place:** "(post-hoc, after the review of the results)". The map does
  not cover it, and "the replacement is the only edit". It tells a Y reviewer that Y was revised after a review,
  and the integrator may want to treat that as a threat to validity.
- **J3.** `"previous study's record"` is a value inside a core string literal (see §5). The map's "previous
  study" rule covers comments and docstrings, so I did not edit it.
- **J4. Packet contents.** QUESTIONS.md lists the core's four files, the records, the adapter and "a module of
  worked examples".
  - X's records include `XFixtures.lean`. It is design-provided (`P1Design/`) and defines `fixedX`, `splitX` and
    `fixedWideX`, which X's adapter imports.
  - Each examples module imports the builder's `P1b/Basic(s).lean`, which defines `Adoption`, `admitted` and
    `refused`. Without it, "admitted" and "refused" in the examples cannot be read, so I included it in the
    packet.
  - Not included: `RealizationEvidence/*`, the product, `SPEC.md`, the builders' `Controls`/`ControlsOwn` and
    `Mutants`, and `QUESTIONS.md` itself (the integrator hands the questions to reviewers).
- **J5. Names not in the map, left unchanged.**
  - `mulThirdC` and `hostC` in X's E2 and E4: `C` stands for candidate there. They end in `C`, which would point
    at C′ rather than B, if anything.
  - `Adoption` in X's `Basic.lean`.
  - Lowercase `adopted` and `E<k>_adopted`: the map's tokens are case-sensitive.
  - The shared `T2_fit_iff`.
  - Grammar left by replacement, such as "An `RecX2` record" and "an `RecY1`", because the replacement is the
    only edit.
- **J6. Comment words.** I replaced "candidate", "candidates" and "Candidate(s)" in X's comments, and "link" and
  "links" (as nouns) in Y's comments, with "record(s)". "Design B" and "B" became X, and "C′" became Y.
- **J7. Classification tables.** Each design's file holds the class legend from COUNTING §2, which names no
  design, then that design's §3 rows and the shared rows, renamed. "RE form" became "X form" or "Y form".
  `DesignB.lean` and `DesignC2.lean` became `P1Design/X.lean` and `P1Design/Y.lean`.
- **J8. Shared preamble attribution (§3).** I assigned each shared declaration to the first example that uses it.
  The committed procedure does not say this. Without it, the 11 shared declarations of X and the 3 of Y would
  not be counted in any example.

## J2 resolution (experimenter, 2026-12-22T11:22:14Z)
The phrase " (post-hoc, after the review of the results)" was removed from packet-Y/P1Design/Y.lean line 4, because it tells a reader of Y that Y was revised after a review, which X's packet does not say of X. New sha256 above in this note: ea6c197bc3ff05aba80da780f648f27e2de054775242b4d99095a8a65b913797. Recorded as an integrator deviation.

## Counter procedure file
COUNTER-PROC.md = COUNTING.md §1, §2, §4 verbatim, except one sentence of §1 that named a design record (replaced by a pointer to the per-design table). sha256 95fbce76ac673132911d9d6ce6f31c010fa04b5c1f9ae3b841da4901a81a3de7
