# P1-b renaming map (sealed)

Written 2026-12-22T09:05Z, before any P1-b build. Sealed: its sha256 is committed in `p1/SEALED.md`. This file
is committed in clear only after the six comprehension answers and the UUF counts are recorded.

## 1. The coin

- **Source:** one byte read from the operating system's random source, at 2026-12-22T08:59Z, before any of the
  blinding files was written.
- **Value:** 107.
- **Rule** (fixed before reading the byte): odd means X is design B and Y is design C′; even means the reverse.
- **Result:** 107 is odd, so **X = B** and **Y = C′**.
- **Counting order** (`COUNTING.md` §4): each counter receives X first and then Y.

## 2. Renaming, applied mechanically to copies

The map is applied as whole-identifier replacement, in this order: longest source token first. It covers Lean
identifiers, including dotted suffixes such as `CandidateRealization.ask` → `RecX1.ask`, and the same tokens in
comments and docstrings. Structure field names are not renamed: they are part of what the clarity measure reads.

### Design B → X

| source | target |
|---|---|
| `CandidateRealization` | `RecX1` |
| `AdoptedE` | `RecX3` |
| `Adopted` | `RecX2` |
| `CFit` | `FitX` |
| `toCandidate` | `mkX1` |
| `toCandidate_statement` | `mkX1_statement` |
| `reqOfCandidate` | `reqX` |
| `toSub` / `ofSub` | `subX` / `ofSubX` |
| `ofSub_toSub` / `toSub_ofSub` | `ofSubX_subX` / `subX_ofSubX` |
| `withProof` | `withProofX` |
| `Statement` (as `….Statement` of `RecX1`) | `StmtX` |
| `fit_iff` | `fitX_iff` |
| `mixedB` | `mixedX` |
| identifiers ending in `_B` (restated controls, e.g. `K1_B`) | the same, ending in `_X` |
| identifiers ending in `B` that name a fixture (`fixedB`, `splitB`, `directB`, `fixedWideB`, `falseB`, `r6Adopted`, `t2Adopted`) | `fixedX`, `splitX`, `directX`, `fixedWideX`, `falseX`, `r6RecX`, `t2RecX` |
| module `P1Design.Own` / `P1Design.OwnAdapter` | `P1Design.X` / `P1Design.XAdapter` |

### Design C′ → Y

| source | target |
|---|---|
| `Impl'` | `RecY1` |
| `Contract'` | `RecY2` |
| `Link'` | `RecY3` |
| `Assured'` | `RecY4` |
| `LinkE` | `RecY5` |
| `reqOfLink` | `reqY` |
| `implOf'` | `mkY1` |
| `contractOf` / `contractOf_holds` | `mkY2` / `mkY2_holds` |
| `realizationOf` / `realizationOf_implOf'` | `ofY` / `ofY_mkY1` |
| `adopts_link` | `adoptsY` |
| `implFixedC`, `implSplitC`, `implMixedC` | `implFixedY`, `implSplitY`, `implMixedY` |
| identifiers ending in `_C'` (restated controls, e.g. `K1_C'`) | the same, ending in `_Y` |
| `r6Link`, `t2Link` | `r6RecY`, `t2RecY` |
| module `P1Design.Own` / `P1Design.OwnAdapter` | `P1Design.Y` / `P1Design.YAdapter` |

### Both

- **Comments and docstrings.** These words are replaced where they name a design: "design B", "B",
  "candidate" or "candidates" (as nouns for a design's record), "C′", "C'", "C2", "C′ record", "link" or "links"
  (as nouns for a design's record), "previous study" and "RE".
  - Each is replaced by the design's own label, X or Y, or by "record", whichever keeps the sentence grammatical.
  - The path `research/realization-evidence/`, which three docstrings of the core name since P0's D17, is
    replaced by "an earlier study".
  - The replacement is the only edit made.
  - P0's id-scheme labels in `Schemes.lean` and `Controls.lean` (A, B-prev, B-full, B-full′, C, D) are left as
    they are: they name id schemes, not designs.
- **Names a builder introduces** that contain `Candidate`, `Adopted`, `Link`, `Impl'`, `Contract'` or `Assured'`
  are renamed by the same substitution of the token inside the identifier.

## 3. Residual check

After renaming, each reviewer and counter packet is grepped for:

- every source token in §2;
- `DesignB`, `DesignC`, `8884eb3` and `realization-evidence`.

Every count must be 0, except for P0's id-scheme labels, which are allowed. Any other hit is renamed by the same
rule and re-checked. The renamed packet must still build. A packet that does not build is fixed only by the
rename rule, never by any other edit.

## 4. Read-audit identifier lists, per builder

- **Builder of X (B):** `Impl'`, `Contract'`, `Link'`, `Assured'`, `LinkE`, `reqOfLink`, `implOf'`, `DesignC2`.
- **Builder of Y (C′):** `CandidateRealization`, `Adopted`, `CFit`, `toCandidate`, `reqOfCandidate`, `fixedB`,
  `DesignB`.
- **Both:** `DesignC`, `DesignD`, `8884eb3`, any path outside the builder's tree, and any tool call whose path
  argument contains `realization-evidence`. The three docstring occurrences in the core are part of the tree
  and are not hits when the builder only reads them.
