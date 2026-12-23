# P3: the fixed texts and the trial code of trial 7 (draft, not yet complete)

This directory holds what the row "P3 Fixed texts" of `PREREGISTRATION.md` (section 0, line 30)
requires, as far as the preregistration determines it. **P3 is not complete**: the items under
"Open" below are not written, because the preregistration does not determine their text. Nothing
here has been built or elaborated (section 7.2 and P1c limit what may be elaborated before
registration). Every Lean text is therefore unchecked; the only checks run are text checks
(section "Checks run"). Each file's SHA-256 is in `SHA256` (`sha256sum -c SHA256` from this
directory).

The base is F = `49b2f4250ec34c67722acd4ef473ab8b8286e6da` (section 3, line 186). The IS and SC
fixtures are over `main` = `fee578cefa04ec2d875954e787448a3b29d0167f` only (`p1c/DECISIONS.md`
item 2).

## Files

| File | Purpose | Implements |
| --- | --- | --- |
| `mutants/<row>.target`, `mutants/<row>.replacement` | the target and replacement text of each row, byte for byte (`O8p` stands for O8′), as `tools/mutate.py` holds them; A7's written out in full | section 5.1 (lines 317-345), section 5.2 (lines 346-353), section 5.4.1 (lines 450-499) |
| `mutants/counts.txt` | the number of occurrences of each target at F and at `3f69531`, with its lines and whether it is whole lines (read with `git show`, nothing applied) | section 5.1, lines 319-326 |
| `tools/mutate.py` | the trial copy of trial 4's `tools/mutate.py` (`ef8c9b6`) with trial 7's table; whole-line rows must also begin and end at line boundaries | section 5.1, line 319; section 7.1, line 636 |
| `tools/mutate.diff` | its diff from trial 4's copy | section 0, line 30 |
| `tools/mutate_selftest.py` | the text-only self-test of `mutate.py`: each row applies once and leaves every other line byte-equal; an absent target and a twice-occurring target are refused | section 7.1, line 636; DECISIONS.md item 3 |
| `tools/identity.py` | the wrapper identity check: each wrapper copy is F's declaration with the replacement applied once and the name changed, byte for byte | section 6.1, condition 4 (line 540) |
| `tools/package.py` | assembles the Lake package for `main` (fixtures) or F (rows) | section 7.1 |
| `tools/toolE/StmtDiff.lean`, `tools/toolE/selftest.sh` | trial copies of trial 4's tool E (`ef8c9b6`:`research/realization-offer-trial/oracle/stmtdiff/`, `StmtDiff.lean` SHA-256 `02a5566a…777f`, `selftest.sh` `b490eb93…8383`) with `sortByName` removed from the fixed list (22 constants instead of 23) | DECISIONS.md item 9; section 7.1, line 632 |
| `tools/toolE/toolE.diff` | the diff of both from trial 4's copies | DECISIONS.md item 9 |
| `lean/lakefile.toml.in`, `lean/lake-manifest.json.in`, `lean/lean-toolchain` | trial 4's package templates, with this trial's name | section 7.1 |
| `lean/OfferTrial/T7Wrappers.lean` | the wrapper copies of A1 to A12, O6, O7, O8′, H1, H2, H3, and the derived wrappers `asksVia`, `valuesA8`, `ValidO6`, `selectWithA12` | section 5.3, step 1 (line 357) |
| `lean/OfferTrial/T7Stmt.lean` | the statements `Stmt*`, the `IS_*` statements at F's own functions, and the literal inputs | section 5.1, column "Negated proposition"; section 5.4.1; section 7.2, line 645 |
| `lean/OfferTrial/T7.lean` | the negations `N_*` | section 5.1, column "Negated proposition"; section 6.1, condition 3 |
| `lean/OfferTrial/T7Chain.lean` | the derived copies of the chain from `Offer.feasibleProfile` to `Offer.selectFeasible` and `Offer.generate`, their lemmas, `StmtSF`, `StmtGOS`, `IS_SF`, `IS_GOS`, and the negations of O6, O7 and O8′ against the named theorems | section 5.1, rows O6-O8′; section 5.4.1; `CHOICES.md`, item 2 |
| `CHOICES.md` | the choices for H2 and for the B-own chain rows, with their reasons | section 5.2; section 5.4.1 |
| `lean/OfferTrial/T7Fixtures.lean` | the IS and SC self-test fixtures over `main` | section 6.4 (IS controls, line 616); section 7.1, lines 634-635; DECISIONS.md item 2 |
| `lean/mains/T7Meta.lean` | IS and SC (ported from trial 6's `mains/T6Meta.lean`, `8c213a9`), with the rows as data; `fixtures` mode at `main`, `rows` mode at F | section 6.1, condition 4; section 6.2, B5; section 7.1 |
| `lean/mains/T7Axioms.lean` | `#print axioms` of each negation | section 6.1, condition 3 |
| `run.sh` | the steps P3 fixes: `text` (mutate self-test, identity), `selftest` (at `main`), `rows` (at F); it exits 3 for the open steps | sections 5.3, 6, 7 |

Every trial Lean file carries at its top `set_option maxRecDepth 8192` and
`set_option maxHeartbeats 400000`, each marked `TODO-P1c`: the placeholders of section 3 (line
191), to be replaced by 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).

## Rows written, and their negated propositions

| Row | Wrapper | Negation (`T7.lean`) | Explicit inputs |
| --- | --- | --- | --- |
| A1 | `decideFitA1` | `N_A1 : ¬ StmtDU decideFitA1` | `needSmall`, `direct.contract`, Rust, cover `unknown` |
| A2 | `decideFitA2` | `N_A2 : ¬ StmtDF decideFitA2` | the cover `covered covSmall` (`smallRange` ⊆ `directDomain`), Rust |
| A3 | `coverCheckA3` | `N_A3 : ¬ StmtCC coverCheckA3` | `smallRange`, `directDomain` |
| A4 | `planA4` | `N_A4 : ¬ StmtPS planA4` | `directAt .rust`, `directMember .rust` |
| A5 | `asksA5` | `N_A5_AL : ¬ StmtAL Offer.linkRequirement asksA5`, `N_A5_AE : ¬ StmtAE Offer.linkRequirement asksA5` | `directAt .wgsl` (AL) and `directAt .rust` (AE), `askProven`, `boundsSmall`, `codeW` |
| A6 | `linkA6` | `N_A6 : ¬ StmtAL linkA6 (asksVia linkA6)` | `directAt .wgsl` (one entry), `askProven`, `boundsSmall`, `codeW` = `.wgsl { name := "f", params := [], body := [], result := .lit 0 }` |
| A7 | `linkA7` | `N_A7 : ¬ StmtAL linkA7 (asksVia linkA7)` | as A6, with `askTested` (`tested`, nothing further) |
| A8 | `errorBoundA8` (with `valuesA8`) | `N_A8 : ¬ StmtVE valuesA8` | `directTestedAt` and its fitting entry (exact contract) |
| A9 | `siteCodeA9` | `N_A9 : ¬ Function.Injective siteCodeA9` | Rust, WGSL |
| A10 | `encodeA10` | `N_A10 : ¬ Function.Injective encodeA10` | the `CandidateId`s of `directAt .rust` and `directAt .wgsl` (one model, two sites) |
| A11 | `leastA11` | `N_A11 : ¬ StmtLS leastA11` | `natListOrder`, the keys `[[0], [1]]`, `n = [1]` |
| A12 | `selectA12` (with `selectWithA12`) | `N_A12 : ¬ StmtDK selectWithA12` | `natListOrder`, `leastFirst`, profile `[]`, the candidate `dupCand` (key `[0]`) twice |
| O6 | `feasibleProfileO6` (with `ValidO6`; the chain of `T7Chain.lean`) | `N_O6_CV : ¬ StmtCV ValidO6` (`check_of_valid`); `N_O6_SF : ¬ StmtSF feasibleProfileO6` (`selectFeasible_ok`, `T7Chain.lean`) | `FeasibleExamples.input [directAt .rust] []` (no claim at hand, `askProven`: nothing further), `direct` in Rust with its code for `"scale"` |
| O7 | `feasibleProfileO7` (with the chain and `check_of_selectedO7`) | `N_O7_GOS : ¬ StmtGOS (generateVia feasibleProfileO7 check_of_selectedO7)` | `inputO7`: `direct` in Rust, `directClaims` and `furtherClaim`, one further requirement `further-sat` |
| O8′ | `entryO8` (with `asksO8`, `feasibleProfileO8` and the chain) | `N_O8_SF : ¬ StmtSF feasibleProfileO8`; none against `generate_own_support` (`CHOICES.md`, item 2, "Open") | `inputO8`: `fixedAt` in WGSL, `claimsO8` |
| H1, H2, H3 | `decideFitH1`, `candidateIdH2`, `entryH3` | none (held-out output mutants, section 5.2) | — |

**Statements with several functions (a reading, for review).** Section 5.1 writes `¬ StmtAL asksA5`
and `¬ StmtAL linkA6`: one statement, `Offer.asks_link`, with two different functions. Since
`asks_link` reads both `linkRequirement` and `asks`, `StmtAL` here takes both as parameters, as
trial 6's `factsVia` passed the derived function. A6 and A7 change `linkRequirement`, which
`asks` calls, so their second argument is `asksVia linkA6` (`asks` with the mutated link). The
same reading gives `valuesA8` (A8 changes `errorBound`, which `values` calls; the statement keeps
F's `errorBound` on its right side), `ValidO6` and `selectWithA12`. The derived wrappers are not
byte copies and `identity.py` does not check them.

## Tool E at F (DECISIONS.md item 9)

Trial 4's `StmtDiff.lean` fixes 23 constants (lines 31-55), among them
`realizationName "sortByName"`. Checked with `git grep` (text only): `sortByName` is declared at
`main` and not at F; F's `Select.lean` has `sortByKey` instead, which `main` does not have; the
other 22 constants are declared at both. B1 runs tool E at both commits, and the script stops when
a listed constant is missing. The trial copy therefore **removes** `sortByName` and does not add
`sortByKey` (a constant absent at `main` would stop the run there); the self-test's expected count
becomes 22. The removal means tool E no longer compares the statement of the sorting step of the
selection; the statements that use `sortByKey` (for example `selectWith_duplicateKeys_iff`, which
is in the list) are still compared. The diff is `tools/toolE/toolE.diff`.

## Spec, selectivity and `StmtEq` (`lean/OfferTrial/T7Spec.lean`)

Written from `spec/SPEC.md` (`98e5ea9`, SHA-256 `9fc5358e…4536`), each definition citing its
B-numbers; SPEC.md was used for these definitions only.

| Statement | `Spec` | `Spec-T` | Selectivity definition, its theorem, its difference | `StmtEq` negation |
| --- | --- | --- | --- | --- |
| `StmtDU` | `decideFitSpec` (B10, B11) | `Spec_DU` | `decideFitSel`, `Sel_DU` | (with `StmtDF`) |
| `StmtDF` | `decideFitSpec` | `Spec_DF` | `decideFitSel`, `Sel_DF`, `Sel_DF_differs` | `NStmtEq_Fit` |
| `StmtCC` | `coverCheckSpec` (B6, B7) | `Spec_CC` | `coverCheckSel`, `Sel_CC`, `Sel_CC_differs` | `NStmtEq_Cover` |
| `StmtPS` | `planSpec` (B21, B24) | `Spec_PS` | `planSel`, `Sel_PS`, `Sel_PS_differs` | `NStmtEq_Plan` |
| `StmtAE` | `asksSpec L` (B26, B29; `L` a parameter by B28) | `Spec_AE` (for every `L`) | `asksSel`, `Sel_AE`, `Sel_AE_differs` | `NStmtEq_Asks` |

Branches that no `Spec-T` reads (B8a, B13, B17, B18, B37) are written as marked fillers: SPEC.md
says "not stated" or "reading" there, and section 6 has no rule for that case.

**SC's flagged list (a reading, for review).** `T7Meta spec` flags the functions of section 2 of
SPEC.md, the theorems it lists, and `sorryAx`. Its row "Realization split" (`Contract`,
`Implementation`, `Fit`, `Plan.site`, `Lowering`) names types and fields that every statement
needs, and is not flagged.

## The grid (`GRID.md`, `tools/grid.py`, `lean/OfferTrial/T7Grid.lean`, `lean/mains/T7GridPrint.lean`)

Fixed in P3: a full product within each of four groups (fit and asks; pairs of offers;
`selectWith`; collect, selection and generation), 18,602 cells in all
(`python3 -I tools/grid.py --count`). Every size read without running F is within
`p1c/PROBLEMS.md`'s largest of its kind; the key length and the WGSL subject length are not
measured (GRID.md, "Sizes"). PROBLEMS.md's minimal reading (13,226 cells) has two errors
(GRID.md, last paragraph).

## Open (not written, or proposed and not chosen)

1. **H2 and the B-own chain rows: chosen** (`CHOICES.md`). H2 is proposal (a), implemented
   (`mutate.py` row `H2`, wrapper `candidateIdH2`). The B-own rows use proposal (a), the copied
   chain (`T7Chain.lean`). Still open from item 2 there: **O8′ against
   `Offer.generate_own_support`**. The copied generation needs a proof that is false under O8′ by
   reading, so no negation is written, and its classification under section 6 is left open.
2. **The review of the derived copies by hand.** The copies in `T7Chain.lean` (`-- derived`
   lines) and the derived wrappers of `T7Wrappers.lean` are not byte copies. The independent
   review checks each against F's text and the differences it lists.
3. **Rows without a `Spec`.** Section 6 has no rule for a SPEC.md statement that is "not stated" or a "reading" (section 6.2, B5, line 589, and section 6.4 were read), so these rows stay open: `StmtAL` (B28: the link's claim id, subject and range are not
   stated), `StmtVE` (B40: the error-bound numbers are not stated; and the statement names
   `errorBound`, which SC flags), `StmtLS` (B61: the key order is not stated; B71 is a reading),
   `StmtDK` (B64, B66 say duplicate keys refuse; the content of `ns` is not stated), `StmtCV`
   (B28; it names `linkRequirement`), and the injectivity rows of A9 and A10 (SPEC.md says
   nothing of them).
4. **The reference** (section 4.2), written blind by another party; not written here.
5. **Resource values.** The `TODO-P1c` lines above.
6. **The readiness record** (section 0, line 30; section 7.2) is produced when the readiness checks
   run, after this draft.

**For review.** `StmtAL` takes two parameters (`linkRequirement` and `asks`); see "Statements with
several functions" above.

## Predictions by reading

`PREDICTIONS-BY-READING.md`: A8 (`values_entry` stays true), A4, A12 and O6 (the named theorem may
be absent from the error set), O7 and O8′ (the module is not built), and the A6 risk. Readings
only, none observed; no target, pairing or mutant was changed because of them.

## Risks of the unelaborated Lean (to be seen at readiness or run 1)

- `N_A6`: see `PREDICTIONS-BY-READING.md`.
- `T7Chain.lean`: the negations evaluate feasibility at literal inputs by `rfl` (F's code
  generator, printer and `Assurance.check`) and use `rfl`/`decide` for the exclusions, the
  missing objective and the reserved ids; `IS_SF`, `IS_GOS` and `check_of_selectedF` rely on the
  copies unfolding to F's definitions (their matchers are different auxiliary constants).
- `T7Grid.lean`: `rangeOf`, `domainOf` and `holdsOf` (proofs for any interval list, from
  `BitVec.eq_of_toNat_eq`, `split.realizes` and `Accuracy.implies_sound`) and the record updates of
  `directNarrowAt` were not elaborated; the field names of `Quality.Requirement`, `Candidate` and
  `GenerationInput` were read from F's text.
- `open private … from Evidentc.Realization.Select` (in `T7Wrappers.lean` and `T7.lean`) is used
  for `selectSorted`, `survivors`, `decideSurvivors` and `decideSurvivors_ne_duplicateKeys`; how
  the short names resolve was not checked.
- `N_A12` avoids evaluating `List.mergeSort` (well-founded recursion) by the private lemma
  `decideSurvivors_ne_duplicateKeys` and `applyTie_duplicateKeys`; its `have h2 … := h1` relies on
  definitional unfolding of `selectWithA12` with the `Nodup` test decided by whnf.
- `N_O6_CV` relies on `rfl` for `(directAt .rust).fitting = [rustFitting]` and on `⟨_, rfl⟩`
  for the code of `"scale"` (F's `Examples.lean`:326 uses the same form for a plan).

## Checks run (text only)

- `python3 -I tools/identity.py <F files> lean/OfferTrial/T7Wrappers.lean`: 18 PASS (all rows of
  the table, H2 included), and a negative control (one byte changed in a scratch copy) gives FAIL.
- `mutants/counts.txt`: every target occurs once at F and at `3f69531`, at the lines of section
  5.1; the whole-line rows (A6, A7, O6, O7, O8′, H1, H3) begin and end at line boundaries.
- `python3 -I -c 'ast.parse…'` on every Python file and `bash -n run.sh`: no syntax error.

- `python3 -I tools/grid.py --count`: F 16,384, I 256, S 170, G 1,792, total 18,602.
- `sha256` of `spec/SPEC.md` at `98e5ea9`: `9fc5358e…4536`, as cited.

Not run: `tools/mutate_selftest.py` (DECISIONS.md item 3 schedules it after P3), any Lean
elaboration, `run.sh`, the grid printer.
