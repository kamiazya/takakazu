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
| `tools/package.py` | assembles the Lake package for `main` (fixtures) or F (rows, grid, outputs) | section 7.1 |
| `tools/compare.py` | a byte copy of trial 4's `compare.py` (`ef8c9b6`:`research/realization-offer-trial/compare.py`, SHA-256 `4f5f9e39…5543`) | section 7.1, line 637 (B3, B4) |
| `tools/errset.py` | a byte copy of trial 6's corrected ES (`8c213a9`:`research/selection-own-properties-trial-6/tools/errset.py`, SHA-256 `3cfc764e…1b21`) | section 5.3, step 1; section 7.1, line 633 |
| `tools/shards.py` | a byte copy of the reviewed trial copy `a9586e1`:`research/offer-interface-trial-7/tools/shards.py` (SHA-256 `f412d4f2…0fd3`; trial 4's `tools/shards.py` with names containing `'` read, its self-test and controls in that commit). `count FILE N` reads `#print axioms` reports, joining wrapped lines, and exits 1 unless there are exactly N reports and none names an axiom outside `propext`, `Classical.choice`, `Quot.sound` | section 6.1, condition 3; section 6.2, B2; section 6.4, "Extra axiom" |
| `controls/wrapped-sorry.txt` | a negative control for the axiom check: one report whose `sorryAx` is on a continuation line | section 6.4 |
| `tools/b1.py`, `B1-EXPECTED.tsv` | B1's expected list, written from F's and `main`'s source text, and the comparison of tool E's two outputs with it (the rule is in `b1.py`'s docstring and under "B1" below) | section 2, line 177; section 6.2, B1 |
| `tools/positive.py` | the positive controls P1 to P6 on a grid output, at the cells named in its docstring | section 6.2, B6; section 6.3 |
| `tools/project.py` | keeps the groups an output mutant produces, and drops `generate` where it is not produced | `OUTPUT-MUTANTS.md` |
| `integrity/blobs.tsv` | the 36 rows of the blob table of section 3 (path, blob), read from `PREREGISTRATION.md` | section 7.3, I1 |
| `OUTPUT-MUTANTS.md` | how the outputs of the 18 output mutants are produced and classified; the resource patterns | section 6.2, B4; section 6.1a |
| `tools/toolE/StmtDiff.lean`, `tools/toolE/selftest.sh` | trial copies of trial 4's tool E (`ef8c9b6`:`research/realization-offer-trial/oracle/stmtdiff/`, `StmtDiff.lean` SHA-256 `02a5566a…777f`, `selftest.sh` `b490eb93…8383`) with `sortByName` removed from the fixed list (22 constants instead of 23) | DECISIONS.md item 9; section 7.1, line 632 |
| `tools/toolE/toolE.diff` | the diff of both from trial 4's copies | DECISIONS.md item 9 |
| `lean/lakefile.toml.in`, `lean/lake-manifest.json.in`, `lean/lean-toolchain` | trial 4's package templates, with this trial's name | section 7.1 |
| `lean/OfferTrial/Wrappers/<row>.lean` | the wrapper copy of one row (18 modules: A1 to A12, H1 to H3, O6, O7, `O8p` for O8′), with that row's derived wrappers (`valuesA8`, `selectWithA12`, `ValidO6`; `asksO8`, `feasibleProfileO8`) | section 5.3, step 1 (line 357) |
| `lean/OfferTrial/WrapperBase.lean` | `asksVia`, the derived `asks` with the link as a parameter (it calls no wrapper; A6 and A7 use it) | section 5.1 |
| `lean/OfferTrial/T7Stmt.lean` | the statements `Stmt*` (`StmtSF`, `StmtGOS` included), the `IS_*` statements at F's own functions, and the literal inputs (those of the B-own rows included). It imports no trial module. | section 5.1, column "Negated proposition"; section 5.4.1; section 7.2, line 645 |
| `lean/OfferTrial/T7SpecDef.lean` | the `specDef`s, the selectivity definitions, their literal inputs, and the `StmtEq` propositions. It imports `T7Stmt` only. | section 6.2, B5; section 6.1, condition 5; section 7.2 |
| `lean/OfferTrial/SpecT/<S>.lean`, `Sel/<S>.lean`, `Eq/<E>.lean` | the outcome rows over them, one per module: `Spec_<S>`, `Sel_<S>`, and `Sel_<S>_differs` with `NStmtEq_<E>` | section 6.2, B5; section 6.4 |
| `lean/OfferTrial/Neg/<row>.lean` | the negations `N_<row>`, one per module (17) | section 5.1, column "Negated proposition"; section 6.1, condition 3 |
| `lean/OfferTrial/T7ChainDefs.lean` | the derived copies of the chain from `Offer.feasibleProfile` to `Offer.selectFeasible` and `Offer.generate`: definitions only, no wrapper, no lemma | section 5.1, rows O6-O8′; section 5.4.1; `CHOICES.md`, item 2 |
| `lean/OfferTrial/T7ChainLemmas.lean` | the re-proved lemmas of the chain (`feasibleVia_ok` … `selectFeasibleVia_single`, `check_of_selectedVia`, `check_of_selectedF`, `generateVia_*`). No outcome row. O7's `check_of_validO7` and `check_of_selectedO7` are in `Neg/O7_GOS.lean` | section 5.4.1 |
| `lean/OfferTrial/T7ChainF.lean` | `ChainF_SF` and `ChainF_GOS` (the copies at F's profile give F's theorems), for the review by hand | `CHOICES.md`, item 2 |
| `lean/OfferTrial/T7Grid.lean`, `lean/mains/T7GridPrint.lean` | the grid's fixtures and its printer, with the functions as a parameter `Params` (`Params.F`: F's) | section 4.3; `GRID.md` |
| `lean/OfferTrial/Out/Base.lean` | what every output mutant uses: `profileOf`, the collect chain `collectVia`, the proof-free generation `generateOut`, the identity control's `Params.Fout`, and the printing loop | section 6.2, B4; `OUTPUT-MUTANTS.md` |
| `lean/OfferTrial/Out/<row>.lean`, `lean/mains/out/<row>.lean`, `lean/mains/out/F.lean` | the functions of one output mutant (`Grid.params<row>`) with the derived copies only it needs, and its printer; `F` is the identity control | section 6.2, B4; `OUTPUT-MUTANTS.md` |
| `lean/controls/ExtraAxiom.lean` | the negative control "Extra axiom" | section 6.4 |
| `CHOICES.md` | the choices for H2 and for the B-own chain rows, with their reasons | section 5.2; section 5.4.1 |
| `lean/OfferTrial/T7Fixtures.lean` | the IS and SC self-test fixtures over `main` | section 6.4 (IS controls, line 616); section 7.1, lines 634-635; DECISIONS.md item 2 |
| `lean/mains/T7Meta.lean` | IS and SC (ported from trial 6's `mains/T6Meta.lean`, `8c213a9`), with the rows as data; `fixtures` mode at `main`, `rows` mode at F | section 6.1, condition 4; section 6.2, B5; section 7.1 |
| `lean/mains/axioms/<module>.lean` | `#print axioms` of the theorems of one outcome module, or of `T7ChainLemmas` (33 files); each states its number of reports | section 6.1, condition 3; section 6.2, B2 |
| `run.sh` | `text` and `selftest` (before P4); `phase-m` (section 5.3) and `run1` (I1-I8, the instrument self-tests, B1, part (a), B2 to B6, the controls of section 6.4). `phase-m` and `run1` require Amendment 0's commit, and `run1` requires the reference's committed hash before the grid. They set the environment themselves and stop at the disk floor and at 60 minutes. | sections 5.3, 6, 7, 9 |

Every trial Lean file carries at its top `set_option maxRecDepth 8192` and
`set_option maxHeartbeats 400000`, each marked `TODO-P1c`: the placeholders of section 3 (line
191), to be replaced by 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).

## Modules: one failure stops only its own row

Each outcome row is in a module of its own, and no module holding an outcome row imports another
one. The imports are:

- `T7Stmt` (statements, `IS_*`, literal inputs): F's modules only. IS (`T7Meta rows`) imports
  `T7Stmt` only, so no outcome row can stop it.
- `T7SpecDef`: `T7Stmt`. `SpecT/<S>`, `Sel/<S>`, `Eq/<E>`: `T7SpecDef` only. SC runs on one row
  at a time (`T7Meta spec <S>` imports `SpecT/<S>` and `T7Fixtures`).
- `Wrappers/<row>`: F's modules only, one row each. `WrapperBase` (`asksVia`): F's modules.
- `Neg/A1` … `Neg/A12`, `Neg/O6_CV`: `T7Stmt` and **their own row's wrapper** (`Neg/A5_AL` and
  `Neg/A5_AE` import `Wrappers/A5`, `Neg/O6_CV` `Wrappers/O6`; `Neg/A6`, `Neg/A7` also
  `WrapperBase`).
- `T7ChainDefs` (definitions only): F's modules. `T7ChainLemmas`: `T7ChainDefs`. `Neg/O6_SF`,
  `Neg/O8_SF`, `Neg/O7_GOS`: `T7Stmt`, `T7ChainLemmas` and their own row's wrapper (`O6`, `O8p`,
  `O7`). `T7ChainF`: `T7Stmt` and `T7ChainLemmas`.
- `T7Grid`: F's modules only. `Out/Base`: `T7Grid` and `T7ChainDefs` (no wrapper, no lemma).
  `Out/<row>`: `Out/Base` and its own row's wrapper (A6, A7: also `WrapperBase`).
  `mains/out/<row>.lean`: `Out/<row>` only; `mains/out/F.lean`: `Out/Base`. No negation, no
  `Spec-T`, no lemma and no `ChainF_*` is imported by the grid or the output mutants.
- Each `mains/axioms/<module>.lean` imports one module.

`run.sh run1` builds each module with its own `lake build OfferTrial.<module>`, runs ES on each
outcome module's log, runs each axiom file on its own, and prints each output mutant with its
own main. A module that fails stops its own row and the steps that import it, and no other row.
A failure of a shared module stops every row that imports it. Those modules hold no outcome row
and no wrapper of a row. A degenerate wrapper stops its own row's negation and output mutant
only. Phase M builds each wrapper module on its own. No readiness build is added for the shared
modules (section 7.2 lists none). Read literally under section 6.1a, when a shared module does not
build for a reason other than a resource bound, each row that imports it is **not caught**, and a
failure on the F side is the corresponding B refutation:

- `T7ChainLemmas` (and `T7ChainDefs`): the negations `N_O6_SF`, `N_O7_GOS`, `N_O8_SF`, not
  caught. `T7ChainDefs` also reaches `Out/Base`.
- `WrapperBase`: `N_A6`, `N_A7` not caught; the output mutants A6 and A7 not built, not caught,
  so B4 refuted.
- `Out/Base`: all 18 output mutants not built, not caught, so B4 refuted (the identity control
  also fails, a method gap, which comes later in the table's order).
- `T7Grid`: B3 refuted (F's grid is not printed), and B4 as for `Out/Base`.
- `T7Stmt`, `T7SpecDef`: every negation and selectivity row not caught; a `Spec-T` that does not
  elaborate refutes B5; IS not met is a method gap (Incomplete).

At a resource bound the rows are Incomplete, except O6, O7 and O8′ (not caught); a process killed
from outside (137 before the limit, 143), with no other failure evidence, is Incomplete; Lean's
own abort (134), a segfault (139) or an ordinary error, also next to a kill, is read in table
order. The table is in `OUTPUT-MUTANTS.md`, "Shared modules".

## Rows written, and their negated propositions

| Row | Wrapper | Negation (`Neg/<row>.lean`) | Explicit inputs |
| --- | --- | --- | --- |
| A1 | `decideFitA1` | `N_A1 : ¬ StmtDU decideFitA1` | `needSmall`, `direct.contract`, Rust, cover `unknown` |
| A2 | `decideFitA2` | `N_A2 : ¬ StmtDF decideFitA2` | the cover `covered covSmall` (`smallRange` ⊆ `directDomain`), Rust |
| A3 | `coverCheckA3` | `N_A3 : ¬ StmtCC coverCheckA3` | `smallRange`, `directDomain` |
| A4 | `planA4` | `N_A4 : ¬ StmtPS planA4` | `directAt .rust`, `directMember .rust` |
| A5 | `asksA5` | `N_A5_AL : ¬ StmtAL Offer.linkRequirement asksA5`, `N_A5_AE : ¬ StmtAE Offer.linkRequirement asksA5` | `directAt .wgsl` (AL) and `directAt .rust` (AE), `askProven`, `boundsSmall`, `codeW` |
| A6 | `linkA6` | `N_A6 : ¬ StmtAL linkA6 (asksVia linkA6)` | `directAt .wgsl` (one entry), `askProven`, `boundsSmall`, `codeW` = `.wgsl { name := "f", params := [], body := [], result := .lit 0 }` |
| A7 | `linkA7` | `N_A7 : ¬ StmtAL linkA7 (asksVia linkA7)` | as A6, with `askTested` (`tested`, nothing further) |
| A8 | `errorBoundA8` (with `valuesA8`) | `N_A8 : ¬ StmtVE valuesA8 errorBoundA8`, predicted not to elaborate (`PREDICTIONS-BY-READING.md`, A8) | `directTestedAt` and its fitting entry (exact contract) |
| A9 | `siteCodeA9` | `N_A9 : ¬ Function.Injective siteCodeA9` | Rust, WGSL |
| A10 | `encodeA10` | `N_A10 : ¬ Function.Injective encodeA10` | the `CandidateId`s of `directAt .rust` and `directAt .wgsl` (one model, two sites) |
| A11 | `leastA11` | `N_A11 : ¬ StmtLS leastA11` | `natListOrder`, the keys `[[0], [1]]`, `n = [1]` |
| A12 | `selectA12` (with `selectWithA12`) | `N_A12 : ¬ StmtDK selectWithA12` | `natListOrder`, `leastFirst`, profile `[]`, the candidate `dupCand` (key `[0]`) twice |
| O6 | `feasibleProfileO6` (with `ValidO6`; the chain of `T7ChainDefs.lean`) | `N_O6_CV : ¬ StmtCV ValidO6` (`check_of_valid`); `N_O6_SF : ¬ StmtSF (selectFeasibleVia feasibleProfileO6) (feasibleOffersVia …) (feasibleRecordVia …) (droppedVia …)` (`selectFeasible_ok`) | `FeasibleExamples.input [directAt .rust] []` (no claim at hand, `askProven`: nothing further), `direct` in Rust with its code for `"scale"` |
| O7 | `feasibleProfileO7` (with the chain and `check_of_selectedO7`) | `N_O7_GOS : ¬ StmtGOS (generateVia feasibleProfileO7 check_of_selectedO7)` | `inputO7`: `direct` in Rust, `directClaims` and `furtherClaim`, one further requirement `further-sat` |
| O8′ | `entryO8` (with `asksO8`, `feasibleProfileO8` and the chain) | `N_O8_SF : ¬ StmtSF (selectFeasibleVia feasibleProfileO8) …`, as O6; none against `generate_own_support`, which is returned to the maintainer under section 0 (`CHOICES.md`, item 2) | `inputO8`: `fixedAt` in WGSL, `claimsO8` |
| H1, H2, H3 | `decideFitH1`, `candidateIdH2`, `entryH3` | none (held-out output mutants, section 5.2) | — |

**Statements with several functions (a reading, for review).** Section 5.1 writes `¬ StmtAL asksA5`
and `¬ StmtAL linkA6`: one statement, `Offer.asks_link`, with two different functions. Since
`asks_link` reads both `linkRequirement` and `asks`, `StmtAL` here takes both as parameters, as
trial 6's `factsVia` passed the derived function. A6 and A7 change `linkRequirement`, which
`asks` calls, so their second argument is `asksVia linkA6` (`asks` with the mutated link). The
same reading gives `valuesA8` (A8 changes `errorBound`, which `values` calls; `StmtVE` takes both
`values` and `errorBound`), `ValidO6`, `selectWithA12`, and `StmtSF`, which takes the four
functions of `selectFeasible_ok`'s statement that O6 and O8′ change. The derived wrappers are not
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

## Spec, selectivity and `StmtEq` (`lean/OfferTrial/T7SpecDef.lean`, `SpecT/`, `Sel/`, `Eq/`)

Written from `spec/SPEC.md` (`98e5ea9`, SHA-256 `9fc5358e…4536`), each definition citing its
B-numbers; SPEC.md was used for these definitions only.

| Statement | `Spec` | `Spec-T` | Selectivity definition, its theorem, its difference | `StmtEq` negation |
| --- | --- | --- | --- | --- |
| `StmtDU` | `decideFitSpec` (B10, B11) | `Spec_DU` | `decideFitSel`, `Sel_DU` | (with `StmtDF`) |
| `StmtDF` | `decideFitSpec` | `Spec_DF` | `decideFitSel`, `Sel_DF`, `Sel_DF_differs` | `NStmtEq_Fit` |
| `StmtCC` | `coverCheckSpec` (B6, B7) | `Spec_CC` | `coverCheckSel`, `Sel_CC`, `Sel_CC_differs` | `NStmtEq_Cover` |
| `StmtPS` | `planSpec` (B21, B24) | `Spec_PS` | `planSel`, `Sel_PS`, `Sel_PS_differs` | `NStmtEq_Plan` |
| `StmtAE` | `asksSpec L` (B26, B29; `L` a parameter by B28) | `Spec_AE` (for every `L`) | `asksSel`, `Sel_AE`, `Sel_AE_differs` | `NStmtEq_Asks` |

Branches that no `Spec-T` reads (B8a, B13, B17, B18, B37) are written as marked fillers, because
SPEC.md says "not stated" or "reading" there. B5 (section 6.2, line 589) checks each `Spec-T`
for the statement it names, and no `Spec-T` reads these branches, so no outcome rests on the
fillers. Whether a filler may stand in a `specDef` is returned to the maintainer.

**SC's flagged list (a reading, for review).** `T7Meta spec` flags the functions of section 2 of
SPEC.md, the theorems it lists, and `sorryAx`. Its row "Realization split" (`Contract`,
`Implementation`, `Fit`, `Plan.site`, `Lowering`) names types and fields that every statement
needs, and is not flagged.

## The grid (`GRID.md`, `tools/grid.py`, `lean/OfferTrial/T7Grid.lean`, `lean/mains/T7GridPrint.lean`)

Fixed in P3: a full product within each of four groups (fit and asks; pairs of offers;
`selectWith`; collect, selection and generation), 35,156 cells in all
(`python3 -I tools/grid.py --count`). The output is one JSON line per cell in the schema of
trial 4's `compare.py`. Every size read without running F is within `p1c/PROBLEMS.md`'s largest of
its kind. The key length (25) is a reading under an unchecked assumption about `model_frontend`.
The WGSL subjects of `direct` and `split` are not known (GRID.md, "Sizes"). PROBLEMS.md's minimal
reading (13,226 cells) has two errors (GRID.md, last paragraph).

**B6 at the grid's cells (`tools/positive.py`).** SPEC.md's cells use the interval `[0,10]`,
which is not one of the grid's interval lists. `positive.py` names the grid cells with the same
relations (equal range and domain, a domain inside a wider range, with or without the range
form's completeness part, the site, the proof, the level). Every control is run (section 6.3).
Two axes were added for this (GRID.md): the completeness of the range form in group F, so that
P3 (H4) has a cell, and the subject order in group S, so that P6's premise (the name order
prefers the greater `CandidateId`) holds at a cell whichever key is the least.

## Readiness (section 7.2)

The files are split so that readiness can elaborate the fixtures, the `specDef`s and the `Stmt`
propositions, and nothing else:

- **May be elaborated at readiness.** `T7Stmt.lean`: every `Stmt*` (`StmtSF`, `StmtGOS`
  included), the `IS_*` propositions, and the literal inputs. It imports no trial module.
  `T7SpecDef.lean`: the `specDef`s, the selectivity definitions, and the `StmtEq` propositions.
  It imports `T7Stmt` only. At `main`: `T7Fixtures.lean`.
- **Not elaborated at readiness.** `Wrappers/` and `WrapperBase.lean` (the wrapper copies).
  `Neg/`, `SpecT/`, `Sel/`, `Eq/` and `T7ChainF.lean` (outcome proofs). `T7ChainDefs.lean` and
  `T7ChainLemmas.lean` (copies of F's functions and their lemmas; not in section 7.2's list).
  `Out/` (wrappers).
- **`T7Grid.lean` is not elaborated at readiness (the strict side).** It holds the grid's
  fixtures and printer, with no wrapper and no outcome proof. Section 7.2's list of what readiness
  elaborates does not name it, and section 7.2 forbids running "the grid at F". So it is first
  elaborated in run 1.
- `T7Stmt.lean` holds three small fixture proofs: `covSmall`, and `collectDirect` and
  `collectFixed` (via `Offer.collect_ok_iff`). It also uses `rfl` inside `fixedFitting`. These are
  proofs about F's examples, not outcome rows.

## Open (not written, or proposed and not chosen)

1. **H2 and the B-own chain rows: chosen** (`CHOICES.md`). H2 is proposal (a), implemented
   (`mutate.py` row `H2`, wrapper `candidateIdH2`). The B-own rows use proposal (a), the copied
   chain (`T7ChainDefs.lean`). **O8′ against `Offer.generate_own_support` is returned to the
   maintainer under section 0** (lines 39-41; `CHOICES.md`, item 2). The copied generation needs
   a proof that is false under O8′ by reading, so no negation is written. Read literally, a pair
   without a negation does not meet section 6.1's condition 3, so it would be **not caught**.
   The pair is not classified here: that reading is returned to the maintainer with the pair.
2. **The review of the derived copies by hand.** The copies in `T7ChainDefs.lean`, `Out/` and
   `Wrappers/O8p.lean` (`-- derived` lines), and the derived wrappers of `Wrappers/` and
   `WrapperBase.lean`, are not byte copies. The independent
   review checks each against F's text and the differences it lists.
3. **Rows without a `Spec`.** Under section 6.1, condition 5, and section 6.2, B5 (line 589), a
   part (a) row whose statement has no `Spec-T` does not meet its conditions, so these rows read
   as **not caught**. That reading is returned to the maintainer, and no `Spec` is invented for
   them. The SPEC.md statements are "not stated" or a "reading": `StmtAL` (B28: the link's claim id, subject and range are not
   stated), `StmtVE` (B40: the error-bound numbers are not stated; and the statement names
   `errorBound`, which SC flags), `StmtLS` (B61: the key order is not stated; B71 is a reading),
   `StmtDK` (B64, B66 say duplicate keys refuse; the content of `ns` is not stated), `StmtCV`
   (B28; it names `linkRequirement`), the injectivity rows of A9 and A10 (SPEC.md says
   nothing of them), and the B-own statements `StmtSF` and `StmtGOS`.
4. **The reference** (section 4.2), written blind by another party; not written here.
5. **Resource values.** The `TODO-P1c` lines above.
6. **The readiness record** (section 0, line 30; section 7.2) is produced when the readiness checks
   run, after this draft.
7. **B1: written** (section 2, line 177: "Exact lists are fixed in P3 from F and checked by tool
   E"; section 6.2, B1, line 581). `B1-EXPECTED.tsv` is `tools/b1.py expected`, from the source
   text of the 17 Lean files that `git diff --name-only main F` lists. Tool E was not run. It
   holds 598 rows: 385 added, 13 removed, 191 restated, 9 value (one of tool E's 22 fixed
   constants whose body text differs). Of the restated, 182 have a different statement text, and
   9 are added by **G4**: the same text, with a `variable` binder they use changed (for example
   `admitted_eq_nil_of_duplicateSubjects`, `main`:1805 and F:1994, through
   `{ks ks' : List Candidate}` → `{ks ks' : List (Candidate K)}`, `Select.lean`; and eight
   `Plan.toRust?_*`, `Plan.toWgsl?_*` theorems, through the removed `{r : Realization …}`).
   G4 is applied mechanically from the source (`b1.py`'s docstring). `b1.py selftest` checks a
   missing name, an extra name, an unlisted name, a generated name and a G4 case on a scratch
   repository; `run.sh` runs it with the other self-tests. Tool E is given, at each commit, the
   module of each of those files that exists there (7 at `main`, 17 at F). **The rule for
   generated constants**, fixed before tool E is run: a printed name that is not a source name is
   generated when a proper prefix of it is a source name (G1), one of its components starts with
   `_` or it holds `✝` or `_hyg` (G2), or its last component starts with `inst` (G3). Generated
   constants are not compared. Any other printed name that differs between the two outputs is
   `UNLISTED` and fails B1. Statements are compared as text, with G4 for `variable` lines, so a
   type that changes only through name resolution or an auto-bound implicit is not listed, and B1
   then fails. That limit is stated in `b1.py` in advance.
8. **H2's output in group G: produced for `collect`** (`OUTPUT-MUTANTS.md`, "Disclosed for H2";
   `CHOICES.md`, item 1). The collect chain is copied with `candidateId` as a parameter. H2's
   `generate` field is not produced, because the feasible chain is not copied with it.
9. **Formats `run.sh` assumes for Amendment 0** (not fixed by the preregistration; Amendment 0
   quotes this item verbatim):
   - Amendment 0 is a heading `## Amendment 0` in `PREREGISTRATION.md`, added by the commit A0.
   - Each value run 1 checks against it is on a line of its own, added by A0 to
     `PREREGISTRATION.md`, of exactly three fields separated by single spaces:
     `t7-value <key> <value>`. The keys are `f-tree` (F's tree id), `blob:<path>` (the blob of
     each row of `integrity/blobs.tsv`, `<path>` as there), `p3-sha256` (the SHA-256 of
     `p3/SHA256`) and `manifest-sha256` (the SHA-256 of the cache manifest). Each key occurs on
     exactly one such line. `run.sh` compares the value with the one it computes, and stops if the
     key is absent, repeated or different.
   - The cache manifest is `sha256sum` of every file of CACHE, sorted, with `./` paths.
   - The reference's hashes are in `reference/SHA256`, listing `offer_ref.py` and
     `offer_ref_faulty.py`. The faulty variant (section 6.4) is `reference/offer_ref_faulty.py`,
     written with the reference. Both files are committed before Phase M: `run.sh phase-m` and
     `run.sh run1` stop at I6 if either is not committed.
   - The reference's self-test is `python3 -I reference/offer_ref.py --selftest` (`GRID.md`).
10. **The classification of an output mutant whose output cannot be produced** (`OUTPUT-MUTANTS.md`,
    last table) applies section 5.3.3's "not built, not caught". This is a reading, for review.

**For review.** `StmtAL` takes two parameters (`linkRequirement` and `asks`); see "Statements with
several functions" above.

## Predictions by reading

`PREDICTIONS-BY-READING.md`: A8 (`values_entry` stays true), A4, A12 and O6 (the named theorem may
be absent from the error set), O7 and O8′ (the module is not built), the A6 risk, and B6's P3
(F's `coverCheck` never returns `notCovered`, so P3 is predicted to fail at F). Readings only,
none observed; no target, pairing, mutant or cell was changed because of them.

## Risks of the unelaborated Lean (to be seen at readiness or run 1)

- `N_A6`: see `PREDICTIONS-BY-READING.md`.
- `T7ChainDefs.lean` and `Neg/O6_SF`, `Neg/O8_SF`, `Neg/O7_GOS`: the negations evaluate feasibility at literal inputs by `rfl` (F's code
  generator, printer and `Assurance.check`) and use `rfl`/`decide` for the exclusions, the
  missing objective and the reserved ids; `ChainF_SF`, `ChainF_GOS` and `check_of_selectedF` rely
  on the copies unfolding to F's definitions (their matchers are different auxiliary constants).
  `N_O7_GOS` now closes its goal by `rfl` on the head of the support, then `decide` on a closed
  equation between `Option String`s (before, `decide` saw the free variable `rest`).
- `Out/`: the structure instances `{ Params.F with … }` rely on the implicit binders of each
  wrapper being inserted against the field's type. The A11 copies use `open private survivors
  decideSurvivors`. `generateOut` builds `Offer.Generated` by its anonymous constructor (three
  fields, `Generate.lean`:391-395).
- `T7Grid.lean`: `refusalOfText` names `Evidentc.Realization.Refusal` and prints the other
  refusals by `reprStr` (its `deriving Repr`, `Plan.lean`:185).
- `T7Grid.lean`: `rangeOf`, `domainOf` and `holdsOf` (proofs for any interval list, from
  `BitVec.eq_of_toNat_eq`, `split.realizes` and `Accuracy.implies_sound`) and the record updates of
  `directNarrowAt` were not elaborated; the field names of `Quality.Requirement`, `Candidate` and
  `GenerationInput` were read from F's text.
- `open private … from Evidentc.Realization.Select` (in `Wrappers/`, `Out/A11.lean` and the `Neg/` modules) is used
  for `selectSorted`, `survivors`, `decideSurvivors` and `decideSurvivors_ne_duplicateKeys`; how
  the short names resolve was not checked.
- `N_A12` avoids evaluating `List.mergeSort` (well-founded recursion) by the private lemma
  `decideSurvivors_ne_duplicateKeys` and `applyTie_duplicateKeys`; its `have h2 … := h1` relies on
  definitional unfolding of `selectWithA12` with the `Nodup` test decided by whnf.
- `N_O6_CV` relies on `rfl` for `(directAt .rust).fitting = [rustFitting]` and on `⟨_, rfl⟩`
  for the code of `"scale"` (F's `Examples.lean`:326 uses the same form for a plan).

## Checks run (text only)

- `python3 -I tools/identity.py <F files> lean/OfferTrial/Wrappers`: 18 PASS (all rows, H2
  included). Negative control: a scratch copy with A2's wrapper also appended to `A1.lean` gives
  FAIL ("not in its own module", "2 wrappers").
- `mutants/counts.txt`: every target occurs once at F and at `3f69531`, at the lines of section
  5.1; the whole-line rows (A6, A7, O6, O7, O8′, H1, H3) begin and end at line boundaries.
- `python3 -I -c 'ast.parse…'` on every Python file and `bash -n run.sh`: no syntax error.
- The imports of every trial Lean file, read with `grep '^import'`: each `Neg/`, `Out/<row>` and
  `mains/out/<row>` file imports only its own row's wrapper module, and no shared module imports a
  `Wrappers/<row>` module.
- `python3 -I tools/grid.py --count`: F 32,768, I 256, S 340, G 1,792, total 35,156. The cells
  that `positive.py` reads each occur once in its output.
- `sha256` of `spec/SPEC.md` at `98e5ea9`: `9fc5358e…4536`, as cited (its full value is in
  `run.sh`).
- `integrity/blobs.tsv`: each of its 36 blobs equals `git rev-parse 49b2f42:<path>`. F's tree is
  `a335c2fc…`.
- `tools/compare.py`, `tools/errset.py`, `tools/shards.py`: byte-equal to their sources (SHA-256
  above).
- `run.sh`'s resource matcher, on four hand-written logs (scratch, not kept): it matches the
  kernel's deep recursion line, the kernel's timeout line, and a heartbeat message whose note is
  on the next line, and does not match an unrelated error. These are four inputs, not a proof of
  the matcher.
- `run.sh`'s `classify_selftest` (run with its functions extracted into a scratch shell): 16 PASS
  (interrupted → `other`, kernel deep recursion and timeout → `resource`, excessive memory →
  `other`, an ordinary error → `other`, exit 137 → `killed` without the time and before the limit,
  `timeout` at the limit, 143 → `killed`, 134 with the abort text and 139 → `other`, Lake's
  "exited with code 137" → `killed` and "code 134" → `other`; the kill is the last fallback:
  Lake's 137 with 134 → `other`, 137 with a type error → `other`, 137 with a resource pattern →
  `resource`). Sixteen inputs, not a proof.
- `run.sh`'s `in_a0`, on a scratch repository with one added `t7-value` block: equal values
  pass; a prefix of a value, another value and an absent key are refused. The definition check of
  Phase M, on a hand-written ES output: `KeyOrder.least` (namespace `Selection`) and the private
  `select` are found; `selectWith` is not.
- `python3 -I tools/shards.py count controls/wrapped-sorry.txt 1`: exit 1, naming `sorryAx`
  (the wrapped report is read).
- `python3 -I tools/b1.py selftest`: 6 PASS. `expected` wrote `B1-EXPECTED.tsv` (598 rows; G4
  adds 9). `check` on two synthetic tool E outputs made from the source tables: 0 differences.
- `tools/positive.py` on eight hand-written JSON lines: 8 PASS; with P3's cell changed to
  `unknown domain`, P3 fails.
- `tools/package.py F`: copies 130 Lean files (every file under `lean/OfferTrial` and
  `lean/mains`) into a scratch directory.
- `python3 -I tools/project.py --table`: 19 rows (F and the 18 output mutants).

Not run: `tools/mutate_selftest.py` (DECISIONS.md item 3 schedules it after P3), any Lean
elaboration, `run.sh` (its modes `phase-m` and `run1` included), the grid printer, the output
printers, `compare.py`'s self-test, `shards.py` on real `#print axioms` output, tool E, the ES
self-test, `p1c/tools/toole_selftest.sh` as called by `run.sh`. Whether run 1 fits in 60 minutes
with the larger grid and the separate builds was not estimated.
