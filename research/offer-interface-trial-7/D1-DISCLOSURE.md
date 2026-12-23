# D1 disclosure (DRAFT): what F takes from E′, E and the superseded offer drafts

Status: **DRAFT**, input to the maintainer's decision D1 ("is F a product candidate not E′ in
substance?"). It is not the decision, not a result of trial 7, and not part of any registration.
Read-only: every number below comes from git objects (`git show`, `git rev-parse`, `git diff
--numstat`, `git merge-base`); nothing was built, committed or posted.

## Objects compared

| Name | Commit | What it is |
| --- | --- | --- |
| F | `49b2f4250ec34c67722acd4ef473ab8b8286e6da` (tree `a335c2fc43b1f85700e091a189f64903436196bf`) | head of #880, the last of the stack #871 to #880, on `main`; three commits after the previous value `3f69531` (tree `e89fe4d9`), changing only `Generate.lean`, `GenerateExamples.lean` and their axiom shards |
| earlier candidate | `a1d32bc7586321eebf18c903fe91f03c5fe63075` | the previous head of #880, a parent of F; it merged offers of one `CandidateId`. Compared only for the 8 files F changes relative to it |
| `main` | `fee578cefa04ec2d875954e787448a3b29d0167f` | the base of the stack |
| E′ | `b64ae728afa2c8b8702df9f1d35c2fee06b2f264` | trial 6's candidate: E plus five property theorems in `Select.lean` |
| E | `eb2b02f8156515ef665b7b2bde70d38dd0d526eb` | the reviewed head of #828 (trial 5) |
| #847 | `3cfcbcb5f058f7cc3421fc404466fe61053a1e3d` | "Select only among offers whose plan passes Plan.check"; open draft, branch `claude/feasible-selection` |
| #848 | `04d801f334831c7663f617e4ee985643ba126793` | "Ask a candidate's own requirements on every selection path"; closed draft, branch `claude/integration-828-829-834` (still on origin) |
| #866 | `1805fe46cc6d1b4d79972a42ede32ea61f35403a` | "Generate code and its record from a requirement in one call"; open draft, branch `claude/generate-entry` |

All three superseded drafts exist on origin, both as branches and as `refs/pull/N/head`
(`git ls-remote origin`). The trial 4 offer drafts C2 `5033e80` and C6a `c97b816` are also not
ancestors of F; they are not compared file by file here.

**Shared history.** None of E′, E, #847, #848, #866, C2 or C6a is an ancestor of F
(`git merge-base --is-ancestor` returns 1 for each). Each meets F only at `7a527f6` ("Place
Evidentc.Realization selection (unit 4 of 4)", #839), an ancestor of `main`. The 24 commits
`fee578c..49b2f42` are the stack's own; no commit is shared.

## Method

For each file that F changes relative to `main` (`git diff --name-only fee578ce 49b2f42`, 28
files), and for each of E′, E, #847, #848 and #866:

- **Blob**: is the file's blob at F equal to the blob at the other commit?
- **Diff size**: `git diff --numstat <ref>:<path> 49b2f42:<path>` (lines added / removed).
- **Shared lines**: the number of F's lines of at least 40 characters (trimmed) that also occur in
  the other commit's file of the same path. A second count searches every `.lean` file of
  `Evidentc/Realization/` and `std/Evident/Computation/` at the other commit and leaves out lines
  that also occur at `main`, so that text moved between files, or taken from `main`, is told
  apart.
- **Shared declaration names**: declarations (`theorem`, `def`, `structure`, `inductive`,
  `abbrev`) of the same name in the file at both commits.

Counts of shared lines measure literal text only; they do not show that two statements mean the
same.

## Result in one paragraph

**No file that F changes has the blob it has at E′ or E, or at any superseded draft.** No line of
F's `Select.lean` that is absent from `main` occurs in E′'s or E's `Select.lean`; `Select.lean` is
adapted from `main`'s and shares none of E′'s five theorem names, and `Selection.Candidate` has no
field `own`. Two files are **adapted in part from a superseded draft**: `Generate.lean` shares 136
long lines (outside `main`) and 47 declaration names with #866's `Generate.lean`, in its
report-by-reference and support-specification sections; `GenerateExamples.lean`, whose examples
were carried over from #866's at `4fecfac`, shares 38 long lines and 6 declaration names with
#866's `GenerateExamples.lean`. `Feasible.lean` reuses 13 declaration
names of #847 and #866 (among them `Offer.feasible_iff_check`, `Offer.selectFeasible_ok`,
`Offer.selectFeasible_of_chosen`), but shares 1 long line outside `main` with them; the statements
differ (the drafts' `feasible_iff_check` is about `Assurance.check c.claims c.own`). Every other
file is written anew or adapted from `main`'s version.

## Per file

"Adapted from `main`" means: the file exists at `main`, F edits it, and E′, E and the drafts all
have `main`'s blob of it (they did not change it), so nothing of theirs is in F's edit. Long lines
"outside main" are lines of at least 40 characters that do not occur anywhere in `main`'s
`Evidentc/Realization/` or `std/Evident/Computation/`; for each, the count of them that occur in
any of those files at E′ / E / #847 / #848 / #866.

| File (blob at F) | Classification | Evidence |
| --- | --- | --- |
| `Evidentc/Frontend/Term.lean` (`fdd72893`) | adapted from `main` | E′, E and the drafts have `main`'s blob `27913984`; F +2 −2 against each; 0 of 38 long lines outside main occur at any of them |
| `Evidentc/Realization/Collect.lean` (`c0e24a97`) | written anew | absent at E′, E and every draft; 0 of 172 long lines outside main occur at any of them. Against the earlier candidate (`6780a55c`): +193 −215, 83 of 172 long lines shared; the merging by summary (`EntrySummary`) is replaced by refusing every repeated `CandidateId` |
| `Evidentc/Realization/CollectExamples.lean` (`1a0f0725`) | written anew | absent at E′, E and every draft; 1 of 57 long lines outside main occurs in the drafts (none at E′, E); earlier candidate `c794f38b`: +32 −10 |
| `Evidentc/Realization/Examples.lean` (`acd31ef0`) | adapted from `main` | all others have `main`'s blob `35389fd7`; F +33 −36; 0 of 25 long lines outside main occur elsewhere |
| `Evidentc/Realization/Feasible.lean` (`606f9810`) | written anew; reuses names of #847/#866 | absent at E′ and E. #847 and #848: blob `8c993189`, F +1255 −511, 42 of 1175 non-blank lines in common; #866: blob `a2ad72dc`, F +1252 −622, 35 of 1175. Long lines outside main shared: 1 (each draft). **13 declaration names shared** with #847 (`Offer.Selected`, `Offer.feasibleCandidates`, `Offer.feasible_iff_check`, `Offer.findFeasible`, `Offer.findFeasible_isSome`, `Offer.selectFeasible`, `Offer.selectFeasible_further`, `_of_chosen`, `_of_tieBroken`, `_ok`, `_perm`, `_refuse`, `_tieBroken`) and 13 with #866 (the same, with `Offer.feasible?` and `Offer.selectFeasible_error` in place of `findFeasible`, `findFeasible_isSome`). Statements differ: at #847 and #866, `feasible_iff_check` ends in `Assurance.check c.claims c.own = .met` and the draft builds candidates with `own := c.own ++ req.further…`; at F it ends in `Plan.check … ∧ linkRequirement … Satisfied`, with the hypothesis that no entry has the code link's claim id, and `own` is not used |
| `Evidentc/Realization/FeasibleExamples.lean` (`2e62990a`) | written anew | #847/#848 blob `7b5a7016`, #866 blob `95fda545`; 8 of 123 non-blank lines in common; 3 of 72 long lines outside main shared; 0 declaration names shared; absent at E′, E |
| `Evidentc/Realization/Generate.lean` (`621f8901`) | **adapted in part from #866** | absent at E′, E, #847, #848. Against #866 (blob `5be3a273`): F +1375 −741; 237 of 1469 non-blank lines in common; **136 of 936 long lines outside main shared with #866** (1 with #847/#848, 0 with E′, E); **47 declaration names shared**, the long runs at `Generate.lean`:203-350 (the reports by reference: `Offer.subjectRef`, `Offer.report`, `reportRequirement`, `reportExclusion`, `reportDecision` and their `report_*` theorems) and :516-626 (`supportingClaims`, `LevelSpec`, `CoversSpec`, `SameRangeSpec`, `GoodSpec`, `ServesSpec` and their `_iff` lemmas). Shared names with new statements include `Offer.generate`, `generate_ok`, `generate_perm` (at #866: equality of a projection of the result, no hypothesis; at F: equality of the whole result, a refusal included, for every permutation, no hypothesis) and `generate_own_support`. F's module documentation says which parts are "kept from the earlier draft" and which were removed (`generate_meets_profile`, and the sort before `collect` with `generate_order`, `generate_perm_of_nodup`). Earlier candidate `ee36d841`: +233 −287 (against `3f69531`'s `56cf3da6`: +46 −8; the reports now digest only the code text, with the site in clear, `Offer.textRef`, `subjectRef_subject`, `reportRequirement_subject_eq`) |
| `Evidentc/Realization/GenerateExamples.lean` (`6f03b312`) | **adapted in part from #866** (changed from "written anew" at `3f69531`) | #866 blob `bc0beed8`; F +309 −185; 68 of 334 non-blank lines in common; **38 of 221 long lines outside main shared with #866**; 1 with E′, E, #847 and #848 (a fixture line of their `OfferExamples.lean`, `subject := some (subject .rust directRust), domain := some (inputs 0 65535) }`); **6 declaration names shared** with #866 (`directAsked`, `directClaim`, `narrowerClaim`, `otherTextClaim`, `servesSpec_illFormed`, `weakerClaim`). At `3f69531` (`c1c0eb40`): 12 of 133 non-blank lines, 3 of 89 long lines, 0 names. The examples carried over (ill-formed specification, asked contract, claims about other text, weaker bound, narrower range) now run through `Offer.generate` |
| `Evidentc/Realization/Negative.lean` (`40c08905`) | adapted from `main` | all others have `main`'s blob `a9c19157`; F +97 −77; 0 of 67 long lines outside main occur elsewhere |
| `Evidentc/Realization/Offer.lean` (`8250d845`) | written anew | absent at `main`. E′ and E blob `65cb679a` (F +537 −321), #847 `56a8a2a1` (+537 −466), #848 `43fb58bf` (+537 −488), #866 `b42b093b` (+537 −321); 16 of 490 non-blank lines in common with each; 4 of 273 long lines outside main shared, all boilerplate (the `structure Offer …` header line, `(code : Code) : Assurance.Requirement where`, and `domain := some (o.lowering.range b.intervals)` twice). 5 declaration names shared with each (`Offer`, `Offer.code?`, `Offer.plan?`, `Offer.values`, `errorBound`), with different fields and signatures (at F an offer is placed at a site and `plan?` takes `e : o.Member`) |
| `Evidentc/Realization/OfferExamples.lean` (`09d9df2a`) | written anew | E′/E blob `2d35b4cb`, drafts `c0c26935`, `f6d1e41c`, `23e524d4`; 9 to 11 of 110 non-blank lines in common; 1 of 68 long lines outside main shared (the `namespace` line); 0 declaration names shared |
| `Evidentc/Realization/Plan.lean` (`9f391940`) | adapted from `main` | all others have `main`'s blob `a418474b`; F +85 −70; 0 of 66 long lines outside main occur elsewhere |
| `Evidentc/Realization/Range.lean` (`77fec9fd`) | written anew | absent everywhere; 1 of 124 long lines outside main shared (a `variable` line) |
| `Evidentc/Realization/RangeExamples.lean` (`dbeb0d4c`) | written anew | absent everywhere; 0 of 31 shared |
| `Evidentc/Realization/Select.lean` (`a479fe5e`) | adapted from `main` | `main` `ec2f2b94` (F +692 −494); E′ `aac7d407` (+703 −628); E and #847 `eef01c02` (+703 −571); #848 `f083be5b`; #866 `7be40264`. F shares more lines with `main` (1396 of 2066 non-blank) than with E′ (1384) or E (1384); **0 lines of F that are absent from `main` occur in E′ or E**; 0 of 537 long lines outside main occur at any compared commit. 138 declaration names are shared with E′, all of them also at `main`; none of E′'s five theorem names occurs |
| `Evidentc/Realization/SelectControls.lean` (`e5f866f4`) | adapted from `main` | `main` `a698571d`; E′, E, #847, #866 `1feca24f`; #848 `c308eecb`; 0 of 76 long lines outside main occur elsewhere |
| `std/Evident/Computation/Realization.lean` (`946f2de9`) | adapted from `main` | all others have `main`'s blob `75afe024`; F +85 −51; 0 of 59 long lines outside main occur elsewhere |
| `tests/library/axioms/Evident.Computation.Realization.txt` (`f712cc35`) | adapted from `main` | others `main`'s `a6204b36`; +1 −0 |
| `tests/library/axioms/Evidentc.Realization.Collect.txt` (`d95ac1aa`) | written anew | absent at E′, E and every draft |
| `tests/library/axioms/Evidentc.Realization.Feasible.txt` (`7d8c837b`) | written anew (generated listing) | #847/#848 `3ffaa005` (+80 −10; 43 of 91 lines in common), #866 `474f669d` (+56 −20; 41 of 91); the listing is one line per declaration, so common lines follow the shared names above. Against the earlier candidate: one line (`Collected.collected` now also depends on `Classical.choice`) |
| `tests/library/axioms/Evidentc.Realization.Generate.txt` (`fab5a644`) | adapted in part (generated listing) | #866 `2f2b1777`; +77 −4; 64 of 114 lines in common (one line per declaration; they follow the names shared with #866) |
| `tests/library/axioms/Evidentc.Realization.GenerateExamples.txt` (`09e7e04c`) | written anew (generated listing) | #866 `76a55865`; +2 −0; 1 of 3 lines in common (`servesSpec_illFormed`, a name shared with #866) |
| `tests/library/axioms/Evidentc.Realization.Negative.txt` (`25f53941`) | adapted from `main` | others `main`'s `e753c2ae`; +1 −1 |
| `tests/library/axioms/Evidentc.Realization.Offer.txt` (`2795c90f`) | written anew (generated listing) | E′/E `5c41106a`, drafts `728a7c98`, `918e5696`, `be56bb9c`; 0 of 21 lines in common |
| `tests/library/axioms/Evidentc.Realization.OfferExamples.txt` (`231d37e9`) | written anew (generated listing) | E′/E/#847/#866 `23f78303`, #848 `2d82e417`; 0 of 8 lines in common |
| `tests/library/axioms/Evidentc.Realization.Range.txt` (`17c0fc95`) | written anew | absent everywhere |
| `tests/library/axioms/Evidentc.Realization.RangeExamples.txt` (`1dc821cd`) | written anew | absent everywhere |
| `tests/library/axioms/Evidentc.Realization.Select.txt` (`77ec1525`) | adapted from `main` (generated listing) | `main` `d082a415` (+34 −45); E′ `2fc628e6` (+34 −56); 116 of 149 lines in common with each of `main`, E′ and E |

## What this shows and does not show

- It shows that F shares no commit and no blob with E′ or E in any file it changes, that its
  selection module carries none of E′'s additions, and where F does reuse earlier draft text:
  `Generate.lean` from #866 (reports by reference, support specification), `GenerateExamples.lean`
  from #866 (the examples carried over), and declaration names
  in `Feasible.lean` from #847 and #866.
- It does not show whether F is "not E′ in substance": that is the maintainer's decision D1. The
  property B-own that trials 4 to 6 refuted for S and E′ is, at F, checked offer by offer before
  the selection (`Offer.feasibleProfile`, `Offer.feasible?`), not by `Selection.Candidate.own`
  inside `selectWith`; the trial 7 draft tries that rebuilt form only (PREREG 5.4, 10.3).
- The counts measure literal text. A rewritten statement under an old name counts as shared by
  name and not by line; a statement copied with renamed variables would count as neither. The
  declaration-name counts are given for that reason.
