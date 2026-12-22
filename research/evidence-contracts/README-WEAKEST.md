# Weakest admissible record: results

Research only. **The product's decision rule is unchanged**: W0 is scheme D's admission as it
stands, and W1, W2o, W2, W5, W3 and W3r exist only in `weakest/`. Registration:
`PREREG-WEAKEST.md` (commit `0437b5e9`) as amended by `PREREG-WEAKEST-AMEND.md`, including its
"Re-review response" section, pinned at commit `7838a594`. Code: the Lake package `weakest/`
(library `Weakest`, namespace `EvidenceContracts.Weakest`), which requires the parent package by
path and reuses its `Core`, `Schemes`, `Controls`, `Fixtures` and P1-a modules unchanged.

Labels: **[proof]** a theorem of `Weakest`, checked by Lean with the standard axioms only;
**[meas]** a measurement of an earlier study; **[code]** a property of the code as written (a
definition, a count of lines or names); **[hyp]** not established here.

## Results in short

- All 101 registered cells come out as predicted [proof]. Every rule × control outcome below is a
  theorem `cell_<ctl>_<rule>`.
- The chain **W0 ⇒ W5 ⇒ W1 ⇒ W2o ⇒ W2** holds as four universal theorems, each link strict [proof].
- Every registered property prediction holds [proof], with one exception: the registered claim that
  `W2o_restored_ne_W0` "also" holds on KCONV is **refuted**. On KCONV the W2o and W2 rules with W0's
  `Def0` restored refuse, as W0 does (`post_W2o_restored_KCONV`, post hoc) [proof]. The registered
  theorem is proved on KREF3 only.
- The decision order as registered picks **W2o** [proof of each tier's inputs]. W2 stops at tier 2
  (B+), W0 and W5 at tier 3 (A). The pick depends on how the author's priority is read: W1, W2o or W2
  (sensitivity table below).
- W3 equals W1 (`W3_iff_W1`). W3r implies W1 and fails A on N-MAX, which is reported outside the
  ranking as the re-review response requires.
- `weakest/check.sh` passes its own steps 1–7 and the parent's `check.sh`, `p1a-check.sh` and
  `p2/check.sh` and `s2set/check.sh`, and exits 0 at `f6af8196` (deviation 1 records the change that
  made that possible).

## The rules as built [code]

For records `evs`, requirement `r`, level `lv`, a witness `e` is a member of `evs` that `Serves` `r`
and meets `G` (the level, with allowed names) (`Wit`). Each rule asks for a witness and then:

| rule | defeat by a stronger record | refutations that block | well-formed ranges |
|---|---|---|---|
| W0 | `AdmitD`: scheme D's admission (the current rule) | as in scheme D | as in scheme D |
| W5 | `Def5`: no record over the same range (`sameRange`) is stronger | `Ref0`: none the product `Refutes` | `WR` |
| W1 | none | `Ref0` | `WR` |
| W2o | none | `RefO`: none of a contract that `r` implies (`ImplO`) over a range overlapping `r`'s | `WR` |
| W2 | none | `RefI`: none of a contract that `ServesM .env r` (range inside `r`'s) | `WR` |
| W3 | witness maximal among serving records | `Ref0` | `WR` |
| W3r | witness maximal among every record the ask reads over the witness's range, serving or not | `Ref0` | `WR` |

W3r's formula as built (`Rules.lean`): `∃ e, Wit evs r lv e ∧ ¬ (∃ d ∈ evs, (qD e r lv).Reads d.claim
∧ d.claim.sameRange e.claim ∧ e.claim.status ≤ d.claim.status ∧ e.claim.status ≠ d.claim.status) ∧
Ref0 evs r lv e ∧ WR evs r lv e`.

## Rule × control [proof]

A = admitted, R = refused. Truth of the ask: T true, F false. All 101 outcomes equal the
registration's predictions (`PREREG-WEAKEST.md` §5 and amendment §3).

| control | truth | class | W0 | W5 | W1 | W2o | W2 |
|---|---|---|---|---|---|---|---|
| KREF | F | L | R | R | R | R | R |
| KREF2 | F | L | R | R | R | R | R |
| N-LBL | F (`false_NLBL`) | L | R | R | R | R | R |
| N-REFENV | F (`false_NREFENV`) | L | R | R | R | R | R |
| KREF3 | T | L′ | R | R | R | A | A |
| KCONV | T | L′ | R | R | R | A | A |
| N-REFO | T (`truth_NREFN`; refutation genuine, `genuine_NREFO`) | L″ | R | R | R | R | A |
| N-REFN | T (`truth_NREFN`) | — | A | A | A | A | A |
| E6 | T [meas] | U | R | R | A | A | A |
| E7 | T (`truth_E7`) | U | R | A | A | A | A |
| Q7D | T (`truth_Q7D`) | U | R | A | A | A | A |
| KF1 | T | U | R | A | A | A | A |
| KFUN | T | U | R | R | A | A | A |
| KSR, admission | T | — | A | A | A | A | A |
| KSR, witness `ksrE` (body level) | T | U | R | R | A | A | A |
| N-NAR (i) | T (`truth_NNAR`) | — | A | A | A | A | A |
| N-NAR (ii) | T (`truth_NNAR`) | U | R | R | A | A | A |
| N-ENV | T (`truth_NENV`) | — | R | R | R | R | R |
| N-ILL | T for the ask (`kconvReq_holds`) | — | R | R | R | R | R |
| N-MAX | T (`truth_NMAX`) | — | A | A | A | A | A |

W3r refuses N-MAX (`cell_NMAX_W3r`). The C4 list is refused by every rule (`C4_<rule>`).

### Classification of W0's refusals [proof]

Each `class_<ctl>` proves three things: W0 admits the base, W0 refuses base plus the added record
`d` (for KSR-w: refuses the witness `ksrE`), and `d` is in the class. The classes depend only on the
requirement and `d` under scheme D's ids.

| class | definition | controls |
|---|---|---|
| U | `d` is not refuted | E6, E7, Q7D, KF1, KFUN, KSR-w, N-NAR (ii) |
| L | refuted, and `ServesM .env r d` | KREF, KREF2, N-LBL, N-REFENV |
| L″ | refuted, `ImplO r d`, not `ServesM .env r d` | N-REFO |
| L′ | refuted, the product `Refutes`, not `ImplO r d` | KREF3, KCONV |

## Chain theorems [proof]

| link | theorem | strictness (`strict_*`) |
|---|---|---|
| W0 ⇒ W5 | `chain_W0_W5` | KF1 |
| W5 ⇒ W1 | `chain_W5_W1` | E6 |
| W1 ⇒ W2o | `chain_W1_W2o` | KREF3 |
| W2o ⇒ W2 | `chain_W2o_W2` | N-REFO |

Also: `W0_normal` (W0 in witness form), `W1_restored_eq_W0` (W1 with `Def0` restored equals W0),
`W3_iff_W1`, `W3r_imp_W1` (strict on N-MAX), `wit_names_of_serves`.

## Rule × property [proof]

| property | W0 | W5 | W1 | W2o | W2 |
|---|---|---|---|---|---|
| C1, C2, C3, C4 | holds | holds | holds | holds | holds |
| B | holds | holds | holds | holds | holds |
| B+ | holds | holds | holds | holds | **fails** (N-REFO) |
| A | **fails** (E6) | **fails** (E6) | holds | holds | holds |
| sA (stronger A) | fails | fails | fails (KREF3) | fails (N-REFO) | holds |
| D | reflexive, omitted | holds | holds | holds | holds |
| E | reflexive, omitted | holds | holds | holds | holds |

`strongA_incompatible_Bplus`: no rule satisfies D, sA and B+ together, so W2o's sA failure is forced
by B+. Each failure theorem names one counterexample; the further counterexamples the amendment
lists (W0: E7, Q7D, KF1, KFUN, N-NAR (ii), KSR-w; W5: KFUN, N-NAR (ii), KSR-w) are given by the
cells above for the refusal, and by `class_E7`, `class_Q7D`, `class_KF1`, `class_KFUN`,
`class_NNAR2` and `class_KSRw` for the admitted base and the added record's class.

## Prediction against outcome

| prediction | outcome |
|---|---|
| 101 cells (§5, amendment §3) | all as predicted [proof] |
| property table (§5, amendment §4) | all as predicted [proof] |
| chain and strictness witnesses (amendment §2) | as predicted [proof] |
| `W1_restored_eq_W0` | holds [proof] |
| `W2_restored_ne_W0` on KREF3 | holds [proof] |
| `W2o_restored_ne_W0` on KREF3 and also on KCONV | **refuted for KCONV**: `kconvR` lies over the witness's range, so `Def0` reads it and the restored rules refuse (`post_W2o_restored_KCONV`) [proof]; holds on KREF3 [proof] |
| W3r strictly stronger than W1 on N-MAX | holds (`W3r_imp_W1`) [proof] |
| W3r fails A on N-MAX | holds (`post_W3r_A_fails`, post hoc: the prediction had no registered name) [proof] |
| every mutant killed by its control (amendment §5) | all 14 `kill_*` proved [proof] |
| decision: W2 stops at tier 2, W0 and W5 at tier 3, W2o picked at tier 5 | as predicted |

## Decision order

| tier | W0 | W5 | W1 | W2o | W2 |
|---|---|---|---|---|---|
| 1. C1–C4 | pass | pass | pass | pass | pass |
| 2. B, then B+ | pass | pass | pass | pass | **stop** (`Bplus_W2_fails`) |
| 3. A | **stop** (`A_W0_fails`) | **stop** (`A_W5_fails`) | pass | pass | — |
| 4. D | — | — | pass (`D_W1`) | pass (`D_W2o`) | — |
| 5. refusals a proved subset | — | — | — | **W2o** (`chain_W1_W2o`) | — |

Tier 6 (simplicity) is not reached. W1 remains the only candidate stated over the product's `Claim`
as it is (a remark, not a decision output) [code].

Per-control count, for information only (amendment §2: T rows refused where some record serves the
ask; C4, N-ENV and KSR-w excluded) [proof, from the cells]: W0 10 (E6, E7, Q7D, KF1, KFUN, N-NAR (ii),
KREF3, KCONV, N-REFO, N-ILL), W5 7, W1 4 (KREF3, KCONV, N-REFO, N-ILL), W2o 2 (N-REFO, N-ILL), W2 1
(N-ILL). N-ILL is counted because amendment §2's definition covers it by its terms: its ask is true
and `kconvE` serves it. It is not a correct contract refused by accident: it is C3's named fixture,
and every rule refuses it by design, by `WR`. Without it the counts are 9, 6, 3, 1 and 0.

### Sensitivity to the reading of the author's priority

The author's decision 5 gives priority to not missing a refutation (quoted in the original in
amendment §4). Three readings, one line each:

| reading of "a refutation not to miss" | tier 2 then removes | pick |
|---|---|---|
| every refutation the current rule reads, KREF3 and KCONV included | W2o and W2 (they admit KREF3, KCONV: `cell_KREF3_W2o`, `cell_KCONV_W2o`) | **W1** |
| a refutation over a range overlapping the ask (B+, as registered) | W2 (`Bplus_W2_fails`) | **W2o** |
| a refutation of a contract the required one implies (B) | none | **W2** (its refusals are a subset of W2o's, `chain_W2o_W2`) |

The first line rests on `PRef`: a record of the list that the product's query for the ask (`qR`,
W0's query for every serving record, by `qD_eq`) `Refutes` blocks admission. W1 and W0 meet it
(`post_Ref_W1`), and W2o and W2 fail it on KREF3 (`post_Ref_W2o_fails`) [proof, post hoc].

### W3r, outside the ranking

W3r is not ranked and no tier is claimed for it. Its formula is given above. Proved: `W3r_imp_W1`,
`cell_NMAX_W3r`, `post_W3r_A_fails` [proof].

## Vacuity [proof]

- Each hypothesis of A, B, B+, D and E is instantiated by a fixture: `inst_A`, `inst_B`,
  `inst_Bplus`, `inst_D`, `inst_E`.
- Each holding property has a mutant that its control kills: `kill_MC1`, `kill_MC2`, `kill_MC3`,
  `kill_Menv`, `kill_MB1`, `kill_MB2`, `kill_W2k`, `kill_MBplus`, `kill_Moverlap`, `kill_Menvrow`,
  `kill_MA1`, `kill_MA2`, `kill_MA3`, `kill_MD`.
- A fails for W0 by a proved counterexample, so A is not true of every rule.
- The truth of every ask comes from `Holds` and `not_holds_at`, never from a rule; E6's is [meas].

## Checks

`weakest/check.sh`, run from `weakest/` (Lean 4.36.0, no Mathlib):

1. Bans in the 6 Lean files of `weakest/`: no `native_decide`, `bv_decide`, line-leading `axiom`, or
   the word for an unfinished proof. Passed.
2. Everything outside `research/` unchanged against `fee578ce`. Passed.
3. Unchanged against `0437b5e9`: `PREREG-WEAKEST.md`; the parent package's Lean inputs
   (`EvidenceContracts/`, `RealizationEvidence/`, the top-level `*.lean`, `lakefile.toml`,
   `lake-manifest.json`, `lean-toolchain`); the parent's `check.sh` and `p1a-check.sh`; and
   `p1/builds/Y/Examples.lean.txt`, the transcription source of E6 and E7. The amendment unchanged
   against `7838a594`. Passed.
4. No untracked file among those inputs or in `weakest/`. Passed.
5. `lake build`: no product module compiled, product `.olean` hashes unchanged. Passed.
6. `check-axioms.py`: 256 reports accepted, axioms within `propext`, `Classical.choice`,
   `Quot.sound` (207 registered, 45 helper lemmas, 4 post-hoc theorems). The registered section of
   `Axioms.lean` equals the 207 registered names, and the whole list equals the theorems declared.
   Passed.
7. Negative control in a temporary directory: a forged `forged_weakest : W2o (toDs [krefE, krefR])
   krefReq .tested` is reported as depending on the unfinished-proof axiom and rejected by
   `check-axioms.py`. Passed.
8. The parent's checks, each once: `../check.sh` (197 reports accepted) and `../p1a-check.sh`
   (147), both unchanged since `0437b5e9` (step 3); `../p2/check.sh` (107); and `../s2set/check.sh`
   (169), run in the narrowed form of `f6af8196` (deviation 1), not as registered. All passed.

These checks establish that the stated theorems are proved; they are statements about the finite
fixtures named, except the chain, property and structural theorems, which are universal.

## Deviations

1. **Checks pinned to their inputs (experimenter's change, after the build).** At `7838a594`,
   `s2set/check.sh` failed with a clean tree: it compared the whole study directory with `42f82929`,
   so the later documents (`PREREG-WEAKEST*.md`, two README sections) broke it although its result
   could not depend on them. This study's own step 3 had the same shape, and would have broken at the
   next document commit. Both were narrowed in `f6af8196` to what the result depends on: the parent
   package's Lean inputs (its modules and Lake files) and the study's own registration files, with
   the same base commits as before. This study's step 3 also keeps, against `0437b5e9`, the guard
   the registration names (PREREG §8: the parent `check.sh` and `p1a-check.sh` are not edited) and
   the E6/E7 transcription source `p1/builds/Y/Examples.lean.txt`; the first narrowing had dropped
   them, and they were restored after the results review. `s2set/check.sh` itself is edited, so it
   runs in its `f6af8196` form, not the registered one. No Lean input, statement or registration file
   changed. After the
   change every check passed in sequence (this study's, then `check.sh` 197, `p1a-check.sh` 147,
   `p2/check.sh` 107, `s2set/check.sh` 169). Running `p2/check.sh` and `s2set/check.sh` goes beyond
   amendment §7 step 8, which names `../check.sh` and `../p1a-check.sh` only.
2. Theorem count: the registration asks for `--count 207` and for the list to equal the declared
   theorems. Both cannot hold once helper lemmas are theorems. `Axioms.lean` lists 256 (207
   registered, 45 helpers, 4 post hoc); the check verifies the 207 registered names separately.
3. `W2o_restored_ne_W0` is proved on KREF3 only; its KCONV half is refuted (post hoc
   `post_W2o_restored_KCONV`).
4. `post_W3r_A_fails` is post hoc: the prediction "W3r fails A on N-MAX" had no registered name.
5. `chain_W0_W5` is stated without the well-formed-range hypothesis the re-review response said it
   would carry. The statement is stronger; the hypothesis is not needed.
6. Placement: the chain theorems sit in `Rules.lean`; the counterexamples that need cells sit in
   `Props.lean`, which imports `Table.lean`. The negative control imports `Weakest`.
7. `post_Ref_W1` and `post_Ref_W2o_fails` are post hoc, added after the results review: they prove
   the property the first sensitivity line rests on.
8. The KSR-w cells are stated at the witness level (`W0b`, `W5b`, `W1b`, `W2ob`, `W2b` at `ksrE`),
   as amendment §3 describes the row.

## Author decisions

- Whether decision 5 ("give priority to not missing a refutation") covers overlap-only refutations
  (N-REFO) is **open**. It decides between W2o and W2.
- Whether it covers refutations of contracts the requirement does not imply (KREF3, KCONV), which
  W0 reads, is the first line of the sensitivity table; it decides for W1.
- The pick is research input. Nothing here changes the product.

## Out of scope

- Any change to the product's rule, `Claim`, or `Requirement`.
- W4 (cited from P1-a, not run here), and tier 6 (simplicity), which no tie reaches.
- The truth of E6's ask beyond the earlier measurement.
- Fixtures other than those named; no claim is made about record sets not listed.
