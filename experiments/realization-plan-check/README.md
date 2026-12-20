# realization-plan-check: a third trial of `realization-plan/check`

This is the trial that [PREREGISTRATION.md](PREREGISTRATION.md) registers. It tries the checked
plan from a need to code (`Plan.check` with a `Request`, `Plan.toRust?`, `Plan.toWgsl?`, every
refusal, and the accuracy that `Plan.toRust?_meets` / `Plan.toWgsl?_meets` give) for a need that
asks `within 2` and for one that asks exactness. It imports only `Evident` and `Evidentc`, at the
result under trial `1771018`. The preregistration was committed in `e66623c` together with the
three files of `oracle/` and nothing else, before any other file of this directory; neither
the preregistration nor `oracle/` is changed here (`check.sh` checks both).

The second trial (`experiments/realization-product-path`) stays refuted as registered. Nothing
here changes its verdict or re-judges one of its predictions.

## Overall result

**Holds, on the recorded run at the trial commit `6ac5be0`, with a clean working tree:** every critical
prediction (H1-H6, H8-H11, the critical clause of H13) holds as worded, for every case it names;
every control that serves them is caught (N1, N2, N4, N5, N6, N7); the reuse conditions R1-R4
hold; H5 holds. The non-critical H7 and H12 hold too, and so does the non-critical part of H13
(no further kind of glue).

The run log is [results/6ac5be0.log](results/6ac5be0.log), the run at the trial commit
`6ac5be0` with a clean working tree for this directory and its unit. The three runs of
`check.sh`, in order (see "Deviations ..." below): the first stopped at the lint step; the
second ran on `HEAD` `e66623c` with these files uncommitted and passed; the third, at
`6ac5be0`, is the recorded one. The second and the third differ only in the header line on the
working tree, the commit that R4 names, and one `W-readme` lint warning (no README yet in the
second). The public independent review that the preregistration asks for after the run accepted it
with fixes and found the verdict supported
([review](https://github.com/kamiazya/takakazu/pull/835#issuecomment-7884627938)); its
findings, all on this README, are applied.

## Commits and versions

| What | Value |
|---|---|
| Result under trial | `17710181a6e677fce05ec6b1340d617db38817f1`; the seven blobs equal at `HEAD` and at `1771018` (log lines 9-16) |
| Preregistration and oracle | `e66623c` (`git log --diff-filter=A -- PREREGISTRATION.md`) |
| Run (recorded) | `6ac5be0`, clean working tree for this directory and its unit (log lines 2-4) |
| Lean | `leanprover/lean4:v4.36.0` (no mathlib, no git dependency) |
| rustc | 1.97.1 (`RUSTUP_TOOLCHAIN=1.97.1`, `--edition=2021 -Dwarnings -O`) |
| naga-cli | 30.0.2 |
| Python | 3.13.18, run as `python3 -I` |
| Oracle SHA-256 | as pinned: `oracle.py` `4266ad42...`, `SPEC.md` `c7580600...`, `selftest.sh` `9d1ffff1...` (log lines 17-21) |

## Reproduce

```sh
cd experiments/realization-plan-check
RUSTUP_TOOLCHAIN=1.97.1 LEAN_NUM_THREADS=1 ./check.sh
```

`check.sh` runs the second trial's `check.sh` as well (R4), so it needs everything that one
needs. Outputs go to the ignored `out/` and `.lake/` of each directory.

## Files

| File | Role |
|---|---|
| `PlanCheck/Fixture.lean` | the fixture: literals `L_direct`, `L_split`, `L_fixed`; needs; fits and plans (`pDexact`, `pSexact` new); bounds `bT`, `bExact`; metrics, claims, profiles, candidates, `Q1`, `Q2`, `Q4`, requests; glue G1-G4 |
| `PlanCheck/Plans.lean` | H1-H4, H8-H11: guards and theorems |
| `PlanCheck/Selection.lean` | H12: guards and `p0_profile` |
| `Main.lean` | the emitter, run with `lake env lean --run Main.lean <plan>` or `literal <name>` |
| `Axioms.lean` | `#print axioms` of the 21 theorems of the registered files |
| `controls/N4.lean`, `controls/n4.py` | N4: one changed copy per guard of H1, H2, H8-H11; the script checks the pairing and writes one file per control |
| `controls/N5.lean` | N5: the term of `pD_rust_meets` at the exact statement |
| `controls/n1.py` | N1: writes the changed copies of the run of `pD` |
| `controls/fixed_formula.rs` | N2: the formula of `fixed`, written in Rust by the trial |
| `driver.rs` | test harness: prints `x scale(x)` for `x = 0..=65536` |
| `check.sh`, `ci.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the run and the build |
| `oracle/` | the oracle, written blind by another author; registered, not edited |

There is no `PostHoc.lean`: nothing post hoc was stated in Lean.

## Proved, evaluated, measured, reused

These four kinds are kept apart; a guard, a measurement or a reused theorem is not called a
proof of this trial.

- **Proved (kernel), this trial: 21 theorems**, all printed by `Axioms.lean` and accepted by
  `scripts/check-axioms.py check --count 21` with only `propext`, `Classical.choice`,
  `Quot.sound` (log lines 3354-3396; `fitD`, `fitS`, `fitDexact`, `fitSexact` use `propext` and
  `Quot.sound` only). `check.sh` also checks that the theorems declared in `PlanCheck/*.lean`
  are exactly those printed. Registered (17): `fitD`, `fitS`, `fitF`, `fitDexact`, `fitSexact`,
  `pD_rust_meets`, `pS_rust_meets`, `pF_wgsl_meets`, `pDexact_rust_meets`,
  `pSexact_rust_meets`, `pS_no_claim`, `pS_tested`, `pS_narrow`, `pF_no_claim`, `pF_tested`,
  `pF_narrow`, `p0_profile`. Further theorems a registered file needs (4, under H1): `cD_built`,
  `cS_built`, `cF_built`, `cD2_built`, that the candidate builder's fallback is not taken.
  Post hoc: 0.
- **Reused (kernel, second trial): 9 theorems**, counted apart: `fixed_not_fit_exact`,
  `fixed_not_fit_rustOnly`, `pD_no_claim`, `pD_tested`, `pD_narrow`, `pD_further_missing`,
  `pD_further_narrow`, `pD_site_unavailable`, `pD_invalidName`. In `results/f685c4d.log` of the
  second trial: lines 3293, 3294, 3306-3312. Re-checked in place (R4) in this run: log lines
  90-98 (lines 3293, 3294, 3306-3312 of the re-run's output). Each with `propext`,
  `Classical.choice`, `Quot.sound`. Their scope is the second trial's constants
  (`ProductPath.pD`, ...) at `1771018`, which this fixture re-declares with the same values.
- **Evaluated (`#guard`, compiled code): 63 guards**, 58 for H1, H2, H8-H11 and 5 for H12.
  A failing guard fails the build; the build passed (log line 3347).
- **Measured**: H5, H6, H7, N1, N2, N6, N7, in the run log.

## Predictions

| H | Result | Kind | Evidence |
|---|---|---|---|
| H1 (C) | holds | evaluated | 15 guards, `Plans.lean` 63-96: for `pD`, `pS`, `pF` the requirement that `Plan.claimRequirement Rp p l bT c` gives equals, field by field (`claim`, `required`, `subject`, `domain`), the literal form with `"rust: " ++ L_direct`, `"rust: " ++ L_split`, `"wgsl: " ++ L_fixed`; and its subject equals that of `cD`, `cS`, `cF`. The SHA-256 of the three literals as the emitter prints them from the source equals the pinned values (log 3420-3422). N4: 15 of 15 caught |
| H2 (C) | holds | evaluated, measured | 20 guards, `Plans.lean` 98-143: `Plan.check Rp K A` is `.ok` for `pD`, `pS`, `pF`, `pDexact`, `pSexact`; the texts equal `L_direct` (`pD`, `pDexact`), `L_split` (`pS`, `pSexact`), `L_fixed` (`pF`); the literals equal `directRust`, `splitRust`, `fixedWgsl`; `Q1`, `Q4`, `Q2` choose `direct`, `split`, `fixed` and lead to those texts; a `tested` claim passes under `Rt`. `sha256sum -c` of the five emitted texts: OK (log 3423-3427). N4: 20 of 20 caught |
| H3 (C) | holds | proved | `pD_rust_meets`, `pS_rust_meets`, `pF_wgsl_meets` (`Plans.lean` 149-168), each the single term `Plan.toRust?_meets h x hx` / `Plan.toWgsl?_meets h x hx`, at the statement `∃ w, f.eval [x] = some w ∧ w.toNat ≤ scale x.toNat + 2 ∧ scale x.toNat ≤ w.toNat + 2`. N5 caught: the same term at the exact statement for `pD` fails with one type mismatch (log 3398-3408) |
| H4 (C) | holds | proved (+ reused premise) | `fitDexact`, `fitSexact` (`Fixture.lean` 70-77), plans `pDexact`, `pSexact`; `pDexact_rust_meets`, `pSexact_rust_meets` (`Plans.lean` 174-187), each the single term `Plan.toRust?_meets h x hx`, at `∃ w, f.eval [x] = some w ∧ w.toNat = scale x.toNat`. No plan of `fixed` over `needExact`: reused `fixed_not_fit_exact` |
| H5 (C) | holds | measured | the three SHA-256 equal the pinned values; `git diff --quiet e66623c HEAD -- oracle/ PREREGISTRATION.md` and the same against the working tree hold; `oracle/` holds exactly the three files; `oracle/selftest.sh`, unchanged: 12 cases, `SELFTEST OK` (log 17-48). N7 caught (log 49-50) |
| H6 (C) | holds | measured | the four emitted Rust texts, compiled with `driver.rs`, run on `0..=65536`, judged by the oracle at the need's accuracy: `pD` and `pS` with `within:2`, `pDexact` and `pSexact` with `exact`; each `65536 of 65536 inputs of the need meet` its accuracy, exit 0, last line `PASS` (log 3428-3452). At `65536`, outside the need, each gives `45875`, reported `equal`, not judged. N1 (10 cases, log 3453-3529) and N2 (4 cases, log 3530-3582) give the verdicts expected |
| H7 | holds | measured | naga-cli 30.0.2 on the WGSL text of `pF`: `Validation successful`. **Validated, not executed**: no GPU or software run; the oracle was not run on WGSL. The only statement about its values is `pF_wgsl_meets`, about the syntax tree. N6 caught: `45875.0` rejected (exit code 1) |
| H8 (C) | holds | evaluated | 5 guards, `Plans.lean` 189-205: the id of `direct` about `L_split`; the id of `split` about `L_direct`; `L_direct` with a trailing space; on `pF` the prefix `rust: `; the text generated under `scale2`: each refused with exactly `[unmetAssurance (claimRequirement ...)]`. N4: 5 of 5 caught |
| H9 (C) | holds | proved, evaluated, reused | new theorems `pS_no_claim`, `pS_tested`, `pS_narrow`, `pF_no_claim`, `pF_tested`, `pF_narrow` (`Plans.lean` 216-234); reused `pD_no_claim`, `pD_tested`, `pD_narrow`; 9 guards on the refusal lists (`Plans.lean` 236-259). N4: 9 of 9 caught |
| H10 (C) | holds | evaluated, reused | 4 guards, `Plans.lean` 261-277: `Rf.further` is `[nowrap]`; `Rf` with the right claim only is refused with exactly `[unmetAssurance nowrap.requirement]`; with `scale.nowrap` over `[0, 65535]` passes; over `[0, 100]` refused. Reused `pD_further_missing`, `pD_further_narrow`. N4: 4 of 4 caught |
| H11 (C) | holds | evaluated, reused | 5 guards, `Plans.lean` 279-295: `[siteUnavailable .rust]`, `[siteUnavailable .wgsl]`, `[siteMismatch .rust .wgsl]`, `[siteMismatch .wgsl .rust]`, `[invalidName "sc-ale"]`. Reused `pD_site_unavailable`, `pD_invalidName`. `notLowerable`: not exercised. N4: 5 of 5 caught |
| H12 | holds | evaluated, proved | 5 guards, `Selection.lean` 26-35: the record of `selectWith P0 Q1` on the candidates with no claims has `profile = some []`, and `considered`, `excluded`, `comparison`, `decision` each equal to those of `selectWith Pcommon Q1 cands`; theorem `p0_profile` (instance of `selectWith_profile`). Backs no unit; changes nothing of the second trial |
| H13 | holds (critical clause and the rest) | judged, git | `check.sh` lists the files changed or added since `e66623c` (working tree included): all under `experiments/realization-plan-check/` or `governance/units/realization-plan-check/package.json`; `experiments/realization-product-path/` unchanged (log 102-103). Glue: below |

H6 and H8-H11 use the second trial's fixture values; no prediction was evaluated on another
value than the registered one.

## Reuse conditions

| Condition | Result | Evidence |
|---|---|---|
| R1 seven blobs | holds | equal at `HEAD`, at `1771018` and in the working tree (log 9-16) |
| R2 second trial's sources unchanged since `f685c4d` | holds | `git diff --quiet f685c4d HEAD` and against the working tree, for `ProductPath`, `ProductPath.lean`, `Axioms.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` (log 51-52) |
| R3 committed log reports the build and the axiom check | holds | `results/f685c4d.log` (from `HEAD`): `Build completed successfully (128 jobs).` at line 3251 ends the trial's build step; `check-axioms: 30 reports accepted` at line 3314; the nine reused theorems accepted (log 53-68) |
| R4 re-run in place | holds | `bash ../realization-product-path/check.sh`, unchanged: exit code 0, `All realization-product-path checks passed.`; its axiom report lists the nine reused theorems with the three standard axioms only; `git status --porcelain` is the same before and after, and empty for that directory; its outputs are only its ignored `.lake/` and `out/` (log 69-101). Of that run only the build and the axiom check are evidence here |

## Two coverages

### (a) Input coverage (measured)

| Text (plan) | Accuracy passed to the oracle | Inputs `0..=65535` | `65536` (outside the need) |
|---|---|---|---|
| `L_direct` from `pD` | `within:2` | 65,536 of 65,536 meet | 45875, `equal`, not judged |
| `L_split` from `pS` | `within:2` | 65,536 of 65,536 meet | 45875, `equal`, not judged |
| `L_direct` from `pDexact` | `exact` | 65,536 of 65,536 meet | 45875, `equal`, not judged |
| `L_split` from `pSexact` | `exact` | 65,536 of 65,536 meet | 45875, `equal`, not judged |
| `L_fixed` from `pF` (WGSL) | none | none: validated by naga, not executed | none |

### (b) Requirement and refusal coverage

| Condition | Expected | Observed | Kind | H |
|---|---|---|---|---|
| requirement on the chosen claim, against the literal | equal in every field | equal | guard | H1 |
| right claim, proven / tested under `Rt` | code | code | guard | H2 |
| need asks `within 2` | theorem gives `within 2`, not exactness | as expected; N5 caught | theorem | H3 |
| need asks exactness | theorem gives exactness | as expected | theorem | H4 |
| need asks exactness, realization only within 2 | no plan | `fixed_not_fit_exact` | reused | H4 |
| oracle at the need's accuracy | accepts every product run | 4 of 4 accepted | measured | H6 |
| other code, other id, other site prefix, other name, whitespace | `unmetAssurance` | as expected | guard | H8 |
| no claim, too weak, too narrow (`pD`, `pS`, `pF`) | refused | as expected | theorem (`pS`, `pF`), reused (`pD`), guard (all nine) | H9 |
| further requirement unmet / met / too narrow | refused / code / refused | as expected | guard, reused | H10 |
| site unavailable / wrong target / invalid name | `siteUnavailable` / `siteMismatch` / `invalidName` | as expected | guard, reused | H11 |
| frontend refuses the lowering | `notLowerable` | not exercised | - | H11 |
| WGSL accepted by naga | validated, not executed | validated | measured | H7 |

## Negative controls

| Control | Serves | Result |
|---|---|---|
| N1 | H6 | the 8 cases that must be rejected are rejected (exit 1, last line `FAIL`): line 32768 missing, line 100 duplicated, lines 10 and 11 swapped, an extra line `65537 45875`, the line of 65536 removed, +3 at 1000 under `within:2`, +1 at 1000 under `exact`; the value at 65536 set to 0 is accepted and reported `differs`; the positive controls +2 and +1 at 1000 under `within:2` are accepted |
| N2 | H6 | `L_direct` with `6u32`: rejected under `within:2` and `exact`; the formula of `fixed` in Rust: accepted under `within:2` (65,536 of 65,536), rejected under `exact` (55,706 of 65,536) |
| N3 | H8-H11 | the wrong subject, id, site, level, range, further and name cases are the guards of H8-H11 themselves; all refused as stated |
| N4 | H1, H2, H8-H11 | 58 guards, 58 controls, one file each, each elaborated alone; each fails with exactly one error, the failed guard (log 3409-3418). Per prediction: H1 15/15, H2 20/20, H8 5/5, H9 9/9, H10 4/4, H11 5/5. `controls/n4.py` also checks that each control keeps the value under test (left of `==`) and changes the expected value |
| N5 | H3 | fails to elaborate with one `Type mismatch` |
| N6 | H7 | naga rejects `45875.0` (exit 1) |
| N7 | H5 | a copy of `oracle.py` with one byte changed fails the hash check |

## Glue (H13)

The same kinds as the second trial, G1-G4, all in `PlanCheck/Fixture.lean`, lines of code
without doc comments:

| Glue | Declaration | Lines |
|---|---|---|
| G1 metric values | `vD`, `vS`, `vF` (102, 104, 106) | 3 |
| G2 rename / empty profile | `renamed` (128), `P0` (140) | 2 |
| G3 candidate builder with `Plan.code?` and `subject` | `candidate` (147-150), `built` (155-158) | 8 |
| G4 from the chosen name to plan and lowering | `chosenName` (202-205), `rustOf` (209-214), `wgslOf` (217-222) | 16 |

Total 29 lines. `pDexact` and `pSexact` add no glue: they are inputs of the use like the other
plans. Not counted as glue, because they only read results for the comparisons of the trial:
the harness of `Plans.lean` (`refusalsOf`, `isOk`, `rustText`, `wgslText`, `reqOf`, `unmet`)
and `rustPath` / `wgslPath`, which compose `selectWith` with G4 as in the second trial.

## Deviations from the second trial's layout, and choices of implementation

- The emitter is not a linked executable: `Main.lean` runs with `lake env lean --run`. A linked
  executable of this package takes about 120 MB of disk, which the machine of the run did not
  have to spare next to the second trial's (R4). The preregistration does not fix the form of
  the emitter.
- `pS_tested` and `pS_narrow` use `decide +kernel` where the other theorems use `decide`: the
  elaborator's evaluation reached the default recursion depth on the claim about the text of
  `split`. `decide +kernel` leaves the evaluation to the kernel, as the preregistration says
  ("`Plan.admits` decided by the kernel"); it adds no axiom (`check-axioms` above).
- Only `Q1`, `Q2`, `Q4` of the second trial's quality requirements are declared, the ones that
  lead to a plan (H2) and the one of H12; they have the second trial's values.
- Three runs, in order. (1) On `e66623c` with the files uncommitted, it stopped at the lint step
  on a finding of `check.sh` itself (`E-reach`: in the R1 step a path to the repository root
  built from a variable); `check.sh` was changed to change directory to the root first there.
  Every step this run reached had passed. (2) On `e66623c` with the files uncommitted: passed.
  (3) At `6ac5be0`, clean working tree: passed; this is the recorded run
  (`results/6ac5be0.log`). Runs (2) and (3) differ only in the header line on the working tree,
  the commit that R4 names, and one `W-readme` lint warning. No prediction, control or
  expected value was changed between the runs.

## Method notes

- `check.sh` requires `PREREGISTRATION.md` to be byte-identical to `e66623c` (`git diff --quiet`
  against that commit and against the working tree). An amendment appended under "Amendments",
  which the preregistration permits, would therefore stop the run as "H5 incomplete". No
  amendment was made.
- R2 does not list the second trial's `check.sh`, which R4 runs. It was checked by hand:
  `git diff --name-status f685c4d HEAD -- experiments/realization-product-path` lists only
  `M README.md` and the rename `results/a033987-uncommitted.log` to `results/f685c4d.log`
  (similarity 99%); `git diff --quiet f685c4d HEAD -- experiments/realization-product-path/check.sh`
  succeeds, and the working tree of that directory equals `HEAD`.
- Of the declarations of the preregistered correspondence table, `Plan.check_ok_iff` is used
  only inside the proof of `Plan.toRust?_meets` / `Plan.toWgsl?_meets` (and of the theorems those
  rest on), not by this trial's own statements; `Plan.check_refused_further`,
  `Plan.check_refused_site` and `Plan.check_invalidName` are reached only through the reused
  theorems of the second trial (`pD_further_missing`, `pD_further_narrow`,
  `pD_site_unavailable`, `pD_invalidName`).

## Not established

- **Execution of WGSL**: the WGSL text is validated by naga, not executed; nothing here is
  evidence of its runtime agreement with the model.
- **The printed text against the theorems**: H3 and H4 are about `f.eval` on the syntax tree.
  That the printed Rust text, compiled by rustc, computes the same is measured only for the four
  texts on the 65,537 inputs, with rustc 1.97.1 on x86_64; no printer or compiler is proved.
- **Guards** are evaluated by compiled code (Lean's compiler and interpreter are trusted), not
  by the kernel.
- **The oracle's independence** rests on the preregistration's account of how it was written;
  the trial can check only that its files are the registered ones and unchanged.
- **`notLowerable`** is not exercised.
- **The value at 65536** is recorded, never judged.
- **Reused theorems** are about the second trial's constants, re-checked by the kernel in
  place (R4); they say nothing about `pS`, `pF`, `pDexact`, `pSexact`.
- **Other units**: this trial is no evidence for `computation-realization/relation`,
  `computation-quality/requirement` or `realization-selection/select`; H12 backs no unit.
- **Runtime cost or speed**, targets other than Rust and WGSL, and the features of newer draft
  pull requests are out of scope.
- **The public independent review** did not rebuild or rerun the trial: it took the log as recorded, and the oracle's blind authorship cannot be checked from the repository.
