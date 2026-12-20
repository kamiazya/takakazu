# Preregistration: the checked plan from a need to code, a third trial for `realization-plan/check`

Date: 2026-12-20. This file is committed together with exactly three other files,
`oracle/oracle.py`, `oracle/SPEC.md` and `oracle/selftest.sh` of this directory (the independent
oracle, see "The independent oracle"), and with nothing else, before any other file of `experiments/realization-plan-check/` exists and before
any outcome is evaluated. The README of the trial names that commit, so a reviewer can check from
history that no other file of this directory precedes it. Later edits are only appended under
"Amendments".

## Purpose and relation to the second trial

This trial serves the incubation of one unit only: **`realization-plan/check`**
(`Evidentc.Realization.Plan`, with `Evidentc.Realization.Examples` and
`Evidentc.Realization.Negative`), on route 3 (incubation on a branch with a draft pull request,
`docs/placement-policy.md`, [Destinations](../../docs/placement-policy.md#destinations)). It is
the third trial of that unit's predictions; the second trial
(`experiments/realization-product-path`, preregistered in `a033987`, run at `f685c4d`, README
revised in `b29f55d`) tried them as P13-P20.

**The second trial stays refuted as registered.** Its critical prediction P14 failed as worded,
and its verdict is final. Nothing in this trial changes that verdict, re-judges a prediction of
the second trial, or turns it into a success, whatever this trial's result is. The directory
`experiments/realization-product-path/` is not edited. Where this trial revises a prediction of
the second, the revision is a new prediction with its own falsifier, judged only on this trial's
run.

This trial is evidence for the rows of the correspondence table below and for no other unit. In
particular it is no evidence for `computation-realization/relation`,
`computation-quality/requirement` or `realization-selection/select`: it uses `Fit`, `selectWith`
and `Quality.Requirement` only to reach the plan, as the second trial did, and their results stay
those of the second trial.

## Correspondence: what the trial exercises

| Unit (module) | Feature exercised | Named declarations used or instantiated | Predictions |
|---|---|---|---|
| `realization-plan/check` (`Evidentc.Realization.Plan`, with `Examples`, `Negative`) | the requirement on the chosen claim, `Plan.check` with requests, success and every refusal, Rust and WGSL output, and the accuracy that `Plan.toRust?_meets` / `Plan.toWgsl?_meets` give as a function of the need | `Plan`, `Request`, `Further`, `Plan.code?`, `Plan.claimRequirement`, `Plan.check`, `Plan.toRust?`, `Plan.toWgsl?`, `Refusal` (all five), `Plan.check_ok_iff`, `Plan.check_refused`, `Plan.admits`, `Plan.check_refused_further`, `Plan.check_refused_site`, `Plan.check_invalidName`, `Plan.toRust?_meets`, `Plan.toWgsl?_meets`, `subject` | H1-H11, H13 |

H12 serves no unit: it checks the classification of a finding of the second trial (see
"The `P0` clause of the second trial's P12").

From `Examples` the trial takes only the model, the three realizations and their lowerings (see
Fixture). That use is outside code using the result; it does not count as a trial of `Examples`
itself.

## Questions

1. **Primary.** For a plan whose need asks accuracy `a`, does the checked path (`Plan.check`,
   `Plan.toRust?`, `Plan.toWgsl?`) return code exactly when the right claim is present, refuse
   with the stated refusal otherwise, and give code that, by the kernel, meets accuracy `a`
   (and, for the Rust, agrees at accuracy `a` with an oracle written blind on every input of
   the need)?
2. **Secondary.** Do the corrections of method that the independent review of the second trial
   asked for (listed under "Review findings of the second trial and how this trial answers them")
   change any observation of the second trial that is reused here?

## Fixed commits and versions

- Result under trial: `17710181a6e677fce05ec6b1340d617db38817f1` (`1771018`), the same as in the
  second trial. Route 3: the branch `claude/realization-trial-plan-check`, created from `b29f55d`,
  with a draft pull request. Blobs (first 12 hex digits of `git rev-parse <commit>:<path>`), equal
  at `1771018` and at `b29f55d`: `std/Evident/Computation/Realization.lean` `75afe0243beb`,
  `std/Evident/Computation/Quality.lean` `c73e54cf33df`, `Evidentc/Realization/Plan.lean`
  `a418474b667c`, `Evidentc/Realization/Select.lean` `c6171476d985`,
  `Evidentc/Realization/SelectControls.lean` `a698571d16d7`,
  `Evidentc/Realization/Examples.lean` `35389fd742cc`, `Evidentc/Realization/Negative.lean`
  `a9c191573793`. None is edited. `check.sh` prints these blobs at the run commit and fails if
  one differs.
- Versions: Lean `leanprover/lean4:v4.36.0`; `rustc` 1.97.1 (`RUSTUP_TOOLCHAIN=1.97.1`, `-O`,
  `--edition=2021`, `-Dwarnings`); naga-cli 30.0.2; `python3` run as `python3 -I` (version
  printed in the log). No mathlib, no git dependency; `lake-manifest.json` committed.
- Oracle, committed with this file (see "The independent oracle"), SHA-256:
  `oracle/oracle.py` `4266ad42039f5e671dbf194e1c4406b1625fa05bb801b2943728bcd867158cad`,
  `oracle/SPEC.md` `c7580600e9630ddf5884758feb1198363bcffad059f5e9e69722b72e319412ac`,
  `oracle/selftest.sh` `9d1ffff1b923ea5006eb7de29a4aa97f4f5ca61f5832291334460e02d71398b9`.

## The independent oracle (fixed first)

The second trial's P19 required an oracle "written without reading the Lean development", and
that condition was not met. This trial fixes the oracle's definition and its verification before
anything else of the trial exists.

- **What it is.** The three files of `oracle/`: `oracle.py` (the oracle), `SPEC.md` (its
  author's statement of what it does) and `selftest.sh` (its self-test). They were written by an
  author other than the author of the trial, who was told not to open any file of the
  repository, and in particular no Lean or Rust file, and who therefore read neither the Lean
  development, nor the Rust or WGSL texts, nor the files of the second trial, nor this
  preregistration. That author received only the following text, quoted verbatim:

  > - The model is the function scale(x) = floor(7 * x / 10) on natural numbers.
  > - The need covers inputs 0 <= x < 65536 (the 16-bit unsigned range). Inputs are 32-bit unsigned (u32) in the implementations under test; outputs are u32.
  > - Two accuracy levels may be asked: "exact" (the output must equal scale(x)) and "within d" for a natural d (|output - scale(x)| <= d).
  > - An implementation under test is a program that reads, from standard input, nothing, and prints one line per input x = 0, 1, ..., 65536 (65,537 lines), in that order, each line being exactly "x y" where y is its output for x, decimal, separated by one space. (65536 is outside the need; it is reported, not judged.)

  The author wrote the self-test, 12 cases, all passing, before this commit.
- **Its interface, as `SPEC.md` fixes it.** `python3 -I oracle/oracle.py --accuracy
  exact|within:<d> --name <label> < run.txt`, the run on standard input. Exit 0 only when all
  65,536 inputs of the need meet the accuracy and the format is exact (exactly 65,537
  well-formed lines in order, `y` in u32 everywhere); exit 1 otherwise; exit 2 for a usage
  error. The report prints `<label>: <k> of 65536 inputs of the need meet <accuracy>`, the value
  at `65536` (recorded, never judged by value, but its line must be present and well-formed),
  and `<label>: PASS` or `<label>: FAIL` last. Where this preregistration and `SPEC.md` describe
  the oracle differently, `SPEC.md` governs the interface, and this preregistration governs what
  the trial predicts.
- **Fixed after this commit.** None of the three files may change after this commit.
  `check.sh` computes the three SHA-256 values at the run and compares them with the values
  above, and checks `git diff --quiet <C> HEAD -- oracle/`, where `<C>` is the commit that added this file
  (`git log --diff-filter=A --format=%H -- PREREGISTRATION.md`). A difference stops the
  run before any product code is judged.
- **How the trial uses it.** Unchanged, as above, on the run of each Rust text the product
  returned, with `--accuracy` equal to the accuracy of the need of the plan that returned the
  text: `within:2` for the plans over `needTrial`, `exact` for the plans over `needExact`. The
  trial never passes an accuracy other than the need's for a product text; the controls under
  "Negative controls" that pass another accuracy say so. A run counts as accepted when the exit
  code is 0 and the last line is `<label>: PASS`, and as rejected when the exit code is 1 and
  the last line is `<label>: FAIL`; any other outcome is a malfunction of the oracle.
- **Its self-test is part of the registered method.** Before any run is judged, `check.sh` runs
  `oracle/selftest.sh` unchanged and requires it to pass all 12 cases. A failing self-test makes
  H5 and H6 incomplete (not refuted): the oracle may not be repaired within this trial.
- **Who may read what.** The trial's author may read the files of `oracle/` once they are
  committed, but writes nothing that the oracle reads except the runs. The oracle's author takes
  no part in writing the trial's Lean, Rust, driver or `check.sh`.

## Fixture

Written by the trial in its own namespace, importing only `Evident` and `Evidentc`. The values
of the second trial's fixture are kept, re-declared here (the package of the second trial is not
imported or built). New items are marked *new*.

- **From `Examples`:** the model `scale x = 7 * x / 10`; `direct` (`x * 7 / 10`, Rust, exact for
  `7x < 2^32`), `split` (`x / 10 * 7 + x % 10 * 7 / 10`, Rust, exact on every word), `fixed`
  (`(x * 45875) >>> 16`, WGSL, within 2 below `65536`); `directLowering`, `splitLowering`,
  `fixedLowering`. From `Plan`: `wordInterface`, `wordConvention` (the second trial's README
  found that these are declared in `Plan`, not `Examples`).
- **Needs:** `needTrial`: `wordInterface`, inputs `a < 65536`, accuracy `.within 2`, sites Rust
  and WGSL. `needExact`: the same with `.exact`. `needRustOnly`: `needTrial` with sites Rust only.
- **Plans:** `pD`, `pS`, `pF : Plan scale needTrial` choosing `direct`, `split`, `fixed`.
  *New:* `pDexact`, `pSexact : Plan scale needExact` choosing `direct`, `split`. There is no
  plan of `fixed` over `needExact` (`fixed_not_fit_exact`, reused, see "Reuse"). Bounds: `bT`
  over `needTrial` and *new* `bExact` over `needExact`, each one interval `[0, 65535]`.
- **Input range:** the need's inputs are the 65,536 words `0..=65535`; `65536` is the boundary
  just above, outside the need.
- **Literal texts (the independent anchor, *new* as anchors).** The texts an issuer examined,
  written in the trial's source as string literals and here, without the final newline:

  ```text
  L_direct = pub fn scale(x: u32) -> u32 {\n    x.wrapping_mul(7u32) / 10u32\n}
  L_split  = pub fn scale(x: u32) -> u32 {\n    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)\n}
  L_fixed  = fn scale(x: u32) -> u32 {\n    return (x * 45875u) >> 16u;\n}
  ```

  (`\n` is a newline.) SHA-256 of each literal followed by one newline, as the emitter prints it:
  `L_direct` `f1a53c952cd3e61fcfea6bb5c5edaa633ea2eb2d958b130d587151f63b35e43b`, `L_split`
  `a993ce48a65d77467576ff549671d0beb91a0817357d1d9c60cbd7242c7da20b`, `L_fixed`
  `35a9de966286c41573b35d379906ebd29defff63415cdea5a3bf31f05e167475`. These are fixed by this
  commit; they are not computed from a product call of this trial.
- **Metrics, candidates, profiles, quality requirements:** as in the second trial (`maxError`,
  `divisions`, `inputBits`; `cD`, `cS`, `cF` built with `Plan.code?` and `subject`; `Pcommon`,
  `P0`; `Q1`-`Q6`), used only to reach the chosen plan (`Q1` chooses `direct`, `Q4` `split`,
  `Q2` `fixed`) and for H12. The names `Q1`-`Q6` are the second trial's quality requirements,
  which is why the predictions of this trial are numbered H1, H2, ...
- **Claims** `K`: for each realization, `proven`, its own id (`scale.direct.realizes`, ...),
  subject `subject site L` with the literal of its text, domain `x ∈ [0, 65535]`.
- **Requests:** `Rp` = proven, no further; `Rt` = tested, no further; `Rf` = `Rp` with one
  `Further`: claim `scale.nowrap`, proven, subject `"scale"`, domain `x ∈ [0, 65535]`. Sites
  `A` = `[.rust, .wgsl]`. Function name `"scale"`.

## Predictions

"Guard" is a `#guard` evaluated by compiled code; "theorem" is checked by the kernel. Each
prediction is falsified by the observation after "Falsified if". (C) marks critical ones. The
trial-2 prediction each revises, re-runs or reuses is in brackets. "Re-run" means checked again
by this trial's own code; "reused" means taken from the second trial's run under the conditions
of "Reuse", not checked again.

- **H1 (C) Requirement ↔ chosen candidate, with an independent anchor [revises P13].** For the
  code `c` that `Plan.code? p l "scale"` returns, `Plan.claimRequirement Rp p l bT c` equals, in
  every field (guard, each field compared on its own):
  `{claim := "scale.direct.realizes", required := .proven, subject := some ("rust: " ++ L_direct),
  domain := some ⟨[("x", ⟨0, 65535⟩)]⟩}` for `pD`, the same with `split` / `L_split` for `pS`,
  and with `fixed`, `"wgsl: "`, `L_fixed` for `pF`. The expected subject is written from the
  literal, not computed by `Plan.code?` or `subject`. Separately (guard), that subject equals
  the subject of the candidate `cD` (resp. `cS`, `cF`) that the selection read. The second
  trial compared only the latter, with values computed by the same product calls. Falsified if
  any field differs from the literal form, the selection's subject differs, or the SHA-256 of an
  emitted literal (H2) differs from the value pinned above.
- **H2 (C) Success and texts [re-runs the success clauses of P14].** With the claims `K`:
  `Plan.check Rp K A` is `.ok` for `pD`, `pS`, `pF`, `pDexact` and `pSexact` (for the last two
  with `bExact`). `Plan.toRust?` returns for `pD` and `pDexact` a text equal to `L_direct`, for
  `pS` and `pSexact` to `L_split`; `Plan.toWgsl?` for `pF` to `L_fixed` (guards; and each equal
  to `Examples.directRust`, `splitRust`, `fixedWgsl`). Through the selection, `Q1`, `Q4` and
  `Q2` lead to the texts of `pD`, `pS` and `pF`. A `tested` claim of `direct` passes under `Rt`.
  The emitter prints each of the five texts from its own plan, and `sha256sum -c` matches each
  with the pinned value of its literal. Falsified if a right claim is refused, a returned text
  differs from its literal, or a hash differs.
- **H3 (C) Accuracy `within 2` for a need that asks `within 2` [revises the theorem clause of
  P14, case A].** For the plans over `needTrial`, the theorems `pD_rust_meets`, `pS_rust_meets`
  (from `Plan.toRust?_meets`) and `pF_wgsl_meets` (from `Plan.toWgsl?_meets`) state: for every
  `x` with `x.toNat < 65536`, the returned function `f` has `f.eval [x] = some w` with
  `w.toNat ≤ scale x.toNat + 2 ∧ scale x.toNat ≤ w.toNat + 2`. Each proof is the single term
  `Plan.toRust?_meets h x hx` (resp. `Plan.toWgsl?_meets`), with no other step. Falsified if
  one does not elaborate as stated by that term, **or** if the same term elaborates at the
  exact statement `w.toNat = scale x.toNat` for `pD` (control N5): the theorem must give what
  the need asks, and only that.
- **H4 (C) Exactness for a need that asks exactness [revises the theorem clause of P14, case
  B].** `Fit needExact direct` and `Fit needExact split` exist (theorems `fitDexact`,
  `fitSexact`), so `pDexact` and `pSexact` exist; the theorems `pDexact_rust_meets` and
  `pSexact_rust_meets` state, for every `x` with `x.toNat < 65536`,
  `∃ w, f.eval [x] = some w ∧ w.toNat = scale x.toNat`, each by the single term
  `Plan.toRust?_meets h x hx`. No exact statement is made for `fixed`, which has no plan over
  `needExact` (`fixed_not_fit_exact`, reused). Falsified if a fit, a plan or one of the two
  theorems does not elaborate as stated by that term.
- **H5 (C) The oracle is the registered one and passes its self-test [revises the method of
  P19].** At the run, the SHA-256 of `oracle/oracle.py`, `oracle/SPEC.md` and
  `oracle/selftest.sh` equal the values above, all three are unchanged since this commit, and
  `oracle/selftest.sh` passes its 12 cases. Not judged as
  falsified: if it fails, H5 and H6 are incomplete (see "Verdict").
- **H6 (C) Rust, compiled and run, against the oracle at the need's accuracy [revises the
  outcome of P19].** Each of the four Rust texts that the emitter printed (for `pD`, `pS`,
  `pDexact`, `pSexact`) is compiled by `rustc` 1.97.1 with a driver that prints `x f(x)` for
  `x = 0..=65536`, and the run is judged by the oracle: with `within:2` for `pD` and `pS`, with
  `exact` for `pDexact` and `pSexact`. Expected: the oracle accepts each of the four runs, with
  `65536 of 65536 inputs of the need meet` its accuracy; at `65536`, outside the need, each
  function gives `45875` (`floor(7 * 65536 / 10)`), reported `equal` and not judged by value (a
  difference there is a finding). Falsified if the oracle, having passed H5,
  rejects a run of a product text.
- **H7 WGSL, validated, not executed [re-runs P20].** The text `Plan.toWgsl?` returned for `pF`
  is accepted by naga-cli 30.0.2 as a module. Falsified if naga rejects it; "not run" if
  naga-cli 30.0.2 is unavailable. **Execution is declared in advance as not done**: no GPU or
  software rasterizer run is planned and the oracle is not run on WGSL, so the WGSL result is
  "validated, not executed" and is not evidence of runtime agreement with the model. The only
  statement about its values is `pF_wgsl_meets` (H3), about the syntax tree, not the text. An
  execution would come only by an amendment before its result and be reported separately.
- **H8 (C) Claims about other code [re-runs P15].** Each is refused with exactly
  `[unmetAssurance (claimRequirement ...)]` (guards): the id of `direct` about `L_split`; the id
  of `split` about `L_direct`; `L_direct` with one trailing space; on `pF`, the prefix `rust: `
  for `wgsl: `; the text generated under `scale2` while `"scale"` is asked. Falsified if one
  passes or its refusal list differs.
- **H9 (C) Missing, weak or narrow evidence [reuses the theorems of P16; re-runs its guards;
  extends it].** No claim at all; the right claim as `tested` under `Rp`; the right claim over
  `[0, 65534]`. On `pD`: the theorems `pD_no_claim`, `pD_tested`, `pD_narrow` of the second
  trial are reused (see "Reuse"). *New:* the same three theorems on `pS` and on `pF`
  (`pS_no_claim`, `pS_tested`, `pS_narrow`, `pF_no_claim`, `pF_tested`, `pF_narrow`, from
  `Plan.check_refused` with `Plan.admits` decided by the kernel, for every list of sites and
  name), and the refusal lists of all nine cases (guards). Falsified if one is accepted, a
  theorem does not elaborate, or a refusal list differs.
- **H10 (C) Further requirements [reuses the theorems of P17; re-runs its guards].** `Rf` with
  the right claim only: refused with exactly `[unmetAssurance Rf.further[0].requirement]`;
  adding a proven `scale.nowrap` about `"scale"` over `[0, 65535]` passes; over `[0, 100]` it is
  refused (guards). The theorems `pD_further_missing` and `pD_further_narrow` are reused.
  Falsified as in P17.
- **H11 (C) Sites and names [reuses the theorems of P18; re-runs its guards].** Available
  `[.wgsl]` on `pD`: `[siteUnavailable .rust]`; available `[.rust]` on `pF`:
  `[siteUnavailable .wgsl]`; `Plan.toWgsl?` on `pD`: `[siteMismatch .rust .wgsl]`;
  `Plan.toRust?` on `pF`: `[siteMismatch .wgsl .rust]`; name `"sc-ale"`:
  `[invalidName "sc-ale"]` (guards). The theorems `pD_site_unavailable` and `pD_invalidName`
  are reused. `notLowerable` is not reachable with these lowerings and is recorded as not
  exercised. Falsified if code is returned or a refusal list differs.
- **H12 The `P0` record of the second trial's P12, classified [checks the classification of the
  P12 finding; backs no unit].** H12 is a classification record of the second trial's P12
  mismatch, kept because the mismatch is to be classified and recorded. It backs no unit, of
  this trial or another, and is not evidence for the incubation of `realization-plan/check` or
  `realization-selection/select`. `selectWith P0 Q1` on `cD`, `cS`, `cF` with no claims gives a
  record whose `profile` is `some []` and whose fields `considered`, `excluded`, `comparison` and
  `decision` each equal those of the record of P2 (`Pcommon`, `Q1`), compared field by field
  (guards), and the instance `p0_profile` of `selectWith_profile` states the `profile` field
  (theorem). Falsified if any of the four other fields differs, or `profile` is not `some []`.
  Non-critical: a falsification is a finding.
- **H13 (C for the last clause) Glue and edited files [re-runs P21 for this unit].** The glue
  between the product's functions is that of the second trial, G1-G4 (metric values; the rename
  or the empty profile; the candidate builder with `Plan.code?` and `subject`; the lookup from
  the chosen name to plan and lowering), plus nothing for `pDexact` and `pSexact`, which are
  inputs of the use like the other plans. The README lists each glue declaration and its line
  count. Non-critical: a further kind of glue is a finding. **Critical clause:** no file outside
  `experiments/realization-plan-check/` is edited, except the unit proposal
  `governance/units/realization-plan-check/package.json`, which the CI collector requires; in
  particular `experiments/realization-product-path/` is unchanged.

## The `P0` clause of the second trial's P12: classification

The second trial predicted that `P0` with no claims "gives the record of P2". The observed record
equals P2's in every field except `profile`, which is `some []` where P2's is `some Pcommon`.
The second trial recorded the clause as falsified (non-critical) and a finding, and its review
judged the handling of P12 lenient.

- **Classification: an error in the wording of the prediction, not a product behaviour to be
  corrected.** `Selection.Record.profile` states the profile the selection was given, as
  `selectWith_profile` proves and `Select.lean` documents; two selections given different
  profiles cannot have equal records, so the prediction compared values that the documented
  behaviour makes unequal. The other fact the clause rests on, that an empty profile admits
  candidates without claims, is documented product behaviour of `realization-selection/select`;
  it is not a defect, and this trial does not try that unit.
- **What this trial predicts now:** H12, worded field by field.
- **Status in the second trial:** a non-critical finding, unchanged. Neither the classification
  nor H12's result changes the second trial's record or verdict.

## Reuse of the second trial's results

Only kernel theorems are reused, because their validity does not depend on the findings of the
review (the oracle, the guard controls, the scan). Guards, measurements and every result the
review questioned are re-run.

**Condition for reuse (R1-R4 must all hold; R1-R3 are checked by `check.sh` with git, R4 by
running, each result printed):**
(R1) the seven blobs listed under "Fixed commits and versions" are the same at the run commit;
(R2) the Lean sources and build files of the second trial (`ProductPath/`, `ProductPath.lean`,
`Axioms.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`) are unchanged between
`f685c4d` and the run commit; (R3) the committed log `results/f685c4d.log` of the second trial
reports the build and the axiom check (`check-axioms.py check --count 30`) as passed. If one
fails, every reused row is incomplete for this trial (not holds, not refuted).

**Re-verification in place (R4).** In addition, `check.sh` runs the second trial's `check.sh`
unchanged, at the same run commit, in its own directory (its outputs go to its ignored `out/`
and `.lake/`; no tracked file changes, which `check.sh` confirms with `git status --porcelain`
afterwards). It requires that script to pass, and its axiom report to list each of the nine
reused theorems with only `propext`, `Classical.choice` and `Quot.sound` (or none). So the
reused theorems are re-checked by the kernel at this trial's run, not only cited. Of that run
only the build and the axiom check are used as evidence for this trial; its oracle, runs and
controls belong to the second trial and are not evidence here. If the re-run fails, or a reused
theorem is missing from its report, every reused row is incomplete.

**Scope of a reused theorem:** it is about the second trial's constants (`ProductPath.pD`,
`needTrial`, `K`, `bT`, `Rp`, `Rf`, `A`) at `1771018`, which this trial's fixture re-declares with
the same values; it backs the rows of this trial's coverage table that cite it, for that fixture
only, and nothing about `pDexact`, `pSexact`, `pS` or `pF` unless listed.

| Trial-2 result | Kind | In this trial | Scope / reason |
|---|---|---|---|
| `fixed_not_fit_exact`, `fixed_not_fit_rustOnly` (P1) | theorem | reused | premise of H4 (no exact plan of `fixed`); not evidence for the relation unit here |
| `fitD`, `fitS`, `fitF` (P1) | theorem | re-run (re-declared) | the plans of this trial need their own fits |
| P2-P11, P12 except its `P0` clause | guards, theorems | neither | other units; they stay the second trial's evidence |
| P12, `P0` clause | guard | re-run as H12, reworded | classification check |
| P13 | guards | re-run as H1, with an independent anchor | review: half compared with values from the same product calls |
| P14, success clauses | guards | re-run as H2 | review: in-guard copies only (NC5) |
| P14, theorem clause (`pD_rust_meets`, within 2) | theorem | re-run as H3, under a corrected prediction | the prediction was refuted as worded; the theorem is restated, not reused |
| `pDexact_rust_meets` (post hoc) | theorem | re-run as H4, now registered | a post hoc result is not reused as registered evidence |
| P15 | guards | re-run as H8 | review: in-guard copies only (NC5) |
| `pD_no_claim`, `pD_tested`, `pD_narrow` (P16) | theorems | reused | `pD` only; extended to `pS`, `pF` by H9 (new theorems) |
| P16 refusal lists | guards | re-run in H9 | NC5 |
| `pD_further_missing`, `pD_further_narrow` (P17) | theorems | reused | `pD` only |
| P17 guards | guards | re-run in H10 | NC5 |
| `pD_site_unavailable`, `pD_invalidName` (P18) | theorems | reused | `pD` only |
| P18 guards | guards | re-run in H11 | NC5 |
| P19 (runs, oracle, NC1, NC2) | measured | re-run as H5, H6, N1, N2 with the new oracle | review: method condition not met; NC1 dropped only the out-of-need line |
| P20, `pF_wgsl_meets`, NC7 | measured, theorem | re-run as H7, H3, N6 | cheap, and the texts are emitted again |
| P21 | judged, git | re-run as H13 | this trial's own files |

Nine theorems are reused: `fixed_not_fit_exact`, `fixed_not_fit_rustOnly`, `pD_no_claim`,
`pD_tested`, `pD_narrow`, `pD_further_missing`, `pD_further_narrow`, `pD_site_unavailable`,
`pD_invalidName`. The README cites each with its line in `results/f685c4d.log` and in this trial's
run log (R4), and keeps them apart from this trial's own theorems in every count.

## Review findings of the second trial and how this trial answers them

| Finding of the review | Answer in method |
|---|---|
| P12 judged leniently | the clause is classified above and re-predicted field by field (H12); every prediction is judged as worded, for every case it names |
| P19 method condition not met | the oracle is written blind by another author, committed with this file, pinned by SHA-256, unchanged, with its self-test (`oracle/selftest.sh`, 12 cases) as part of the method (H5) |
| `check.sh` scanned only `native_decide` / `bv_decide` | the scan below, plus `scripts/lint-experiments.py --strict` and the axiom check of every theorem of the registered files |
| counts mixed post hoc | post hoc items go only into `PostHoc.lean`, which no registered file imports; every count is printed per prediction, registered and post hoc separately, and reused theorems separately again |
| NC5 in-guard copies only rule out a degenerate `BEq` | N4: for every guard of a critical prediction, a separate control file with its expected value changed must fail to elaborate; the in-guard copies stay but are not counted as controls |
| NC1 dropped only the line outside the need | N1 adds a missing, a duplicated and a swapped line inside the need, an extra line, and values just inside and just outside the accuracy |
| half of P13 compared with values from the same product calls | H1 compares with the literal texts, pinned by SHA-256 in this file |

## Two coverages, evaluated separately

**(a) Input coverage** (H6, H7): reported as counts per text, never mixed with (b).

| Text (plan) | Accuracy passed to the oracle | Inputs `0..=65535` | `65536` (outside the need) |
|---|---|---|---|
| `L_direct` from `pD` | `within:2` | all 65,536, judged by the oracle | value recorded, not judged |
| `L_split` from `pS` | `within:2` | all 65,536 | recorded |
| `L_direct` from `pDexact` | `exact` | all 65,536 | recorded |
| `L_split` from `pSexact` | `exact` | all 65,536 | recorded |
| `L_fixed` from `pF` (WGSL) | none | none: validated by naga, not executed | none |

**(b) Requirement and refusal coverage**: every condition below is exercised at least once with
its expected outcome; reported as this table with a status and the kind (theorem, guard,
measured, reused) per row.

| Condition | Expected | H |
|---|---|---|
| requirement on the chosen claim, against the literal | equal in every field | H1 |
| right claim, proven / tested under `Rt` | code | H2 |
| need asks `within 2` | theorem gives `within 2`, not exactness | H3, N5 |
| need asks exactness | theorem gives exactness | H4 |
| need asks exactness, realization only within 2 | no plan (reused theorem) | H4 |
| oracle at the need's accuracy | accepts every product run | H6 |
| other code, other id, other site prefix, other name, whitespace | `unmetAssurance` | H8 |
| no claim, too weak, too narrow (on `pD`, `pS`, `pF`) | refused | H9 |
| further requirement unmet / met / too narrow | refused / code / refused | H10 |
| site unavailable / wrong target / invalid name | `siteUnavailable` / `siteMismatch` / `invalidName` | H11 |
| frontend refuses the lowering | `notLowerable`: not exercised | H11 |
| WGSL accepted by naga | validated, not executed | H7 |

## Negative controls (a control not caught falsifies the prediction it serves, except as stated)

- **N1 (H6), on the run files, oracle unchanged.** From the passing run of `pD` (judged with
  `within:2` unless stated), copies with the expected verdicts that `SPEC.md` fixes:
  - the line of `x = 32768` removed (a missing line inside the need; every later line then has a
    wrong `x`): rejected;
  - the line of `x = 100` duplicated (an extra line, and wrong `x` from there on): rejected;
  - the lines of `x = 10` and `x = 11` swapped (wrong order): rejected;
  - one extra line `65537 45875` appended after the line of `65536` (an extra line, a format
    failure even though every input of the need is right): rejected;
  - the last line (`x = 65536`, outside the need) removed (fewer than 65,537 lines; the line of
    `65536` must be present and well-formed): rejected;
  - the value at `x = 1000` raised by 3: rejected under `within:2`;
  - the value at `x = 1000` raised by 1, judged with `exact`: rejected;
  - the value at `x = 65536` changed to `0` (outside the need): accepted, reported `differs`,
    since its value is never judged.

  Two positive controls, which must be accepted under `within:2`: the value at `x = 1000` raised
  by 2, and raised by 1. "Rejected" and "accepted" are as defined under "How the trial uses it".
  If the oracle gives another verdict on an N1 case, the oracle does not do what `SPEC.md`
  states: it is unfit, and H6 is incomplete, not refuted.
- **N2 (H6), compiled.** The `L_direct` text with `7u32` changed to `6u32`, compiled and run, is
  rejected under `within:2` and under `exact`. A Rust text written by the trial for the formula of
  `fixed` (`x.wrapping_mul(45875u32) >> 16u32`) is accepted under `within:2` and rejected under
  `exact`, so the option `--accuracy` is shown to decide on compiled code.
- **N3 (H8-H11).** The wrong subject, id, site, level, range, further and name cases listed there.
- **N4 (every guard of H1, H2, H8-H11).** For each such guard, a separate control with its
  expected value changed in one field, elaborated on its own, whose elaboration (and so the
  build that contains it) must fail. Whether the controls are one file each or one `#guard` each
  elaborated alone is an implementation choice; in either form each control must make its build
  fail on its own, so that no control is hidden by another's failure. `check.sh` prints the number of guards and of controls per prediction and
  fails unless they are equal.
- **N5 (H3).** A file that states `∃ w, f.eval [x] = some w ∧ w.toNat = scale x.toNat` for `pD`
  with the proof `Plan.toRust?_meets h x hx` must fail to elaborate.
- **N6 (H7).** The WGSL text with `45875u` changed to `45875.0` is rejected by naga (when it runs).
- **N7 (H5).** A copy of `oracle/oracle.py` with one byte changed fails the hash check of
  `check.sh`.

## Scan of the sources

`check.sh` fails if the Lean sources of this directory contain `sorry`, `admit`, a declared
`axiom`, `native_decide`, `decide +native`, `bv_decide`, `debug.skipKernelTC`, `implemented_by`,
`@[extern]` or `unsafe`, or import mathlib; it runs `scripts/lint-experiments.py --strict` and
fails on a finding of code `E` for `realization-plan-check`; and it runs
`scripts/check-axioms.py check --count N` on the theorems of the registered files, with `N`
computed from the sources and printed, allowing only `propext`, `Classical.choice` and
`Quot.sound`. Post hoc theorems are checked in a second, separate call.

The registered theorems include at least: `fitD`, `fitS`, `fitF`, `fitDexact`, `fitSexact`,
`pD_rust_meets`, `pS_rust_meets`, `pF_wgsl_meets`, `pDexact_rust_meets`, `pSexact_rust_meets`,
`pS_no_claim`, `pS_tested`, `pS_narrow`, `pF_no_claim`, `pF_tested`, `pF_narrow`, `p0_profile`.
A further theorem that a registered file needs (for example that a candidate builder's fallback
is not taken) is listed by the README under the prediction it serves.

## Verdict, fixed in advance

- **Holds** if every critical prediction (H1-H6, H8-H11, the critical clause of H13) holds, every
  control serving them is caught, the reuse condition holds, and H5 holds.
- **Refuted as registered** if any critical prediction is falsified as worded, for any case it
  names, or a control serving it is not caught (except the oracle cases below). The README states
  this first, with the prediction; a narrower reading formed after the result is labelled post
  hoc and does not replace the verdict.
- **Incomplete** for the rows of a critical prediction that cannot be run or whose method is not
  met: a pinned tool unavailable; the oracle's hash differs or it changed after this commit; its
  self-test fails; it gives on an N1 case a verdict other than the one `SPEC.md` fixes; or
  the reuse condition R1-R4 fails (for the reused rows). The trial is then no evidence for those rows, and
  the overall verdict is incomplete unless another critical prediction is refuted, in which case
  it is refuted as registered.
- A falsified non-critical prediction (H7, H12, the non-critical part of H13) is a finding with
  its observation.
- In every case the second trial stays refuted as registered.

## Proved, evaluated, measured, reused

| Kind | Where | Reported as |
|---|---|---|
| Proved (kernel) | H3, H4, theorem parts of H9, H12, the fits | names, with `#print axioms`; counts registered and post hoc apart |
| Reused (kernel, second trial) | H4 premise, H9-H11 on `pD` | names, lines of `results/f685c4d.log` and of this trial's log (re-checked in place, R4), with R1-R4 |
| Evaluated (`#guard`) | H1, H2, H8-H12 | file and line; a failing guard fails the build; N4 per guard |
| Measured | H5, H6, H7, N1, N2, N6, N7 | the committed run log: hashes, counts, tool versions |

The README keeps the four apart and never calls a guard, a measurement or a reused result a proof
of this trial.

## Reproduction plan

From a clean checkout of the trial commit:

```sh
cd experiments/realization-plan-check
RUSTUP_TOOLCHAIN=1.97.1 LEAN_NUM_THREADS=1 ./check.sh
```

`check.sh` prints `git rev-parse HEAD`, the tool versions and the seven blobs; checks the oracle's
hashes and runs `oracle/selftest.sh`; checks R1-R3 and runs the second trial's `check.sh`
(R4); builds the experiment (and with it `std/` and the
root); runs the scan and the axiom checks; runs N4 and N5; emits the five texts and checks their
hashes; compiles and runs the four Rust texts and judges each with the oracle at its need's
accuracy; runs N1, N2, N7; and runs naga and N6. The log of the reported run is committed under
`results/`, named with the commit it ran on; the README, the CI job and the pull request use this
same command.

## Review after the run

After the run, the trial goes to a public independent review on its pull request: a reviewer who
did not write the trial, given the diff and this file, records a review comment that names the
head commit and its findings. The README states the review's findings and any change made after
it, each dated, without changing the verdict.

## Amendment rule

Amendments are only appended below, each dated and marked "before results" or "after results",
with its reason. Nothing above is rewritten, and no prediction, falsifier, control, reuse
condition or the verdict rule is relaxed after a result. The files of `oracle/` are never
amended; a defect in them makes the affected rows incomplete. An amendment before results may add
predictions or controls, or correct a fixture value checkable against the result modules, and
says which.

## Out of scope

- The units `computation-realization/relation`, `computation-quality/requirement` and
  `realization-selection/select`, and the second trial's verdict.
- Features of newer draft pull requests (derived candidates `Offer`, a use's own requirements,
  allowed assumptions, `StaticCost`, `f32` realizations, `Environment`, capability
  preselection); executing WGSL; runtime cost or speed; targets other than Rust and WGSL.
- Changing the result's modules: findings that call for a change are proposals in the README.

## Amendments

(none)
