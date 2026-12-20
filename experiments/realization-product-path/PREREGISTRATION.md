# Preregistration: the product path from a requirement to code, as a trial of the realization feature

Date: 2026-12-20. This file is committed and pushed alone, before any code of this experiment
exists and before any outcome is evaluated; the README of the trial names that commit, so a
reviewer can check from history that no file of `experiments/realization-product-path/`
precedes it. Later edits are only appended under "Amendments".

## Correspondence: what the trial exercises and which unit it backs

The trial is evidence for the incubation of these four units only, and only for the rows below.
A module or theorem not listed is not tried here and is not to be treated as incubated by it.

| Unit (module) | Feature exercised | Named declarations used or instantiated | Predictions |
|---|---|---|---|
| `computation-realization/relation` (`Evident.Computation.Realization`) | a need and fits built by the trial; `within` accuracy; a fit that must not exist; serving every input | `Need`, `Fit`, `Accuracy.implies`, `Accuracy.implies_sound` (through `Fit.meets`), `Fit.meets`, `Fit.serves` | P1 |
| `computation-quality/requirement` (`Evident.Computation.Quality`) | requirements with hard bounds in both directions, several objectives, both tie rules | `Metric`, `Bound`, `Bound.admits`, `TieRule.refuse`, `TieRule.leastName`, `Requirement` | P2-P7, P11 |
| `realization-plan/check` (`Evidentc.Realization.Plan`, with `Examples`, `Negative`) | the checked path: requirement on the chosen claim, request with further requirements, success and every refusal, Rust and WGSL output | `Plan`, `Request`, `Further`, `Plan.code?`, `Plan.claimRequirement`, `Plan.requirements`, `Plan.check`, `Plan.toRust?`, `Plan.toWgsl?`, `Refusal` (all five), `Plan.check_ok_iff`, `Plan.check_refused`, `Plan.admits`, `Plan.check_invalidName`, `Plan.toRust?_meets`, `subject` | P13-P20 |
| `realization-selection/select` (`Evidentc.Realization.Select`, with `SelectControls`) | quality side and refusals of the selection | `selectWith`, `Selection.Candidate`, `Selection.Record`, `Decision` (`chosen`, `tie`, `tieBroken`, `undetermined`, `duplicateNames`, `duplicateSubjects`, `refused`), `Exclusion` (all four), `bestCandidates`, `admitted`, `selectWith_excluded_not_chosen`, `selectWith_tie_not_broken`, `selectWith_duplicateNames_iff`, `selectWith_duplicateSubjects_iff` | P2-P12 |

From `Examples` the trial takes only the model, the three realizations and their lowerings (see
Fixture). That use is outside code using the result; it does not count as a trial of `Examples`
itself.

## Questions

1. **Primary.** Starting from a need and the realizations of one model, can a use go through the
   product only (`Need`, `Fit`, `Plan`, `selectWith` with a `Quality.Requirement`, `Plan.check`
   with a `Request`, `Plan.toRust?` / `Plan.toWgsl?`) to code that a pinned compiler accepts and
   that agrees with an independent oracle, with every refusal that the modules state occurring
   where they say it does?
2. **Secondary.** What glue outside the product is still needed on that path (hand mappings,
   lookups, renaming), and where?

The earlier trial (`experiments/evidence-basis`, commit `daaefe5`) tried only `Plan.code?` with
`Fit.meets` at exact accuracy, and the assurance-side exclusion of `selectWith` with one
objective. Its independent review found a further trial due for the rows above.

## Fixed commits and versions

- Result under trial: `17710181a6e677fce05ec6b1340d617db38817f1` (`1771018`), the merge of the
  quality-selection branch with the realization-plan branch. Route 3: the branch
  `claude/realization-trial-product-path` with a draft pull request. Blobs at that commit:
  `std/Evident/Computation/Realization.lean` `75afe0243beb`, `std/Evident/Computation/Quality.lean`
  `c73e54cf33df`, `Evidentc/Realization/Plan.lean` `a418474b667c`,
  `Evidentc/Realization/Select.lean` `c6171476d985`, `Evidentc/Realization/SelectControls.lean`
  `a698571d16d7`, `Evidentc/Realization/Examples.lean` `35389fd742cc`,
  `Evidentc/Realization/Negative.lean` `a9c191573793`. None is edited; the README records the
  blobs again at the trial commit.
- Versions: Lean `leanprover/lean4:v4.36.0`; `rustc` 1.97.1 (`RUSTUP_TOOLCHAIN=1.97.1`);
  naga-cli 30.0.2; `python3` run as `python3 -I` (version printed in the log). No mathlib, no git
  dependency; `lake-manifest.json` committed.

## Fixture

Written by the trial in its own namespace, importing only `Evident` and `Evidentc`.

- **From `Examples`:** the model `scale x = 7 * x / 10`; `direct` (`x * 7 / 10`, Rust, exact for
  `7x < 2^32`), `split` (`x / 10 * 7 + x % 10 * 7 / 10`, Rust, exact on every word), `fixed`
  (`(x * 45875) >>> 16`, WGSL, within 2 below `65536`); `directLowering`, `splitLowering`,
  `fixedLowering`; `wordInterface`, `wordConvention`. None of its needs, plans, bounds or claims.
- **Needs:** `needTrial`: `wordInterface`, inputs `a < 65536`, accuracy `.within 2`, sites Rust
  and WGSL. `needExact`: the same, `.exact`. `needRustOnly`: `needTrial` with sites Rust only.
- **Plans:** `pD`, `pS`, `pF : Plan scale needTrial` choosing `direct`, `split`, `fixed`, with
  `Fit` values written by the trial. Bounds `bT`: one interval `[0, 65535]`.
- **Input range:** the need's inputs are the 65,536 words `0..=65535`; `65536` is the boundary
  just above, outside the need.
- **Metrics:** `maxError` (lower better), `divisions` (lower better, a static count),
  `inputBits` (higher better). Values: `direct` (0, 1, 29), `split` (0, 3, 32), `fixed` (2, 0, 16).
- **Candidates** `cD`, `cS`, `cF`: `name := r.name`; `subject := subject r.site code.print`, with
  `code` from `Plan.code? p l "scale"`; the values above; claims below.
- **Claims as an issuer writes them** (`K`): for each realization, `proven`, its own id
  (`scale.direct.realizes`, ...), subject the site and the printed text written as a literal,
  domain `x ∈ [0, 65535]`. `K'` is `K` with every id renamed to `scale.realizes`.
- **Profiles:** `Pown id` = `[{claim := id, required := .proven, domain := x ∈ [0,65535]}]`, no
  subject; `Pcommon` = `Pown "scale.realizes"`; `P0` = `[]`. Selections use `Pcommon` with `K'`
  unless stated.
- **Quality requirements:** `Q1`: no bound, objectives `[maxError, divisions]`. `Q2`: bound
  `maxError ≤ 2`, objectives `[divisions, maxError]`. `Q3`: bound `maxError ≤ 0`, objectives
  `[divisions, maxError]`. `Q4`: bound `inputBits ≥ 30`, objectives `[divisions]`. `Q5`: no
  bound, objectives `[maxError]`, tie rule left at its default. `Q6`: `Q5` with `.leastName`.
- **Requests:** `Rp` = proven, no further; `Rt` = tested, no further; `Rf` = `Rp` with one
  `Further`: claim `scale.nowrap`, proven, subject `"scale"`, domain `x ∈ [0, 65535]`. Sites
  `A` = `[.rust, .wgsl]`. Function name `"scale"`.

## Predictions

"Guard" is a `#guard` evaluated by compiled code; "theorem" is checked by the kernel. Each
prediction is falsified by the observation after "Falsified if". (C) marks critical ones. The
unit each serves is in brackets.

- **P1 (C) Realization construction [relation].** `Fit` values exist for `pD`, `pS`, `pF`
  (`.exact` and `.within 2` each imply `.within 2`); `¬ Fit needExact fixed` (accuracy) and
  `¬ Fit needRustOnly fixed` (a site the need does not admit) are theorems; `Fit.serves` for `pF`
  gives, for every `a < 65536`, a word with value `a` and a result within 2 of `scale a`
  (theorem). Falsified if one fails to elaborate as stated, or a forbidden `Fit` can be built.
- **P2 Accuracy first [quality, select].** `Q1` on `[cD, cS, cF]`: excluded `[]`, comparison
  `[maxError 0 [direct, split]; divisions 1 [direct]]`, `chosen "direct" (some divisions)`.
- **P3 Fewest divisions [quality, select].** `Q2`: excluded `[]`, comparison
  `[divisions 0 [fixed]]`, `chosen "fixed" (some divisions)`.
- **P4 (C) Upper bound [quality, select].** `Q3`: excluded `[("fixed", [violates ⟨maxError,0⟩ 2])]`,
  `chosen "direct" (some divisions)`; and, instantiating `selectWith_excluded_not_chosen`, `fixed`
  is never chosen under `Q3` for any list containing `cF` (theorem). Falsified if `fixed` is
  chosen or not excluded with that reason.
- **P5 Lower bound, missing value [quality, select].** `Q4`: `direct` and `fixed` excluded with
  `violates` (29, 16), `chosen "split" none`. A copy of `cS` without `inputBits` in its place
  gives `missing inputBits` and `refused`.
- **P6 (C) Tie refused [quality, select].** `Q5`: `tie ["direct", "split"]`, comparison
  `[maxError 0 [direct, split]]`; `selectWith_tie_not_broken` at `Q5`: no list gives `tieBroken`
  (theorem). Falsified if any candidate is chosen under `Q5`.
- **P7 Tie rule leastName [quality, select].** `Q6`: `tieBroken "direct" ["direct", "split"]`;
  `Q1` with `.leastName` gives the record of P2.
- **P8 (C) Duplicate names [select].** `[cD, cS, cF, cD2]`, `cD2` being `cD` with the subject of
  the code generated under `scale2` and the name `direct`: `duplicateNames ["direct"]`, considered
  `["direct", "direct", "fixed", "split"]`, excluded and comparison empty, under each of `Q1`-`Q6`.
  Falsified if anything is chosen or evaluated.
- **P9 (C) Duplicate subjects [select].** `[cD, cS, {cD with name := "direct-copy"}]`:
  `duplicateSubjects [cD.subject]`, excluded and comparison empty, under each of `Q1`-`Q6`.
  Falsified if anything is chosen or evaluated.
- **P10 bestCandidates and admitted [select].** Names of `bestCandidates Pcommon q`: `Q5`
  `[direct, split]`, `Q1` `[direct]`, `Q3` `[direct]`; `[]` for the lists of P8 and P9 under every
  `q`. Names of `admitted Pcommon Q3 [cD, cS, cF]`: `[direct, split]`; `[]` for P8 and P9.
- **P11 Ambiguous, undetermined [quality, select].** `cD` listing `maxError` twice: excluded
  `ambiguousValue maxError` under `Q1`. `Q2` on `[cD, cS, cF without divisions]`:
  `undetermined ["direct", "fixed", "split"] divisions`.
- **P12 (C for the missing-evidence clause) Evidence in the selection [select].** Missing
  evidence: `cS` with no claim under `Pcommon` and `Q1` is excluded with `unmetAssurance` and
  `direct` is chosen; with every candidate unclaimed, `refused`. Ids: `Pown "scale.direct.realizes"`
  with `K` and `Q1` excludes `split` and `fixed` with `unmetAssurance` and gives
  `chosen "direct" none`, so one profile cannot ask each realization's own id. `P0` with no claims
  gives the record of P2 (documented behaviour of an empty profile; a finding, not a failure).
  Critical falsifier: an unclaimed candidate is admitted under `Pcommon`.
- **P13 (C) Chosen candidate ↔ generated code [plan].** For the code `c` that `Plan.code?`
  returns for `pD`, `Plan.claimRequirement Rp pD directLowering bT c` equals
  `{claim := "scale.direct.realizes", required := .proven, subject := some cD.subject,
  domain := some ⟨[("x", ⟨0, 65535⟩)]⟩}` (guard); the same for `pS`/`cS` and `pF`/`cF`. So the
  subject the selection read is the subject the check requires, and the text returned (P14) is
  the text of the chosen candidate. Falsified if any field differs.
- **P14 (C) Plan.check success [plan].** With the right claim from `K`: `Plan.check Rp` is `.ok`;
  `Plan.toRust?` returns for `pD` (chosen in P2) a text byte-equal to the claim's literal and to
  `Examples.directRust`, for `pS` (chosen in P5) to `splitRust`; `Plan.toWgsl?` for `pF` (chosen
  in P3) to `fixedWgsl`. A `tested` claim passes under `Rt`. `Plan.toRust?_meets` at `pD` gives
  exactness on every `x < 65536` (theorem). Falsified if a right claim is refused or a returned
  text differs from its claim.
- **P15 (C) Claims about other code [plan].** Each is refused with exactly
  `[unmetAssurance (claimRequirement ...)]`: the id of `direct` about the text of `split`; the id
  of `split` about the text of `direct`; the text of `direct` with one trailing space; on `pF`, the
  prefix `rust: ` for `wgsl: `; the text generated under `scale2` while `"scale"` is asked.
- **P16 (C) Missing, weak or narrow evidence [plan].** No claim at all; the right claim as
  `tested` under `Rp`; the right claim over `[0, 65534]`: each refused, as theorems from
  `Plan.check_refused` with `Plan.admits` decided by the kernel, for every list of sites and name.
- **P17 (C) Further requirements [plan].** `Rf` with the right claim only: refused with exactly
  `[unmetAssurance Rf.further[0].requirement]`; adding a proven `scale.nowrap` about `"scale"` over
  `[0, 65535]` passes; over `[0, 100]` it is refused.
- **P18 (C) Missing capability: sites and names [plan].** A candidate's site that is not
  available: available `[.wgsl]` with the right claim gives `[siteUnavailable .rust]`, and
  available `[.rust]` on `pF` gives `[siteUnavailable .wgsl]`. `Plan.toWgsl?` on `pD`:
  `[siteMismatch .rust .wgsl]`; `Plan.toRust?` on `pF`: `[siteMismatch .wgsl .rust]`. Name
  `"sc-ale"`: `[invalidName "sc-ale"]` (theorem from `Plan.check_invalidName`). The site a need
  does not admit is P1. `notLowerable` is not reachable with these lowerings and is recorded as
  not exercised. Falsified if code is returned or a refusal list differs.
- **P19 (C) Rust, compiled and run [plan].** The texts `Plan.toRust?` returned for `pD` and `pS`
  are written to files (SHA-256 compared with the guarded texts), compiled by `rustc` 1.97.1 `-O`
  with a driver, and run on every `x` in `0..=65535` and on `65536`. An oracle in `python3 -I`,
  written without reading the Lean development, computes `floor(7x/10)` with integers. Expected:
  65,536 of 65,536 equal for each function; `45875` at `65536` for both (outside the need: a
  mismatch there is a finding). Falsified if a value in `0..=65535` differs, a line is missing, or
  a hash differs.
- **P20 WGSL, validated [plan].** The text `Plan.toWgsl?` returned for `pF` is accepted by naga-cli
  30.0.2 as a module. Falsified if naga rejects it; "not run" if naga-cli 30.0.2 is unavailable.
  **Execution is declared in advance as not done**: no GPU or software rasterizer (such as
  lavapipe) run is planned, so the WGSL result is "validated, not executed" and is not evidence of
  runtime agreement with the model. The only statement about its values is the theorem of P14's
  kind for `pF` (`Plan.toWgsl?_meets`, about the syntax tree, not the text). Should an execution be
  added, it comes by an amendment before its result and is reported separately.
- **P21 (C for the last clause) Glue [all units].** Exactly these hand-written pieces are needed
  between the product's functions: G1, metric values (nothing derives `maxError` from `Accuracy`
  or counts divisions); G2, the rename `K` to `K'` or the empty profile (P12); G3, a candidate
  builder calling `Plan.code?` and `subject`; G4, a lookup from the chosen name to the plan and
  lowering, written as a match because their types depend on the realization. Inputs of the use
  (needs, fits, bounds, requests, sites, issuer's claims) and test harness (emitter, driver,
  oracle) are not glue. The README lists each glue declaration and its line count. Falsified if
  a further kind of glue is needed (parsing printed text, restating a product formula, a private
  name) or one of G1-G4 is unnecessary. **Critical clause:** no file outside
  `experiments/realization-product-path/` is edited, except the unit proposal
  `governance/units/realization-product-path/package.json`, which the CI collector requires.

## Two coverages, evaluated separately

**(a) Input coverage** (P19, P20): every one of the 65,536 inputs `0..=65535` for each Rust
function, plus `65536`, against the oracle; reported as counts per function. WGSL: none (validated
only). Input coverage says nothing about which requirements were tried.

**(b) Requirement and refusal coverage**: every condition below is exercised at least once,
with its expected outcome; reported as this table with a status per row.

| Condition | Expected | P |
|---|---|---|
| fit with accuracy / site not admitted by the need | no `Fit` (theorem) | P1 |
| hard bound, lower better, violated / higher better, violated / value missing | `violates` / `violates` / `missing` | P4, P5 |
| metric listed twice | `ambiguousValue` | P11 |
| no claim / claim of another id (selection) | `unmetAssurance` | P12 |
| objectives separate / objective value missing | `chosen` / `undetermined` | P2, P3, P11 |
| tie, default rule / `leastName` | `tie` / `tieBroken` | P6, P7 |
| duplicate names / duplicate subjects | `duplicateNames` / `duplicateSubjects`, nothing evaluated | P8, P9 |
| no admissible candidate | `refused` | P5, P12 |
| right claim, proven / tested under `Rt` | code | P14 |
| other code, other id, other site prefix, other name, whitespace | `unmetAssurance` | P15 |
| no claim, too weak, too narrow | refused (theorem) | P16 |
| further requirement unmet / met / too narrow | refused / code / refused | P17 |
| site unavailable / wrong target / invalid name | `siteUnavailable` / `siteMismatch` / `invalidName` | P18 |
| frontend refuses the lowering | `notLowerable`: not exercised | P18 |

## Negative controls (a control not caught falsifies the prediction it serves)

- NC1 (P19): oracles computing `8*x//10`, or adding 1 at `x = 65535`, and a run one line short,
  are each rejected.
- NC2 (P19): the `direct` text with `7u32` changed to `6u32`, compiled and run, is rejected.
- NC3 (P15-P17): the wrong subject, id, site, level, range and further cases listed there.
- NC4 (P6): `Q5` with the default rule refuses, by guard and theorem.
- NC5 (all guards): for each pinned record, a copy with one field changed is guarded unequal.
- NC6 (P1): the fits for `needExact` and `needRustOnly` of `fixed` do not exist.
- NC7 (P20): the WGSL text with `45875u` changed to `45875.0` is rejected by naga (when it runs).

## Rule for the overall result, fixed in advance

- **Supported** if every critical prediction (P1, P4, P6, P8, P9, the critical clause of P12,
  P13-P19, the critical clause of P21) holds and every control serving them is caught.
- **Refuted as registered** if any critical prediction is falsified, or a control serving it is
  not caught; the README states this first, with the prediction, and a narrower reading after the
  result is labelled post hoc and does not replace the verdict.
- **Incomplete** for a unit whose critical prediction cannot be run (for example `rustc` 1.97.1
  unavailable); the trial is then no evidence for that unit's rows.
- A falsified non-critical prediction is a finding with its observation. Every prediction is
  judged as worded, for every case it names.

## Proved, evaluated, measured

| Kind | Where | Reported as |
|---|---|---|
| Proved (kernel) | P1, theorem parts of P4, P6, P14, P16, P18, P20 | names, with `#print axioms`: only `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`, no `native_decide` |
| Evaluated (`#guard`) | records of P2-P12, outcomes of P13-P18 that depend on printed text | file and line; a failing guard fails the build |
| Measured | P19, P20, NC1, NC2, NC7 | the committed run log: counts, hashes, tool versions |

The README keeps the three apart and never calls a guard or a measurement a proof.

## Reproduction plan

From a clean checkout of the trial commit:

```sh
cd experiments/realization-product-path
RUSTUP_TOOLCHAIN=1.97.1 LEAN_NUM_THREADS=1 ./check.sh
```

`check.sh` builds the experiment (and with it `std/` and the root), emits the texts, compiles and
runs the Rust, runs the oracle and its mutants, and runs naga when present. It prints
`git rev-parse HEAD`, `lean --version`, `rustc --version`, `naga --version`, `python3 --version`
and the hashes. The log of the reported run is committed under `results/`, named with the commit
it ran on; the README, the CI job and the pull request use this same command.

## Amendment rule

Amendments are only appended below, each dated and marked "before results" or "after results",
with its reason. Nothing above is rewritten, and no prediction, falsifier, control or the overall
rule is relaxed after a result. An amendment before results may add predictions or controls, or
correct a fixture value checkable against the result modules, and says which.

## Out of scope

- **Features of newer draft pull requests are not under trial**, and this trial is no evidence for
  them: derived candidates (`Offer`), a use's own requirements, allowed assumptions
  (`checkAllowing`, `selectWithAllowing`, a strict variant), `StaticCost`, `f32` realizations,
  `Environment` or capability preselection. They are kept apart from the incubation of the modules
  of pull requests #786 and #787, which this trial serves.
- Data from any downstream project; runtime cost or speed (`divisions` is a static count); targets
  other than Rust and WGSL; executing WGSL (P20).
- Changing the result's modules: findings that call for a change are proposals in the README.
- The assurance model's own semantics, except where a prediction reads its verdict.

## Amendments

(none)
