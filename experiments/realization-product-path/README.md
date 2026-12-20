# realization-product-path: a trial of the product path from a need to code

This is the trial that [PREREGISTRATION.md](PREREGISTRATION.md) registers. It goes from a need
and the realizations of one model to code using only the product: `Need`, `Fit`, `Plan`,
`selectWith` with a `Quality.Requirement`, `Plan.check` with a `Request`, and
`Plan.toRust?` / `Plan.toWgsl?`. A pinned compiler and an independent oracle then check the
code. The preregistration was committed alone in `a033987`, before any file of this
directory. The code here does not change it.

## Overall result

**Refuted as registered: one clause of the critical prediction P14 fails as worded.**
P14 says "`Plan.toRust?_meets` at `pD` gives exactness on every `x < 65536` (theorem)". But
`pD : Plan scale needTrial`, and `needTrial` asks for `.within 2`. So `Plan.toRust?_meets` at
`pD` gives a value within 2 of `scale`, not the exact value (theorem `pD_rust_meets`). The
falsifier that P14 states, "a right claim is refused or a returned text differs from its
claim", does not occur: every right claim passes, and every returned text is byte-equal to
its claim's literal. The preregistration's rule says that every prediction is judged as
worded, for every case it names, so this clause is recorded as refuted.

*Post hoc narrower reading (not a replacement for the verdict).* The error is in the
prediction, not in the product. For a plan `pDexact : Plan scale needExact` that also chooses
`direct`, `Plan.toRust?_meets` gives exactness on every `x < 65536` (theorem
`pDexact_rust_meets`). The check of that plan with the claims `K` returns the same text (a
guard). Read this way, every other critical prediction holds, and so does every control that
serves one (P1, P4, P6, P8, P9, the critical clause of P12, P13, the other clauses of P14,
P15-P19, and the critical clause of P21). For P19 this holds for its outcome only: the
registered method condition, an oracle written without reading the Lean development
(PREREGISTRATION.md, P19), was not met (see "Not established"). This reading was formed
after the results.

## Commits and versions

- Result under trial: `17710181a6e677fce05ec6b1340d617db38817f1`. The parent of the
  preregistration commit `a033987` is this commit. The blobs at the run match those that the
  preregistration lists:
  `std/Evident/Computation/Realization.lean` `75afe0243beb`,
  `std/Evident/Computation/Quality.lean` `c73e54cf33df`, `Evidentc/Realization/Plan.lean`
  `a418474b667c`, `Evidentc/Realization/Select.lean` `c6171476d985`,
  `Evidentc/Realization/SelectControls.lean` `a698571d16d7`,
  `Evidentc/Realization/Examples.lean` `35389fd742cc`, `Evidentc/Realization/Negative.lean`
  `a9c191573793` (`git rev-parse HEAD:<path>`).
- The reported run is `results/f685c4d.log`, at the trial commit `f685c4d` with a clean
  working tree for this directory and its unit. An earlier run on HEAD `a033987` with these
  files uncommitted gave the same output after its three header lines.
- Lean `v4.36.0` (no mathlib, no git dependency, `lake-manifest.json` committed); `rustc
  1.97.1 (8bab26f4f 2026-07-14)` with `RUSTUP_TOOLCHAIN=1.97.1`; naga-cli `30.0.2`; `python3
  -I`, Python 3.13.18.

## Reproduce

```sh
cd experiments/realization-product-path
RUSTUP_TOOLCHAIN=1.97.1 LEAN_NUM_THREADS=1 ./check.sh
```

## Files

| File | What it is |
|---|---|
| `ProductPath/Fixture.lean` | The needs, fits, plans, bounds, metrics, claims `K`, profiles, quality requirements `Q1`-`Q6`, requests, the candidate builder, and the lookup from a chosen name to code. Glue is marked G1-G4. |
| `ProductPath/Selection.lean` | P2-P12: the records of `selectWith`, `bestCandidates` and `admitted`, and the theorems of P4, P6, P8 and P9. |
| `ProductPath/Plans.lean` | P1 and P13-P18 (plus the theorem of P20), and the post hoc plan `pDexact`. |
| `Main.lean` | The emitter (test harness): `lake exe generate direct\|split\|fixed` prints the text that the path gives under `Q1`, `Q4` and `Q2`. |
| `Axioms.lean` | `#print axioms` for the 30 theorems. |
| `driver.rs`, `oracle.py` | Test harness: the Rust driver, and the oracle `floor(7x/10)` on Python integers. |
| `check.sh` | Every check below, in order. |

## Proved, evaluated, measured

These three kinds are kept apart. A guard and a measurement are not proofs.

- **Proved (kernel).** There are 30 theorems in `Axioms.lean`: 29 for the registered
  predictions and 1 post hoc (`pDexact_rust_meets`). Each depends only on `propext`,
  `Classical.choice` and `Quot.sound` (two of them on none), and `scripts/check-axioms.py check
  --count 30` checks this. That check rejects `sorryAx` only for the 30 theorems it prints.
  `check.sh` greps the sources for `native_decide` and `bv_decide` only. It does not call
  `scripts/lint-experiments.py`. That script, run separately with `--strict`, scans the Lean
  sources for `sorry`, `debug.skipKernelTC` and declared axioms, and reported none here.
- **Evaluated (`#guard`, compiled code).** 25 guards in `ProductPath/Selection.lean` and 40 in
  `ProductPath/Plans.lean`: 64 for the registered predictions, and 1 post hoc (`Plans.lean:249`,
  the text of `pDexact`). A failing guard fails the build. `check.sh` shows this with one
  control: one pinned record (that of P2) with one field (its decision) changed, which must
  fail the elaboration (NC5). Each pinned record is compared with `pinned`. `pinned` also
  checks that the record is not equal to any of five copies, each with one field changed.
  Refusal lists are compared with `refuses`, which also checks that the list is not equal to
  the list with one more element. These in-guard copies only rule out a degenerate `BEq` that
  would call different values equal. They are not independent controls of the expected values.
- **Measured.** These come from `results/f685c4d.log`: the SHA-256 of the three
  texts, the run of the Rust on 65,537 inputs against the oracle, NC1, NC2, naga on the WGSL,
  and NC7.

## Predictions

| P | Result | Evidence |
|---|---|---|
| P1 (C) | holds | Theorems `fitD`, `fitS`, `fitF` (the `Fit` values, `Fixture.lean`), `exact_implies_within2`, `within2_implies_within2`, `fixed_not_fit_exact`, `fixed_not_fit_rustOnly` (NC6), `pF_serves` (from `pF.fit.serves`), `pD_meets`, `pS_meets` (from `Fit.meets`). |
| P2 | holds | `Selection.lean:42`: excluded `[]`, comparison `[maxError 0 [direct, split]; divisions 1 [direct]]`, `chosen "direct" (some divisions)`. |
| P3 | holds | `Selection.lean:46`: comparison `[divisions 0 [fixed]]`, `chosen "fixed" (some divisions)`. |
| P4 (C) | holds | `Selection.lean:53`: excluded `[("fixed", [violates ⟨maxError, 0⟩ 2])]`, `chosen "direct" (some divisions)`. Theorem `fixed_never_chosen_Q3`, an instance of `selectWith_excluded_not_chosen`: for every list containing `cF`, `fixed` is neither chosen nor named by a tie rule under `Q3`. |
| P5 | holds | `Selection.lean:71`: `direct` and `fixed` excluded with `violates` 29 and 16, `chosen "split" none`. `Selection.lean:80`: `cS` without `inputBits` gives `missing inputBits` and `refused`. |
| P6 (C) | holds | `Selection.lean:89`: `tie ["direct", "split"]`, comparison `[maxError 0 [direct, split]]`. Theorem `Q5_never_tieBroken` (from `selectWith_tie_not_broken`): no profile and no list gives `tieBroken` under `Q5` (NC4). |
| P7 | holds | `Selection.lean:102`: `tieBroken "direct" ["direct", "split"]`. `Selection.lean:107`: `Q1` with `.leastName` gives exactly the record of P2. |
| P8 (C) | holds | `Selection.lean:113`: under each of `Q1`-`Q6`, `duplicateNames ["direct"]`, considered `["direct", "direct", "fixed", "split"]`, excluded and comparison empty. Theorem `list8_duplicateNames` (from `selectWith_duplicateNames_iff`): for every quality requirement, the decision is `duplicateNames` of the repeated names. The guard evaluates that these are `["direct"]`, because the kernel does not reduce the sort in `sortNames`. |
| P9 (C) | holds | `Selection.lean:129`: under each of `Q1`-`Q6`, `duplicateSubjects [cD.subject]`, excluded and comparison empty. Theorem `list9_duplicateSubjects` (from `selectWith_duplicateSubjects_iff`) holds for every quality requirement. Which subjects repeat depends on the printed text, so it is evaluated by the guard. |
| P10 | holds | `Selection.lean:148-155`. |
| P11 | holds | `Selection.lean:162`: `cD` listing `maxError` twice is excluded with `ambiguousValue maxError`. The rest of the record is pinned as observed: `chosen "split" (some maxError)`. `Selection.lean:171`: `undetermined ["direct", "fixed", "split"] divisions`. |
| P12 (C, missing evidence) | critical clause holds; the `P0` clause is **falsified (non-critical clause); finding** | `Selection.lean:182`: `split` with no claim is excluded with `unmetAssurance` (the requirement asked about its own subject), and `direct` is chosen (`some maxError`). `:189`: every candidate unclaimed gives `refused`. `:202`: `Pown "scale.direct.realizes"` with `K` excludes `split` and `fixed` and gives `chosen "direct" none`. `:209`: `P0` with no claims gives the record of P2 in every field except `profile`, which is `some []`, where P2 has `some Pcommon` (`selectWith_profile`). `:211` guards that the record is not equal to P2's. Judged as worded, as P14 is, the clause "gives the record of P2" is falsified. The difference is the documented behaviour of an empty profile (`selectWith_profile`), and a finding. |
| P13 (C) | holds | `Plans.lean:95-99`: for each of `pD`/`cD`, `pS`/`cS`, `pF`/`cF`, `Plan.claimRequirement Rp p l bT c` (with `c` from `Plan.code?`) equals `{claim := <id>, required := .proven, subject := some cD.subject (resp. `cS`, `cF`), domain := some ⟨[("x", ⟨0, 65535⟩)]⟩}`, and four copies of it with one field changed are not equal (NC5). The expected subject, `cD.subject` (resp. `cS`, `cF`), is computed by the same product calls (`Plan.code?`, `subject`) as the requirement, so this comparison only shows that the selection and the check read the same subject. The independent anchor is P14: the claims there state the texts as literals, and the emitted texts match pinned SHA-256. |
| P14 (C) | **refuted as worded (theorem clause)**; the other clauses hold | `Plans.lean:104-128`: the check passes with `K` for each plan. The selection chooses `direct` (`Q1`), `split` (`Q4`) and `fixed` (`Q2`). `Plan.toRust?` / `Plan.toWgsl?` return texts byte-equal to the trial's literals and to `directRust`, `splitRust` and `fixedWgsl`, also through the whole path (`rustPath`, `wgslPath`). A tested claim passes under `Rt`. The theorem `pD_rust_meets` (`Plan.toRust?_meets` at `pD`) gives `.within 2`, not exactness (see Overall result). |
| P15 (C) | holds | `Plans.lean:154-162`: each of the five claims is refused with exactly `[unmetAssurance (claimRequirement …)]` (NC3). `:152` guards that the subject under `scale2` differs. |
| P16 (C) | holds | Theorems `pD_no_claim`, `pD_tested`, `pD_narrow` (from `Plan.check_refused`, with `Plan.admits` decided by the kernel), for every list of sites and every name. The refusal lists are evaluated at `Plans.lean:182-184`. These are on `pD` only. |
| P17 (C) | holds | `Plans.lean:193`: refused with exactly `[unmetAssurance nowrap.requirement]`, the requirement of `Rf.further` (`:195`). `:196`: passes with a proven `scale.nowrap` over `[0, 65535]`. `:197`: refused over `[0, 100]`. Theorems `pD_further_missing` and `pD_further_narrow` (from `Plan.check_refused_further`). |
| P18 (C) | holds; `notLowerable` not exercised, as registered | `Plans.lean:210-218`: `[siteUnavailable .rust]`, `[siteUnavailable .wgsl]`, `[siteMismatch .rust .wgsl]`, `[siteMismatch .wgsl .rust]` and `[invalidName "sc-ale"]`. Theorems `pD_invalidName` (from `Plan.check_invalidName`) and `pD_site_unavailable` (from `Plan.check_refused_site`). |
| P19 (C) | outcome holds; method condition not met | Log: `direct` and `split` each equal the oracle on 65,536 of 65,536 inputs. Both give `45875` at `65536`, equal to `floor(7*65536/10)`. The SHA-256 of the three emitted texts match the pinned ones (`sha256sum -c`). NC1 and NC2 are rejected (below). The registered method condition, that the oracle is written without reading the Lean development (PREREGISTRATION.md, P19), was **not met** (see "Not established"). The oracle is still independent in substance: it computes `7*x//10` on Python integers, imports only `sys`, and NC1 shows that it tells wrong values apart. |
| P20 | holds: validated, not executed | `naga out/fixed.wgsl` reports `Validation successful` (naga-cli 30.0.2). NC7 is rejected. No GPU or software rasterizer was run. The only statement about its values is the theorem `pF_wgsl_meets` (`Plan.toWgsl?_meets`, about the syntax tree, not the text). |
| P21 (C, last clause) | holds | The glue is exactly G1-G4 (below). No parsing of printed text, no restated product formula and no private name was needed. The only file changed outside this directory is `governance/units/realization-product-path/package.json`. |

## Two coverages

### (a) Input coverage (measured)

| Function | Inputs of the need `0..=65535` equal to the oracle | `65536` (outside the need) |
|---|---|---|
| `direct` (Rust, from `Plan.toRust?` on `pD`) | 65,536 of 65,536 | 45875, equal to `floor(7*65536/10)` |
| `split` (Rust, from `Plan.toRust?` on `pS`) | 65,536 of 65,536 | 45875, equal |
| `fixed` (WGSL, from `Plan.toWgsl?` on `pF`) | none: validated by naga, not executed | none |

This table says nothing about which requirements or refusals were tried.

### (b) Requirement and refusal coverage

| Condition | Expected | Observed | P | Kind |
|---|---|---|---|---|
| fit with accuracy / site not admitted by the need | no `Fit` | as expected | P1 | theorem |
| hard bound, lower better, violated | `violates` | as expected | P4 | guard (+ theorem) |
| hard bound, higher better, violated / value missing | `violates` / `missing` | as expected | P5 | guard |
| metric listed twice | `ambiguousValue` | as expected | P11 | guard |
| no claim / claim of another id (selection) | `unmetAssurance` | as expected | P12 | guard |
| objectives separate / objective value missing | `chosen` / `undetermined` | as expected | P2, P3, P11 | guard |
| tie, default rule / `leastName` | `tie` / `tieBroken` | as expected | P6, P7 | guard (+ theorem for P6) |
| duplicate names / duplicate subjects | `duplicateNames` / `duplicateSubjects`, nothing evaluated | as expected under `Q1`-`Q6` | P8, P9 | guard + theorem |
| no admissible candidate | `refused` | as expected | P5, P12 | guard |
| right claim, proven / tested under `Rt` | code | as expected | P14 | guard |
| other code, other id, other site prefix, other name, whitespace | `unmetAssurance` | as expected | P15 | guard |
| no claim, too weak, too narrow | refused | as expected | P16 | theorem (+ guard) |
| further requirement unmet / met / too narrow | refused / code / refused | as expected | P17 | guard (+ theorem) |
| site unavailable / wrong target / invalid name | `siteUnavailable` / `siteMismatch` / `invalidName` | as expected | P18 | guard (+ theorem) |
| frontend refuses the lowering | `notLowerable` | not exercised (as registered) | P18 | — |

## Negative controls

| Control | Serves | Result |
|---|---|---|
| NC1: oracle `8*x//10`; oracle `+1` at `65535`; a run one line short | P19 | each rejected, exit 1 (log). The short run drops only the last line, that of `65536`, which is outside the need. A missing or reordered line inside the need is caught by the oracle's check of the order of the inputs, but no control exercises that check. |
| NC2: `direct` with `7u32` changed to `6u32`, compiled and run | P19 | rejected: 6 of 65,536 equal, only `direct` reported (log) |
| NC3: wrong subject, id, site, level, range, further | P15-P17 | each refused (guards and theorems above) |
| NC4: `Q5` with the default rule | P6 | `tie` (guard), `Q5_never_tieBroken` (theorem) |
| NC5: one field changed, per pinned record | all guards | `pinned`, `reqPinned` and `refuses` guard each changed copy unequal. This only rules out a degenerate `BEq`. The control that a failing guard fails the build is one record (that of P2) with one field (the decision) changed (log). |
| NC6: `fixed` for `needExact` and `needRustOnly` | P1 | no `Fit` (theorems) |
| NC7: WGSL with `45875u` changed to `45875.0` | P20 | rejected by naga, exit 1 (log) |

## What this result means per unit

The trial is evidence only for the rows of the correspondence table in PREREGISTRATION.md.

| Unit | Predictions that back it | Result for the unit |
|---|---|---|
| `computation-realization/relation` | P1 | P1 holds. |
| `computation-quality/requirement` | P2-P7, P11 | All hold. |
| `realization-selection/select` | P2-P12 | All hold, except the non-critical `P0` clause of P12 (falsified; finding). |
| `realization-plan/check` | P13-P20 | **P14 is refuted as registered** (its theorem clause). The others hold. P19 holds in outcome, but its method condition on the oracle was not met. P20 is validated, not executed. |

Features not tried here are not incubated by this trial. These include `notLowerable` (not
reachable with these lowerings), the theorems and modules that the correspondence table does
not list, and the features of newer drafts (`Offer`, a use's own requirements, allowed
assumptions, `StaticCost`, `f32` realizations, `Environment`, capability preselection).

## Glue (P21)

These hand-written pieces sit between the product's functions. They are all in
`ProductPath/Fixture.lean`, and the line counts are lines of code without doc comments.

| Glue | Declarations | Lines | Why it is needed |
|---|---|---|---|
| G1 | `vD`, `vS`, `vF` | 3 | No function derives `maxError` from `Accuracy`, counts divisions or gives `inputBits`. |
| G2 | `renamed` (the rename `K` to `K'`), `P0` (the empty profile) | 1 + 1 | A single profile asks one id of every candidate. Under `Pown "scale.direct.realizes"`, the claims of `split` and `fixed` do not count (P12). |
| G3 | `candidate`, `built` | 4 + 4 | `Selection.Candidate` has no constructor from a `Plan`. The subject must be computed with `Plan.code?` and `subject` under the same function name that is later passed to `Plan.check`. `built` unwraps the `Except` of `Plan.code?`; the theorems `cD_built`, `cS_built`, `cF_built` and `cD2_built` (`rfl`) show that its fallback is not taken for the candidates of the trial. |
| G4 | `chosenName`, `rustOf`, `wgslOf` | 4 + 6 + 6 | The decision names a candidate by a string. The plan and the lowering have types that depend on the realization, so the lookup is a match on the name. |

`rustPath` and `wgslPath` only compose these pieces with `selectWith` and the printer. The
needs, fits, bounds, requests, sites and the issuer's claims are inputs of the use. The
emitter, the driver, the oracle and the guard helpers (`pinned`, `refuses`, `refusesOwn`,
`expectedReq`, `askedOf`) are test harness.

## Findings

- The fixture of the preregistration lists `wordInterface` and `wordConvention` "from
  `Examples`". They are declared in `Evidentc.Realization.Plan`, and this trial uses them
  from there.
- The function name is passed twice: once to `Plan.code?` in the candidate builder, for the
  subject the selection reads, and once to `Plan.check`. When the two differ (`scale2`
  against `scale`), the claim that the selection accepted does not meet the check (P15, last
  case). Nothing in the product ties the two together. The glue G3 has to use the same name.
- An empty profile (`P0`) admits candidates without claims. The record states `profile :=
  some []` (P12).
- For P14, the clause about exactness concerns which need the plan carries. Proposal, not a
  change: a future preregistration should state the accuracy of the theorem as the need's.

## Not established

- The oracle was written from `floor(7x/10)` alone. However, its author is the same person
  who had read the Lean development and the generated texts before writing it, so the
  preregistered condition "written without reading the Lean development" is not met in the
  strict sense. Its independence is only that it computes with unbounded Python integers from
  the formula.
- The WGSL was not executed. Its agreement with the model at runtime is not tested.
- The printers are trusted (`Plan.lean` says so). The theorems are about the syntax trees,
  and the guards compare texts.
- The theorems of P16 and P17 are on `pD` only. P15's cases are the five listed.
