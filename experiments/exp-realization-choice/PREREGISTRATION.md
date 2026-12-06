# exp-realization-choice: pre-registration

This document was written before any definition, proof or check of the experiment. It fixes the
question, the scope, the semantics, the hypotheses with their predictions, what is proven, tested
and assumed, the negative controls with the channel that must detect each, the acceptance
conditions, the stopping rule and what would refute each hypothesis, so that the results in
`README.md` can be read against it. It is not updated as the work changes; a later deviation is
recorded in `README.md` with its reason.

Notation: `u = 2^-24`. "Within `n·u`" means a finite result `z` with `|z − r| ≤ n·u·r` for the
real reference `r > 0`. `M` is the model domain of `experiments/assumed-ops` (section 2.6 there):
`paper`, `wash` finite in `[2^-8, 1]`, `v`, `k` finite and `≥ 0` with `v·k ≤ 16` (real product);
the reference is `paper·wash·e^(−v·k)` over ℝ with the inputs taken as exact.

## 1. Question

`experiments/assumed-ops` gives the `f32` IR a call of the target's own `exp` as an *assumed*
operation, with a stated bound per target, and proves the Beer–Lambert channel
`paper * wash * exp(0 - v * k)` within `21·u` under the Rust bound (`Bound.channel_error_rust`)
and `89·u` under the WGSL bound, in the IR's semantics. The same channel with the library's
proven `exp` program inlined (`Channel.polyProgram`) is generated there for the timing only. A
model therefore still has one realization per build: the author picks one program and the
other stays outside the claims (issue #81). The one place where the two meet is control 4 of
assumed-ops, a refusal by the existing requirement check.

Can a model state the guarantee it requires of the generated code — a relative error bound on
`M` and a trust level, "proven only" or "assumed allowed" — and a selector, per target, choose
between the proven polynomial and the assumed native `exp`, so that

1. what is chosen meets the request under the assumptions the request grants, by a theorem;
2. a request that no realization meets is refused with the reason for each realization, never
   met by a weaker realization;
3. "proven only" never chooses a realization that calls an assumed operation;
4. the manifest of the chosen program lists exactly the assumed operations that program calls,
   and records which realization was chosen and why;
5. tightening the requested bound never chooses a less accurate realization;

and do the emitted programs of both realizations stay within their bounds on a sample of `M`
against a high-precision oracle, on the CPU?

This is step 2 of issue #425. Step 1 (the contract) is assumed-ops; step 3 (shared
subexpressions across several outputs) is out of scope.

## 2. Design fixed before the implementation

### 2.1 Name, placement and reuse

- A new experiment `experiments/exp-realization-choice`. The name says what is chosen (a
  realization of one operation, `exp`, in one kernel) and keeps `realization-choice` free for
  the general mechanism of #81 (several realizations of any model, from a requirement profile),
  which this experiment does not build. Nothing under `Evidentc/`, `std/`, `governance/` or
  another experiment changes in this pre-registration; the unit proposed for
  `governance/units.json` (section 9) is appended when the experiment is implemented, not now.
- The package requires `experiments/assumed-ops` as a Lake path dependency and reuses, unchanged:
  `AssumedOp`, `expOp`, `AProgram`, `Contract`, `Permits`, `permits_mono`, the Rust and WGSL ASTs
  with the call node and their lowerings (`AProgram.toRust?`, `toWgsl?`, `toRust_results_iff`,
  `toRust_sound`, the WGSL counterparts), `Channel.program`, `Channel.polyProgram`,
  `Channel.program_permits`, the contracts `Bound.rustExp`, `Bound.wgslExp`, `Bound.expContract`,
  the composed bound `Bound.channel_error`, and the claims of `AssumedOps.Claims`. The library's
  `Binary32Real.exp_f32_error` is reused through assumed-ops' dependency on
  `experiments/binary32-real`. Copying assumed-ops was rejected: the selector's soundness is
  only as good as its link to those theorems, and a copy would be a second, unlinked statement.
- Two layers, as in assumed-ops:
  - **core** (Lean core, evident-std and evidentc, plus the core modules of assumed-ops): the
    realization table, the request, the selector and its theorems over the table's numbers,
    the manifest and the generator (`Main.lean`), which does not link mathlib;
  - **bound** (mathlib v4.19.0, through assumed-ops and binary32-real, as assumed-ops already
    does for its bounds): the link from each table row's number to a theorem over `Real.exp`,
    and the soundness of the selector against `M` and the reference.

  mathlib is used for the bound layer only, because the error bounds are stated against
  `Real.exp`, as in assumed-ops; no new mathlib use beyond that.

### 2.2 Vocabulary

The repository uses "realization" in two senses. In `experiments/realization-relations` a
realization is a relation between a representation type and a mathematical domain; that is not
what is chosen here, and its vocabulary is not used. Here a **realization** is, as in #81 and as
`experiments/reference-realization` uses the word for an evaluator of `e^x`, one executable
program for the model on one target. The remaining terms are taken from existing experiments
rather than invented:

- from `experiments/target-capabilities`: *level* (`native`, `emulated`, `libraryBacked`) to
  describe a realization of `exp` — WGSL's `exp` is native, Rust's `f32::exp` library-backed
  (glibc `expf`), the polynomial emulated; *diagnostic* for a reason of refusal;
- from `experiments/end-to-end-request`: a *strict request* (a target and a required
  guarantee), *refused* rather than weakened;
- from evident-std (`EvidentStd.Assurance`): claims, `deriveFrom`, statuses, the assumptions a
  derived claim carries, and the existing requirement check (`Evidentc.runCheck`).

None of these modules is imported except evident-std and assumed-ops: target-capabilities'
`Relation.boundedUlps n` has a constant `n` and `Assurance` is a total order, while here a bound
is a relative error on a model domain and `tested` and `assumed` are incomparable
(`Status.not_total`); end-to-end-request is about the `u32` family.

### 2.3 The realizations

A **candidate** is a row of a per-target table, fixed in the core as data:

| Target | Name | Program | Level of `exp` | Bound on `M` (generated code) | Premises of the bound claim | Assumed operations |
|---|---|---|---|---|---|---|
| Rust | `native` | `Channel.program` | library-backed | `21·u` | `channel_bound_under_rust_contract`, `rust_lowering_relative`, `rust_exp_within_bound`, `rust_f32_is_ieee_binary32`, `target_semantics_faithful` | `exp` (Rust) |
| Rust | `polynomial` | `Channel.polyProgram` | emulated | `25·u` (predicted, H2) | `channel_bound_polynomial` (new), the library's lowering theorem `Ir.F32Program.toRust_evalF32`, `rust_f32_is_ieee_binary32`, `target_semantics_faithful` | none |
| WGSL | `native` | `Channel.program` | native | none (`wgsl_channel_tolerance` is `unknown`) | — | `exp` (WGSL) |
| WGSL | `polynomial` | `Channel.polyProgram` | emulated | none (exp-f32's `gpu_tolerance_from_wgsl` is `unknown`) | — | none |

- A row's bound is a natural number `n` (the bound `n·u`), or none. Its claim is derived with
  `EvidentStd.Assurance.deriveFrom` from its premises, so its status and the assumptions it
  carries are computed, not written: both Rust rows are `assumed` (both carry
  `rust_f32_is_ieee_binary32` and `target_semantics_faithful`); `native` also carries
  `rust_exp_within_bound`.
- **No bound on WGSL.** Neither realization has a bound on the generated WGSL: WGSL's
  arithmetic may round either way and be reassociated, and neither assumed-ops nor exp-f32
  derives a tolerance for it. The IR-level bounds (`89·u` under `wgslExp`, and the polynomial's
  in round-to-nearest-even) are not bounds of the WGSL code and are not entered as such. On
  WGSL every request with a bound is therefore refused (H8), and the WGSL code of both
  realizations is produced only by naming a realization (section 2.4). Deriving a WGSL
  tolerance is out of scope.
- **Cost.** A row's cost is the static number of operations of its target AST: the core `let`s
  counted by `Evidentc.Cost` (`rustExpr`, `wgslExpr`, the existing kinds), and each call of an
  assumed operation counted as one operation of the kind `f32.exp`, which this experiment adds
  to its own count (not to `Evidentc.Cost`). It is a static measure of the emitted text, not a
  time; the time is information only (H11). Prediction: `native` 5, `polynomial` about 30.

### 2.4 Requests and the selector

- A **request** is a target and either
  - a requirement: a bound `n` (requiring `n·u` on `M`) and a **trust level**, or
  - a realization named explicitly (`byName`), as #81 allows.
- A trust level is a set of assumption ids that the request grants, not a status:
  - `provenOnly` grants the target's baseline assumptions, which every generated `f32` function
    of the library already carries (Rust: `rust_f32_is_ieee_binary32`,
    `target_semantics_faithful`), and no assumed operation;
  - `assumedAllowed` grants the baseline and the target's assumed-operation contracts (Rust:
    `rust_exp_within_bound`).

  A status-level requirement cannot express "proven only": the bound claims of both Rust rows
  are `assumed`, because of the baseline, so `runCheck` with `…=proven` refuses both (H8). The
  name `provenOnly` means "every step of `exp` is proven"; the baseline assumptions stay listed
  in the manifest.
- A candidate is **admissible** for a requirement `(n, trust)` when: it has a bound `m` with
  `m ≤ n`; its derived claim is neither `refuted` nor `unknown`; and every assumption it carries
  is granted by `trust`.
- `select : Request → Except (List Diagnostic) Choice` returns, for a requirement, the
  admissible candidate of least cost (ties broken by name), or, when none is admissible, an
  error with exactly one diagnostic per candidate of the target, each naming the candidate and
  every reason it fails: `boundTooLoose (required available)`, `noBound`,
  `assumptionNotGranted id`, `premiseRefuted id`, `premiseUnknown id`. There is no default
  request, no fallback and no second pass with a looser request. For `byName`, it returns the
  named candidate if the target has it, with no bound check, and records that it was named.
- A `Choice` holds the candidate, the request, how it was chosen (`requirement` or `name`) and the
  diagnostics of every candidate not chosen.

### 2.5 Manifest

The generator's manifest has, besides the claims (`Evidentc.Claim`) and the derived bound claim
of the chosen candidate rendered as in assumed-ops (with `premises` and `assumptions`):

- `realization`: the target, the chosen name, `chosen_by` (`requirement` or `name`), the
  request, the cost of each candidate, and the diagnostics of each candidate not chosen;
- `assumed_operations`: **computed from the chosen program**, one entry per call declaration's
  operation (deduplicated) on that target, with the fields of assumed-ops'
  `assumedRecords` for that target. It is not copied from the table.

### 2.6 The model

The one Beer–Lambert channel of assumed-ops, unchanged, in both realizations. The three-channel
form of #425 is used for the timing only, as three single-channel calls; sharing `paper * wash`
across channels is step 3.

## 3. Semantics

- The IR semantics is assumed-ops' relational one (`AProgram.Permits ops C`). For the native
  realization on Rust the contract is `Bound.rustExp`. The polynomial realization has no call;
  its value is the library's deterministic `F32Program.evalWith`.
- **Inlining.** The polynomial realization is the native one with its call replaced by the
  library's `exp` program. This is stated, not assumed: `Channel.polyProgram` returns on `args`
  exactly the results that `Channel.program` permits under the deterministic contract
  `expProgramContract`, which permits for `exp` at `x` exactly `Evidentc.Ir.Exp.value ops x`
  (H1). Through it, the polynomial row is an instance of the same composed bound
  (`Bound.channel_error`) as the native rows.
- The **bound of a row** is a statement about the target AST of its program: every result of the
  Rust AST (under `Bound.rustExp` for each call, for the native row; deterministic for the
  polynomial row) on inputs in `M` is within `n·u` of the reference. It is a theorem in the
  AST's semantics; that the AST is what rustc builds is `target_semantics_faithful`, and that
  Rust's `f32` arithmetic is round-to-nearest-even binary32 is `rust_f32_is_ieee_binary32`, both
  assumed, as everywhere in the library.
- Outside `M` nothing is claimed by either row; the selector's guarantee is about `M` only.

## 4. Hypotheses

What each hypothesis rests on is marked **proven** (a Lean theorem, named in `README.md`),
**tested** (a run with stated tools, platform and counts), or **information**.

- **H1 (inlining; proven, core).** For every binary32 interface `ops` and every argument list,
  `Channel.polyProgram.evalWith ops args = some z ↔ Channel.program.Permits ops
  expProgramContract args z`. Expected: by unfolding both programs; the renaming of
  `Channel.rename` must be shown not to change the values, which is the one new lemma. If the
  equivalence fails (for example on an argument outside `M` where the renamed program reads
  another name), the implication that holds is proven and the reason recorded.
- **H2 (bound of the polynomial channel; proven, bound layer).** On `M`, `Channel.polyProgram`
  over `Binary32.rne` returns a finite value within `25·u` of the reference. Expected:
  `expProgramContract ⊆ expContract (fun _ => 6)` on `D` from `Binary32Real.exp_f32_error`,
  then `Bound.channel_error` with `cm = 6`, which gives
  `(1 + u)²(1 + 16.0001·u)(1 + 6u) − 1 < 25·u`, with H1. If the proof gives a smaller round
  constant it is stated; if it does not reach `25`, the constant proven is reported and entered
  in the table.
- **H3 (the table is sound; proven, bound layer).** For each Rust row with bound `n`, the bound
  statement of section 3 holds: from `Bound.channel_error_rust` and `AProgram.toRust_sound` for
  `native`, from H2 and the library's lowering theorem for `polynomial`. Each table number is
  linked to its theorem by a lemma, so a number changed in the table breaks the build.
- **H4 (soundness of the selector; proven).** If `select` returns a choice for a requirement
  `(n, trust)`, the chosen candidate's bound `m` satisfies `m ≤ n`, every assumption its claim
  carries is granted by `trust`, its claim is neither `refuted` nor `unknown`, and (bound
  layer) every result of its Rust AST on `M` is within `n·u` of the reference.
- **H5 (no silent downgrade; proven).** `select` returns an error for a requirement exactly when
  no candidate is admissible; the error has one diagnostic per candidate, and each lists every
  failed condition. A choice is never a candidate whose bound exceeds `n`, or that has none.
- **H6 ("proven only"; proven).** If `select` returns a choice for a requirement with
  `provenOnly`, the chosen program has no call of an assumed operation, and its manifest's
  `assumed_operations` is empty.
- **H7 (manifest; proven).** For every choice, an operation is in `assumed_operations` exactly
  when the chosen program has a call declaration of it; this holds for `byName` choices too.
- **H8 (monotonicity; proven).** For a fixed target and trust level, if `n' ≤ n`, `select`
  chooses `y` for `n'` and `x` for `n`, then `bound y ≤ bound x`; and if a request is met, every
  looser request (larger `n`, or a trust level granting more) is met. Expected proof: the
  admissible set shrinks as the request tightens, and the least-cost element of a superset is
  either in the subset or has a bound above `n'`.

  Tightening the *trust level* is excluded from the accuracy half on purpose: on Rust the
  assumed native realization is stated *more* accurate (`21·u`) than the proven polynomial
  (`25·u`), so `(22, assumedAllowed) → native` while `(22, provenOnly)` is refused and
  `(30, provenOnly) → polynomial`, less accurate than `(30, assumedAllowed) → native`. This is
  proven as a fact about the table (`trust_tightening_less_accurate`), not hidden: in this
  kernel the choice is between assurance and speed, not between accuracy and speed.
- **H9 (the outcomes on this table; proven by `decide`).**

  | Request | Outcome |
  |---|---|
  | Rust, `30`, `assumedAllowed` | `native` |
  | Rust, `30`, `provenOnly` | `polynomial` |
  | Rust, `22`, `assumedAllowed` | `native` |
  | Rust, `22`, `provenOnly` | refused: `polynomial` `boundTooLoose 22 25`; `native` `assumptionNotGranted rust_exp_within_bound` |
  | Rust, `20`, either | refused, both `boundTooLoose` |
  | WGSL, any bound, either | refused, both `noBound` |
  | WGSL or Rust, `byName` | the named candidate, `chosen_by: name` |

  And the existing check: `runCheck` refuses `channel_error_bound_rust=proven` and the
  polynomial's code-level claim `=proven` alike (both `assumed`), which is why section 2.4 uses a
  set of granted assumptions.
- **H10 (the emitted code; tested).** `lake exe generate rust REQUEST` and `wesl REQUEST` emit
  the chosen realization; for the requests of H9 that are met, and for `byName` of all four rows:
  rustc 1.97.1 `-Dwarnings` accepts the Rust and naga-cli 30.0.2 validates the WGSL. Against
  the Lean vectors (216 lines as in assumed-ops): the compiled polynomial channel equals the
  Lean value under bit equality up to NaN; the compiled native channel equals
  `pw * exp_native(y)` of the vectors, as in assumed-ops.
- **H11 (against the oracle on the CPU; tested).** Rust 1.97.1, release, x86_64 Linux: each
  compiled realization on a sample of `M` — the 216-line grid's in-domain lines and `2^20`
  pseudo-random inputs from a fixed seed (stratified by `v·k` in `[0, 16]` and `paper·wash` in
  `[2^-16, 1]`) — against the reference computed with Python's `decimal` at 60 significant
  digits. Acceptance: zero results outside `25·u` (polynomial) and `21·u` (native). Prediction:
  the largest errors are below `3·u` for both (assumed-ops observed `1.24·u` for native on 138
  lines). A result outside the polynomial's bound would refute an assumption (Rust's arithmetic)
  or the checker, not H2; one outside the native bound would refute `rust_exp_within_bound` on
  this platform or Rust's arithmetic. The C library's version and the imported `expf` symbol
  are recorded, as in assumed-ops.
- **H12 (WGSL on lavapipe; tested, information about the error).** If the GPU host of
  assumed-ops can be reused with only a new shader and input list (no new crate, `cargo
  --offline --locked`), both named WGSL realizations run on Mesa lavapipe on the same sample, and
  their largest errors against the `decimal` reference are recorded. No acceptance threshold:
  no WGSL bound is claimed. If the reuse needs more than that, the run is not done and is
  recorded as not done.
- **H13 (timing; information only, not an acceptance condition).** CPU, Rust 1.97.1 release,
  three channels per call over `2^22` elements, median of 31 runs, each realization; on lavapipe
  only if H12 runs. Recorded once by hand in `records/timing.json`, labelled with the machine,
  CPU count and date, with the rule `!unrecorded` in `tested-claims.txt`. Prediction: native 1.1
  to 1.4 times as fast as the polynomial for the channel (assumed-ops measured 1.2; #425 measured
  1.8 in another setting). The selector's preference is the static cost, not this time.

## 5. Negative controls

Each control must be detected through the stated channel; a control that is not detected fails
the experiment. The mutant selectors and tables are defined in the core beside the real ones,
and each property of H4 to H8 is stated as a predicate on selectors (`Sound`, `NoDowngrade`,
`ProvenOnlySafe`, `ManifestExact`, `Monotone`), so that the real selector is proven to have it
and each mutant is proven not to.

| # | Control | Detected by |
|---|---|---|
| 1 | `selIgnoreTrust`: admissibility without the trust condition, so it picks `native` for (Rust, `30`, `provenOnly`) | Lean: `¬ ProvenOnlySafe selIgnoreTrust`, by `decide` on that request. Test: `check_manifest.py` on the mutant's manifest (emitted by `generate manifest --mutant ignore-trust`) finds an `exp` call in a choice requested `provenOnly` and exits 1 |
| 2 | `selIgnoreBound`: admissibility without `m ≤ n`, so it picks `native` (`21·u`) for (Rust, `20`, `assumedAllowed`) | Lean: `¬ Sound selIgnoreBound` |
| 3 | `manifestDrop`: the manifest's `assumed_operations` taken as empty | Lean: `¬ ManifestExact manifestDrop` on (Rust, `30`, `assumedAllowed`). Test: `check_manifest.py` compares `assumed_operations` with the calls found in the emitted text (`.exp()` in Rust, `exp(` in WGSL) and rejects the mutant's manifest |
| 4 | `selFallback`: when nothing is admissible, returns the candidate of least bound instead of an error | Lean: `¬ NoDowngrade selFallback` on (Rust, `20`, `assumedAllowed`). Test: `generate select rust 20 assumed-allowed` exits 1 and prints both diagnostics; with `--mutant fallback` it exits 0, which `check.sh` requires to be detected |
| 5a | Wrong per-target bound, refuted premise: a WGSL `native` row whose bound (`89·u`) rests on `lavapipe_exp_within_wgsl_bound`, the claim of assumed-ops that lavapipe meets `3 + 2·|x|` ULP, which is `refuted` | Lean: the row's derived claim is `refuted` (`EvidentStd.Assurance.combineStatus_refuted`), and `select` refuses every request on WGSL with `premiseRefuted lavapipe_exp_within_wgsl_bound`, by `decide` |
| 5b | Wrong per-target bound, too tight: a Rust `native` row stated at `1·u` | Lean: no lemma of H3 links `1` to a theorem, so the table with this row does not build (detected by the build, recorded with the error). Test: the H11 checker run with that bound finds inputs of the sample outside `1·u` (prediction: many, since assumed-ops observed `1.24·u`) |
| 6 | `selRequestOrder`: least cost below `n = 30`, greatest cost from `30` up, which is sound but picks `native` (`21·u`) at `30` and `polynomial` (`25·u`) at `26` | Lean: `¬ Monotone selRequestOrder` |
| 7 | The oracle | As `check_reference.py` of assumed-ops: the H11 checker rejects a copy of its input with one reference changed by `2^-40` relative, and a copy with one result moved just past its row's bound |
| 8 | Tested claims | `scripts/tested-claims.py teeth` on the manifest |

Control 5b's Lean half is an observation about the build, not a theorem; it is reported as such.

## 6. What is proven, tested and assumed

| Statement | Kind |
|---|---|
| H1 (inlining), H4–H9 (selector properties and outcomes) | proven (core) |
| H2, H3, the bound half of H4 | proven (bound layer, mathlib) |
| Rust's `f32::exp` meets `rust_exp_within_bound` where the code runs | **assumed** (assumed-ops) |
| Rust's `f32` arithmetic is binary32 round-to-nearest-even; the AST semantics and printers match rustc and naga | assumed (`rust_f32_is_ieee_binary32`, `target_semantics_faithful`) |
| The table's cost is the static operation count of the emitted text | proven by construction (computed from the AST); that it orders the realizations by time is not claimed |
| The checkers implement the Lean statements | not proven; by reading, with controls 3, 5b and 7 |
| Both Rust realizations within their bounds on the sample | tested (H11), that binary, C library and machine only |
| Errors of the WGSL realizations on lavapipe | tested as observations (H12), no bound |
| A bound of either realization on WGSL | unknown (not derived) |
| Timing | information (H13) |

No claim says that the sample is a guarantee: H11 covers `2^20` inputs of one binary on one
machine.

## 7. Acceptance conditions

The experiment accepts H1 to H11 when all of these hold:

1. `lake build` checks every theorem of H1 to H9 and of the Lean halves of the controls;
   `Axioms.lean` prints their axioms and `scripts/check-axioms.py` accepts them (`propext`,
   `Classical.choice`, `Quot.sound` only). No `sorry`, `admit`, `native_decide` or new axiom.
2. The selector is one definition used by the theorems, the generator and the manifest; the
   generator imports the core only and does not link mathlib.
3. H10 and H11 hold, with zero results outside the bounds, and the run is recorded.
4. Every control of section 5 is detected through its stated channel.
5. `tested-claims.py verify` and `teeth` pass, and `python3 -I scripts/lint-experiments.py
   --strict .` reports no `E` finding.
6. Nothing outside `experiments/exp-realization-choice/` changes but the one unit appended to
   `governance/units.json`.

H12 and H13 are not acceptance conditions. The predictions (the `25`, the cost of about 30, the
largest errors below `3·u`, the timing factors) are not acceptance conditions either: a
different value is reported as a failed prediction.

## 8. Stopping rule

- The core (table, request, selector, manifest, H1, H4–H9, controls) is expected under 700 lines
  of Lean, the bound layer under 300. If the core passes 1400 lines, the bound layer 600, or
  any Lean process needs more than 8 GiB, the work stops; what is proven is reported and the rest
  is reported as not proven, not weakened.
- H2 is proven by composing `Binary32Real.exp_f32_error`, `Bound.channel_error` and H1, with no
  new error analysis. If that composition does not close, the polynomial row's bound is entered
  as none (`unknown`), the outcomes of H9 that depend on it are recomputed and reported as a
  deviation, and no new analysis is started in this experiment.
- H1 is attempted for the channel only. A general inlining theorem for every `AProgram` is not
  attempted.
- The sample of H11 is fixed above (seed, size, strata) and is run once per realization; it is
  not re-drawn after a failure. A bound is never widened to pass a test.
- H12 stops at the reuse condition stated there.

## 9. What would refute

- **H1**: a binary32 input on which `Channel.polyProgram` and the channel under
  `expProgramContract` differ; found by the proof failing, then the weaker relation is reported.
- **H2, H3**: no proof at `25` (resp. at the table's constants); the constants proven are
  reported and the table changes to them, before the selector's outcomes are recomputed.
- **H4–H8**: a request on which the real selector violates the property. Found by the proof
  failing; the counterexample is recorded and the selector is not changed to fit the outcomes of
  H9 afterwards without recording it as a deviation.
- **H9**: an outcome different from the table above, from a table whose constants are those of
  H2 and H3.
- **H11**: one input of the sample outside `25·u` for the polynomial, or outside `21·u` for the
  native realization. The bound is not widened: the claim is recorded as `refuted` with the
  input, and the cause is reported (an assumption, or the checker).
- **A control not detected** (section 5): the corresponding property or checker is too weak,
  which invalidates the claim it supports until it is fixed.

## 10. Scope

In scope: the selector between two realizations of `exp` in one model (the Beer–Lambert channel)
on Rust and WGSL, the request with a bound and a trust level, explicit naming, the manifest
record of the choice and of the assumed operations, the inlining lemma and the polynomial
channel's bound, the tests and controls above, and the timing record.

Out of scope, each stated as such in `README.md`:

- The general mechanism of #81: several realizations of an arbitrary model, realizations other
  than the two of `exp`, a requirement profile of several claims, and cost measures beyond the
  static count.
- A bound on WGSL for either realization; requests with a bound on WGSL are refused.
- Run-time switching (as #81 excludes it).
- Shared subexpressions across several outputs (#425 step 3).
- Assumed operations other than `exp`, other kernels, other platforms, Rust versions, C
  libraries, drivers and hardware.
- Changes to `Evidentc/`, to evident-std, to `Evidentc.Cost`, or to assumed-ops. The inputs this
  experiment produces for the capability contract of #374 (a request as a granted set of
  assumptions, the per-target table, the refusal diagnostics) are reported in `README.md`, not
  built into a shared interface.

The unit proposed for `governance/units.json` is `exp-realization-choice/package`, proposed for
`retain` with the scope "a selector between the proven exp program and the assumed native exp
for one f32 model, per target, from a requested relative bound and a set of granted
assumptions, with its soundness, refusal, monotonicity and manifest theorems, Lean v4.19.0".
`retain` rather than `evidentc-core` because the selector is over one model's table and depends
on mathlib through its bound layer; the general mechanism belongs to #81 and #374.
