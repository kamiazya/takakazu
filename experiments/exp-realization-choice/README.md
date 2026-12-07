# exp-realization-choice

Can a model ask for the guarantee it needs, and let the build pick the realization of `exp` that
meets it? `experiments/assumed-ops` gives the `f32` IR a call of the target's own `exp` as an
*assumed* operation and proves the Beer–Lambert channel `paper * wash * exp(0 - v * k)` within
`21·u` under the stated Rust bound of `exp`. The library's proven `exp` program can be inlined in
its place instead. This experiment puts both in a per-target table. A *request* states either a
relative error bound on the model domain and a *trust level*, or a realization by name. A
*selector* chooses a row, or refuses with the reasons for every row. The question, the
hypotheses H1 to H13, the controls and the stopping rule were fixed before the work in
[PREREGISTRATION.md](PREREGISTRATION.md). This README reports the outcome against it, departures
included.

```text
$ lake exe generate select rust 30 assumed-allowed
chosen native bound 21 cost 5
$ lake exe generate select rust 30 proven-only
chosen polynomial bound 25 cost 30
$ lake exe generate select rust 22 proven-only
refused
  native: assumption not granted: rust_exp_within_bound
  polynomial: bound too loose: required 22u, available 25u
```

`u = 2^-24`. The *model domain* `M` is that of assumed-ops: `paper` and `wash` are finite in
`[2^-8, 1]`, and `v` and `k` are finite and `≥ 0` with `v·k ≤ 16`. The reference is
`paper·wash·e^(−v·k)` over ℝ, with the inputs taken as exact.

## Outcome

| Hypothesis | Outcome |
|---|---|
| H1 inlining | proven, for every binary32 interface and every argument list |
| H2 the polynomial channel's bound | proven at the predicted `25·u` |
| H3 the table is sound | proven for both Rust rows |
| H4 soundness of the selector | proven (core and bound halves) |
| H5 no silent downgrade | proven |
| H6 "proven only" | proven for this table (from a general theorem under a well-formedness condition, which is decided on the table) |
| H7 manifest | proven |
| H8 monotonicity | proven for bound tightening, together with the feasibility half; trust tightening can choose a less accurate row, which is proven as a fact (below) |
| H9 outcomes | proven by `decide`, as pre-registered |
| H10 emitted code | tested: rustc and naga accept every emitted choice; both rows equal the Lean vectors (0 mismatched) |
| H11 oracle on the CPU | tested: 0 of 1,048,714 inputs outside the bound for either row. The prediction "largest error below `3·u`" is **not met**: the largest errors are `10.49·u` (native) and `10.59·u` (polynomial) |
| H12 WGSL on lavapipe | **not done**: the reuse condition of the pre-registration is not met (Departures) |
| H13 timing (information) | native is 1.16 times as fast as the polynomial for three channels (prediction 1.1 to 1.4 met) |
| Controls | each detected through its stated channel |

### What the table shows

The real choice in this table is **between guarantee and speed, not between accuracy and
speed**. On Rust the assumed native `exp` is stated *more* accurate (`21·u`) than the proven
polynomial (`25·u`). It is also cheaper: 5 operations of the AST against 30, and 1.16 times as
fast in one measurement. What the polynomial offers is that every step of `exp` is proven; the
native row rests on `rust_exp_within_bound`, a bound that Rust does not document and that
assumed-ops states and tests for one platform. Tightening the trust level from assumed-allowed to
proven-only therefore moves the request (Rust, `30·u`) from `native` (`21·u`) to `polynomial`
(`25·u`): it obtains a stronger assurance and a weaker bound (`trust_tightening_less_accurate`).

### Why "proven only" is a set of granted assumptions

Both Rust rows carry `rust_f32_is_ieee_binary32` and `target_semantics_faithful`, which every
generated `f32` function of the library carries. So the derived bound claims of **both** rows are
`assumed`, and the existing requirement check refuses `…=proven` for both of them
(`status_requirement_refuses_both`; `lake exe generate check
channel_error_bound_rust_polynomial=proven` exits with 1). A status cannot say "every step of
`exp` is proven". A trust level is therefore the set of assumption ids that it grants.
`proven-only` grants the target's baseline. `assumed-allowed` grants, in addition, the target's
contract of `exp` (`rust_exp_within_bound`, `wgsl_exp_within_bound`). The manifest of a choice
still lists every assumption that its claim carries.

This also clarifies control 4 of assumed-ops. That control refuses
`channel_error_bound_rust=proven` and accepts `exp_polynomial_error_bound=proven`, but the two
claims are at different layers. The first is about the generated Rust channel, so it carries the
baseline assumptions. The second is the theorem about the IR's `exp` program alone. Compared at
the same layer (the generated Rust channel), both realizations are `assumed`, as above.

### Limitation: no bound on WGSL

**Every request with a bound on WGSL is refused** (`wgsl_refused`, for every bound and trust
level). This is a limitation, not a result. Neither realization has a bound on the generated
WGSL, because WGSL's `+`, `-` and `*` may round either way and be reassociated, and no tolerance
is derived for that (`wgsl_channel_tolerance`, `wgsl_polynomial_tolerance`: unknown). The IR-level
bound of assumed-ops (`89·u` under the WGSL contract) is not a bound of the WGSL code, so it is
not entered in the table. The WGSL code of either row can be produced by naming it
(`generate wesl name native`). Its manifest then says `chosen_by: name`, and its claim is
`unknown`.

## Design

- **Rows** (`ExpRealizationChoice/Table.lean`):

  | Target | Name | Program | Level | Bound | Status of the bound claim | Assumptions carried | Cost |
  |---|---|---|---|---|---|---|---|
  | Rust | `native` | `AssumedOps.Channel.program` | library-backed | `21·u` | assumed | `rust_exp_within_bound`, `rust_f32_is_ieee_binary32`, `target_semantics_faithful` | 5 |
  | Rust | `polynomial` | `AProgram.ofCore Channel.polyProgram` | emulated | `25·u` | assumed | `rust_f32_is_ieee_binary32`, `target_semantics_faithful` | 30 |
  | WGSL | `native` | `Channel.program` | native | none | unknown | `wgsl_exp_within_bound`, `target_semantics_faithful` | 5 |
  | WGSL | `polynomial` | `ofCore polyProgram` | emulated | none | unknown | `target_semantics_faithful` | 30 |

  The level is in the vocabulary of `experiments/target-capabilities`. Here a *realization* is
  one program for the model on one target, the sense of issue #81. This is not the
  interpretation relation of `experiments/realization-relations`. Each row's bound claim is
  derived with evident-std's `EvidentStd.Assurance.deriveFrom` from its premises, so its status
  and the assumptions it carries are computed, not written. Both realizations are `AProgram`s
  and are lowered by the same checked lowerings of assumed-ops. The polynomial has no call, and
  H1 of assumed-ops makes its text the library's.
- **Cost** (`Candidate.cost`): the number of operations of the row's target AST, computed from
  it. The core `let`s are counted by `Evidentc.Cost`, and a call of an assumed operation counts
  as one `f32.exp`. It is a static count, not a time.
- **Request** (`Request`, `Ask`): a target, and either `requirement n trust` (a bound of `n·u` on
  `M`) or `byName name`.
- **Admissible** (`Candidate.admissible`): the row's bound `m` satisfies `m ≤ n`, its derived
  claim is neither `refuted` nor `unknown`, and every assumption it carries is granted.
  `Candidate.diagnose` names each failed condition and no condition the row meets
  (`diagnose_reasons`), and it is empty exactly when the row is admissible
  (`diagnose_eq_nil_iff`).
- **Selector** (`select`): among the admissible rows of the target, the least cost, then the
  least bound, then the first in the table. When no row is admissible, it returns every row of
  the target with its diagnostics. There is no default, no fallback and no second pass. `byName`
  returns the named row unchecked and records `chosen_by: name`. The mutants of the controls are
  the other values of `Mode` in `selectWith`.
- **Manifests** (`ExpRealizationChoice/Manifest.lean`). The experiment's manifest (`generate
  manifest`) has the table, the outcomes of the requests of H9, and the claims, each placed in a
  target and a layer by the table `places`, then by `Evidentc.Report.place`. The manifest of a
  choice (`generate manifest REQUEST`) has three members. `realization` gives the target, the
  chosen row, `chosen_by`, the request with the assumptions it grants, the level, the bound, the
  cost per kind, and every other row with its diagnostics. `assumed_operations` is **computed
  from the chosen program** (`assumedOpsOf`), each entry being assumed-ops' record of the
  operation on that target. `claims` is the derived claim of the chosen row, with its premises
  and assumptions.

## Theorems

All in `Axioms.lean`: 47 `#print axioms` lines, using only `propext`, `Classical.choice` and
`Quot.sound`, accepted by `scripts/check-axioms.py`. The core modules (`Inline`, `Choice`,
`Table`, `Controls`, `Manifest`) and the generator use Lean core, evident-std, evidentc and the
core of assumed-ops only. `Bound` adds mathlib through assumed-ops-bound and binary32-real, as
assumed-ops-bound does for the bounds of assumed-ops (split from assumed-ops on 2026-12-07; the
theorem names `AssumedOps.Bound.*` are unchanged).

| Claim | Theorems |
|---|---|
| H1: the inlined channel returns `z` exactly when the channel with the call permits `z` under the contract whose `exp` is the library program | `polyProgram_eq` (the renaming written out, `decide`), `polyProgram_evalWith`, `poly_iff_permits` |
| H2: on `M`, the inlined channel has a value, finite and within `25·u` | `Bound.expProgram_sub` (from `Binary32Real.exp_f32_error`), `Bound.poly_channel_error` (with `AssumedOps.Bound.channel_error`, `cm = 6`) |
| H3: each Rust row meets its bound on `M`, for every result of its Rust AST under `rustExp` | `Bound.rustNative_sound`, `Bound.rustPoly_sound`, `Bound.table_sound` |
| H4: a choice is in the table, of the target, admissible and best; on Rust it meets `n·u` | `select_sound`, `sound_select`, `Bound.select_sound_bound` |
| H5: refusal exactly when nothing is admissible, with non-empty diagnostics for every row, each naming every failed condition and only those | `select_error_iff`, `select_error_nonempty`, `noDowngrade_select`, `diagnose_eq_nil_iff`, `diagnose_reasons` |
| H6: under proven-only no assumed call | `provenOnlySafe_select`, `table_wellFormed`, `table_calls_exp_only`, `provenOnlySafe` |
| H7: `assumed_operations` lists exactly the operations called | `mem_assumedOpsOf`, `manifestExact_assumedOpsOf` |
| H8: bound tightening never chooses a larger bound; met requests stay met when loosened | `select_monotone`, `select_feasible_mono`, `trust_tightening_less_accurate` |
| H9: the outcomes | `rust30_assumed`, `rust30_proven`, `rust22_assumed`, `rust22_proven`, `rust20_assumed`, `rust20_proven`, `wgsl_refused`, `wgsl_diagnostics`, `byName_all`, `cost_native`, `cost_poly`, `rustNative_assumptions`, `rustPoly_assumptions`, `status_requirement_refuses_both` |
| Controls (Lean) | `ignoreTrust_not_provenOnlySafe`, `ignoreBound_not_sound`, `drop_not_manifestExact`, `fallback_not_noDowngrade`, `lavapipeRow_refuted`, `lavapipeTable_refuses`, `Bound.native1_not_rowSound`, `requestOrder_not_monotone` |

The bounds of H2 to H4 are statements in the semantics of the Rust AST. That the AST is what
rustc builds (`target_semantics_faithful`) and that Rust's `f32` arithmetic is binary32 with
round-to-nearest-even (`rust_f32_is_ieee_binary32`) are assumed, and so, for `native`, is
`rust_exp_within_bound`. This is why the derived claims are `assumed`.

## Tests

All on x86_64 Linux with Rust 1.97.1. `check.sh` runs every step on each run.

- **Emitted code** (H10): `generate rust` of both rows by name and of the met requests (Rust,
  30, either trust; Rust, 22, assumed-allowed) is accepted by rustc `-Dwarnings`; `generate wesl`
  of both rows by name is validated by naga-cli 30.0.2. The native rows call `exp`, and the
  polynomial rows and the proven-only choice do not (text checks). `generate rust 20
  assumed-allowed` and `generate wesl 100 assumed-allowed` exit with 1 and print both rows'
  diagnostics.
- **Vectors** (H10, `vectors_cpu.rs`), on the 216 input lines of assumed-ops. `native` equals
  `pw * f32::exp(y)` of the Lean vectors: 216 compared, 42 both NaN (6 with different bits),
  0 mismatched. `polynomial` equals the Lean value of the inlined channel: 144 compared,
  0 mismatched. The other 72 lines have no Lean value, because they are outside the domain of
  `exp`, where the IR's conversion has none.
- **Oracle** (H11, `oracle_cpu.rs`, `check_oracle.py`). The inputs are 1,048,714 points of `M`:
  the 138 in-domain vector lines, plus `2^20` pseudo-random points from xorshift32 with seed
  `0x2545F491`, in 16 strata of `v·k` by 4 strata of `log2(paper·wash)`. Both compiled rows are
  compared with the reference computed by Python's `decimal` at 60 significant digits. The f64
  reference of each line agrees with it within `2^-50` (largest difference 1.954 units of
  `2^-53`). `native`: 0 inputs outside `21·u`, largest error `10.4908·u`. `polynomial`: 0 inputs
  outside `25·u`, largest error `10.5873·u`. This is a finite sample of one binary on one machine,
  and it guarantees nothing beyond it.
- **Manifests** (`check_manifest.py`), on six choices: Rust and WGSL rows by name, and Rust 30
  under either trust level. The operations of `assumed_operations` equal the calls found in the
  emitted text, and no proven-only choice calls `exp`.
- **Requirement check**: `generate check channel_bound_polynomial=proven` passes, and
  `…channel_error_bound_rust_native=proven` and `…_polynomial=proven` both exit with 1 and
  report `actual assumed`.
- **Timing** (H13, `run-timing.sh`, `records/timing.json`; information only). One run of 31
  repetitions on a shared 4-CPU machine, with three channels per call over `2^22` elements.
  Median 93.4 ms for native against 108.5 ms for polynomial (1.16 times as fast).

## Negative controls

| # | Control | Detected by |
|---|---|---|
| 1 | `ignoreTrust` chooses `native` for (Rust, 30, proven-only) | Lean: `ignoreTrust_not_provenOnlySafe`. Test: `check_manifest.py` rejects the mutant's manifest against the native text ("the request is proven-only, and the code calls exp") |
| 2 | `ignoreBound` chooses `native` (`21·u`) for (Rust, 20, assumed-allowed) | Lean: `ignoreBound_not_sound` |
| 3 | the manifest drops the call | Lean: `drop_not_manifestExact`. Test: `check_manifest.py` rejects `--mutant drop` |
| 4 | `fallback` returns `native` for (Rust, 20, assumed-allowed) | Lean: `fallback_not_noDowngrade`. Test: the real selector exits with 1; the mutant exits with 0 and bound 21, which the bound check of `check.sh` rejects |
| 5a | a WGSL row with bound `89·u` resting on the refuted `lavapipe_exp_within_wgsl_bound` | Lean: `lavapipeRow_refuted` (the derived claim is `refuted`), `lavapipeTable_refuses` (every requirement on WGSL is refused, with `weakStatus refuted [lavapipe_exp_within_wgsl_bound]`) |
| 5b | the native row stated at `1·u` | Lean: `Bound.native1_not_rowSound`. Test: `check_oracle.py check … 1 25` finds 754,222 inputs outside `1·u` |
| 6 | `requestOrder` (costliest below 30, cheapest from 30) | Lean: `requestOrder_not_monotone` (`polynomial` at 26, `native` at 30) |
| 7 | the oracle checker | it rejects a copy with one f64 reference changed by `2^-40` relative, and a copy with one polynomial result moved to the least `f32` above `25·u` |
| 8 | tested claims | `tested-claims.py teeth` on `oracle_cpu` (a count changed by one fails verification) |

## Claims

The manifest (`lake exe generate manifest`) places every claim in a target and a layer.

| Claim | Status | Evidence |
|---|---|---|
| `polynomial_inlining` | proven | H1 |
| `channel_bound_polynomial` | proven | H2 |
| `table_sound` | proven | H3 |
| `selector_sound` | proven | H4 |
| `selector_refusal` | proven | H5 |
| `selector_proven_only` | proven | H6 |
| `manifest_exact` | proven | H7 |
| `selector_monotone` | proven | H8 |
| `selector_outcomes` | proven | H9 |
| `status_cannot_express_proven_only` | proven | `status_requirement_refuses_both` |
| `lean_controls` | proven | controls 1 to 6 |
| `channel_error_bound_rust_native` | assumed (derived) | premises: `channel_bound_under_rust_contract`, `rust_lowering_relative`, `rust_exp_within_bound`, `rust_f32_is_ieee_binary32`, `target_semantics_faithful` |
| `channel_error_bound_rust_polynomial` | assumed (derived) | premises: `channel_bound_polynomial`, `rust_lowering_relative`, `rust_f32_is_ieee_binary32`, `target_semantics_faithful` |
| `channel_error_bound_wgsl_native`, `channel_error_bound_wgsl_polynomial` | unknown (derived) | no bound; premises `wgsl_channel_tolerance`, `wgsl_polynomial_tolerance` (unknown) |
| `rust_output_parses`, `wesl_output_validates` | tested | rustc, naga-cli 30.0.2 |
| `manifest_check`, `selection_cli` | tested | `check.sh` |
| `cpu_matches_vectors` | tested | `vectors_cpu.rs` |
| `oracle_cpu`, `oracle_controls` | tested | `oracle_cpu.rs`, `check_oracle.py` |
| `wgsl_polynomial_tolerance` | unknown | no WGSL tolerance is derived |
| `wgsl_lavapipe_errors` | unknown | H12, not run: the GPU host takes one input and one output and would need new host code, so the reuse condition is not met |
| `time_measurements` | unknown | `records/timing.json`, one run, not repeated |
| Claims cited from assumed-ops (`rust_exp_within_bound`, `wgsl_exp_within_bound`, `rust_f32_is_ieee_binary32`, `target_semantics_faithful`, the channel bounds and lowerings, `wgsl_channel_tolerance`, `lavapipe_exp_within_wgsl_bound`) | as in assumed-ops | passed through unchanged |

## Not proven, assumed, unknown

- `rust_exp_within_bound` (**assumed**, from assumed-ops). Rust documents no precision for
  `f32::exp`. The native row's bound rests on this assumption, and on Rust its choice is the one
  that needs `assumed-allowed`.
- `rust_f32_is_ieee_binary32` and `target_semantics_faithful` (assumed). Every generated `f32`
  function of the library carries them, so both Rust rows do too.
- That the checkers (`check_oracle.py`, `check_manifest.py`, the bound check in `check.sh`)
  implement the Lean statements is not proven. It rests on reading them and on controls 1, 3, 4,
  5b and 7.
- That the static cost orders the rows by time is not claimed. The one measurement agrees with
  it.
- The WGSL bounds of both rows are unknown (see "Limitation: no bound on WGSL"). WGSL's `exp` on
  lavapipe is not run here (H12).

## Departures from the pre-registration

- **Tie-break.** The pre-registration says "ties broken by name". `select` breaks ties by the
  least bound, then by the order of the table. This was chosen because it made the proof of
  `select_monotone` convenient through the order `better` (cost, then bound). Ties broken by name
  would also have been monotone: names are unique within a target, so the choice is
  deterministic, and if the row `x` chosen under `n` is admissible under `n' ≤ n`, it is chosen
  again; otherwise its bound exceeds `n'`, which is at least the bound of the row chosen under
  `n'`. In this table the costs differ (5 and 30), so no tie-break is used.
- **The mutant of control 6.** The pre-registration's wording ("least cost below `n = 30`,
  greatest cost from 30 up") contradicts the choices it then states (`native` at 30,
  `polynomial` at 26). The mutant implements the stated choices: costliest below 30, cheapest
  from 30.
- **Control 5b, Lean half.** The pre-registration expected only that a table with the native row
  stated at `1·u` "does not build". Instead, `Bound.native1_not_rowSound` proves that the row
  does not meet `1·u` (`paper = wash = 1`, `v = k = 0`, and the Rust contract permits
  `exp(0) = 1 + 2^-23`). That is a stronger detection than a failed build.
- **Premises of the WGSL rows.** Section 2.3 gave the WGSL rows no premises ("—"). They are given
  premises: `wgsl_channel_tolerance` (unknown, from assumed-ops) or `wgsl_polynomial_tolerance`
  (unknown, added here), and, for the native row, `wgsl_exp_within_bound` and
  `target_semantics_faithful`. Their derived claims are then `unknown`, and the native row
  carries the WGSL contract of `exp`. H6's general theorem needs this (`WellFormed`: a row that
  calls an assumed operation carries its contract). Without it, the WGSL native row would call
  `exp` and carry nothing.
- **The lowering premise of the polynomial row.** Section 2.3 names the library theorem
  `Ir.F32Program.toRust_evalF32`. The row cites `rust_lowering_relative` instead
  (`AProgram.toRust_results_iff` of assumed-ops, which reuses that library theorem). Both rows
  are `AProgram`s lowered by the same function. H1 of assumed-ops makes the polynomial's text
  the library's.
- **H12 not done.** The GPU host of assumed-ops (`gpu/src/main.rs`) maps one input word to one
  output word through `exp_native`, and the channel takes four inputs. Running it would need new
  host code (the entry point and the buffers), not only a new shader and input list, so the
  pre-registered reuse condition is not met. Following the stopping rule, the run is not done. No
  lavapipe timing is recorded either.
- **The size of the core passed the stopping line.** Section 2.1 defines the core as the
  table, the request, the selector, the manifest *and the generator* (`Main.lean`), and section
  8 stops the work when the core passes 1,400 lines. By that definition the core had 1,505
  lines when the work was done (the modules `Inline`, `Choice`, `Table`, `Controls` and
  `Manifest` 1,343, `Main.lean` 162), and it has 1,539 now (1,377 and 162; the review added
  `diagnose_reasons` and the claim `wgsl_lavapipe_errors`). An earlier version of this README
  counted the modules only and reported the core as below the line; that was wrong. The work did
  not stop at 1,400 lines as the stopping rule requires; every hypothesis reported as proven is
  proven as stated (the axioms are checked), and nothing was weakened to fit. Against the
  expected 700 lines, the core is more than twice as large. The bound layer has 199 lines,
  against an expected 300 and a stopping line of 600.
- **The package build runs without `ulimit -v`**, as in assumed-ops: mathlib's build cannot
  create its threads under 4 GiB. The shared library is still built under the bound. CI fetches
  mathlib's build cache (`ci.json`, `mathlib-cache`).
- **Concrete binary32 facts in the bound layer** are decided by the kernel (`decide +kernel`),
  because elaborator `decide` hits its recursion limit on them. `native_decide` is not used, and
  the axioms are the standard three.

Failed predictions, which are not acceptance conditions: the largest errors of H11 are `10.49·u`
and `10.59·u`, not below `3·u`. One cause: `fl(v·k)` has a relative error of at most
`u`, and since `v·k ≤ 16`, the absolute error of the argument `y = −fl(v·k)` is at most `16·u`,
so `e^y` is off by up to about `16·u` relative. The other predictions held: `25·u` for H2, the
costs of 5 and about 30, and a timing factor between 1.1 and 1.4.

## Out of scope

As in section 10 of the pre-registration, the following are out of scope:

- the general mechanism of #81 (several realizations of any model, profiles of several claims,
  cost measures beyond the static count);
- a bound on WGSL;
- switching at run time;
- shared subexpressions across outputs (#425, step 3);
- assumed operations other than `exp`, other kernels, other platforms;
- changes to `Evidentc/`, evident-std, `Evidentc.Cost` or assumed-ops.

For the capability contract of #374 this experiment suggests three things:

- a request is a target, a bound and a set of granted assumptions, not a status;
- a per-target table of realizations, each row with a derived claim, must carry the contract of
  every assumed operation that its program calls;
- a refusal lists every row with every reason.

## Running

```sh
bash experiments/exp-realization-choice/check.sh       # proofs, generation, tests, controls, claims
bash experiments/exp-realization-choice/run-timing.sh  # by hand, after check.sh: H13, records/timing.json
```
