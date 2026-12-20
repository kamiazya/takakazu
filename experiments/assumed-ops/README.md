# assumed-ops

Can the `f32` IR carry a function whose accuracy is not proven, but stated, so that a program
calls the target's own `exp` and every claim about it says which assumption it rests on? This
experiment adds *assumed operations* to the IR, with `exp` as the one instance, gives them a
relational semantics under a *contract* (a stated bound per target), lowers programs that call
them to Rust and WGSL relative to the contract, and tests the stated bounds where they can be
tested. The question, the hypotheses H1 to H8, the controls and what would refute them were fixed
before the work in [PREREGISTRATION.md](PREREGISTRATION.md); this README reports the outcome
against it, departures included.

```rust
pub fn beer_lambert(paper: f32, wash: f32, v: f32, k: f32) -> f32 {
    let a: f32 = (v) * (k);
    let y: f32 = (0.0) - (a);
    let ex: f32 = y.exp();
    let pw: f32 = (paper) * (wash);
    (pw) * (ex)
}
```

## Outcome

| Hypothesis | Outcome |
|---|---|
| H1 conservative extension | proven |
| H2 lowerings relative to the contract | proven |
| H3 contract instances (inclusion, non-vacuity, exclusion) | proven |
| H4 the channel under each contract | proven, at the predicted constants `21u` (Rust bound) and `89u` (WGSL bound) |
| H5 Rust's `f32::exp` within 1 ULP on every input of the domain | not refuted on one machine (0 of 2,237,399,042 outside); prediction `≤ 0.51` ULP met (0.5016) |
| H6 lavapipe's `exp` within `3 + 2·|x|` ULP | **refuted**: 387 inputs outside, in `x ∈ [−0.0668, −0.0306]`, error up to 1.12 times the bound; acceptance condition 4 is not met |
| H7 negative controls | each detected (control 2 see below) |
| H8 timing (information) | `exp` alone: native 1.9 times as fast as the polynomial (prediction 1.5 to 2 met); the channel: 1.2 times (prediction not met) |

The experiment therefore accepts H1 to H5 and the controls, and does **not** accept H6. Two
things are kept apart. The **specification's bound** (WGSL § 15.7.4.1, `3 + 2·|x|` ULP) is not
changed (section 7 of the pre-registration); the claim `wgsl_exp_within_bound` assumes it only of
the implementation the generated WGSL runs on, since it does not hold in general: the claim that
lavapipe meets it is recorded as `refuted`. The **Lean predicate** `wgslExp` is weaker than the
specification's bound: it reads a ULP as at most `2^-23·e^x`, which over-approximates the
specification's ULP by up to about 2 times at the bottom of a binade, so it permits results that
the specification excludes (lavapipe's results on the inputs run are within it; see Tests).

## Design

- **Assumed operation** (`AssumedOps/Contract.lean`, now `Evidentc/Assumed.lean`, `expOp` apart;
  see [After the move to the library](#after-the-move-to-the-library)): an `AssumedOp` has a
  name, an arity, a reference function, a domain and the target spellings (`x.exp()` in Rust,
  `exp(x)` in WGSL).
  A program (`AProgram`) is a list of declarations, each a core `let` of the library IR or a call
  of an assumed operation, and a core result.
- **Contract**: `allowed : AssumedOp → List F → F → Prop`. A program *permits* a result when each
  call returns some value the contract allows, each call independently (`ExecDecls`,
  `AProgram.Permits`). Nothing says two calls with the same argument agree, which matches the
  documentation of `f32::exp` ("may differ between calls").
- **Check**: an `AProgram` is checked by checking its *shape*, the core program in which a call is
  replaced by an IR expression of the same arity; core declarations are checked by the library.
- **Lowerings** (`AssumedOps/Target.lean`, `AssumedOps/Lower.lean`, now
  `Evidentc/Assumed/Target.lean`, `Evidentc/Assumed/Lower.lean`): Rust and WGSL ASTs with a
  call node whose semantics is again the contract; the core parts reuse the library's proven
  lowerings (`Evidentc.Ir.FExpr.toRust_evalF32` and its WGSL counterpart, `Ir.execLet_rel`).
- **Bound layer** (`AssumedOpsBound/Bound.lean` in
  [`experiments/assumed-ops-bound`](https://github.com/kamiazya/takakazu-retained/tree/3c1be83050ec17cca25cb949b26e66677c30db98/assumed-ops-bound), mathlib through binary32-real; the
  namespace stays `AssumedOps.Bound`): the two contracts
  `rustExp` and `wgslExp` as predicates over `BitVec 32` against `Real.exp`. **On the domain**
  `D` (finite `x`, `|x| ≤ 87`) each requires a finite `z` with `|z − e^x| ≤ c(x)·u·e^x`,
  `u = 2^-24`, `c = 2` for Rust and `c = 2·(3 + 2|x|)` for WGSL. **Outside `D` the contract permits
  every result and says nothing**; every bound theorem (H3, H4) carries the domain hypothesis
  explicitly, so "any value" never enters a bound.
- **Model**: one Beer–Lambert channel `paper * wash * exp(0 - v * k)` (`AssumedOps/Channel.lean`),
  with `exp` as the assumed call; `polyProgram` is the same channel with the library's proven
  `exp` program inlined, emitted for the timing only.
- **Manifest**: the claims, and, in this experiment's own manifest, `assumed_operations` (per
  target: the operation, arity, reference, domain, stated bound, source, status and the claim
  that assumes it). The channel's bound on Rust is *derived* with evident-std's
  `Evident.Verification.Assurance.deriveFrom`, so its status `assumed` is computed from its premises, and
  the manifest lists the assumptions it carries. The names under its key `assumptions` are the
  ones that the derivation carries from its premises, computed reading each premise as it is
  written in the manifest; they are not a complete list of what the claim rests on, and the
  check's table (`Claims.assumptionsOf`) says "not known" for it.

## Theorems

All in `Axioms.lean` (16 `#print axioms` lines; `propext`, `Classical.choice` and `Quot.sound`
only, accepted by `scripts/check-axioms.py`), except those of H3 and H4 and
`Binary32Real.exp_f32_error`, which need mathlib: they are in the `Axioms.lean` of
[`experiments/assumed-ops-bound`](https://github.com/kamiazya/takakazu-retained/tree/3c1be83050ec17cca25cb949b26e66677c30db98/assumed-ops-bound) (8 lines, the same check), whose
`check.sh` builds them. The two together print the 24 lines that this file printed before the
split.

| Claim | Theorems |
|---|---|
| H1: a program without calls is checked, permits, and prints exactly as the library program | `AProgram.checked_ofCore`, `permits_ofCore`, `AProgram.print_toRust_ofCore`, `AProgram.print_toWgsl_ofCore` |
| H2: the Rust and WGSL ASTs' results under a contract `B` are exactly the IR's permitted results under `B`; under `B ⊆ C`, within the IR's under `C`; no const-expression arithmetic in the WGSL | `AProgram.toRust_results_iff`, `AProgram.toRust_sound`, `AProgram.toWgsl_results_iff`, `AProgram.toWgsl_sound`, `AProgram.toWgsl_noConstArith`, `permits_mono` |
| The channel is checked; it permits exactly `(paper * wash) * e` for an `e` the contract allows at `y` | `Channel.program_checked`, `Channel.expNative_checked`, `Channel.program_permits`, `Channel.polyProgram_checked` |
| H3: `rustExp ⊆ wgslExp`; the library's proven `exp` meets `wgslExp` on `D`; `3.0` is not a permitted `exp(1.0)` under either | `Bound.rustExp_sub_wgslExp`, `Bound.poly_meets_wgslExp` (from `Binary32Real.exp_f32_error`), `Bound.three_not_wgslExp`, `Bound.three_not_rustExp` |
| H4: for finite `paper, wash ∈ [2^-8, 1]`, finite `v, k ≥ 0`, `v·k ≤ 16` (hypotheses that keep `y` in `D`), every permitted result is finite and within `21u` (Rust) / `89u` (WGSL) relative of `paper·wash·e^(−v·k)` in the IR's semantics | `Bound.channel_error`, `Bound.channel_error_rust`, `Bound.channel_error_wgsl` |
| Control 4: the requirement check refuses `channel_error_bound_rust=proven` | `Claims.channelRust_assumed`, `Claims.refuses_assumed_for_proven` |

The WGSL bound of H4 is a theorem in the IR's semantics (round-to-nearest-even arithmetic, the
call under the contract). It does not carry over to a WGSL implementation, whose `+`, `-`, `*`
may round either way and may be reassociated; no WGSL tolerance for the channel is derived
(`wgsl_channel_tolerance`, unknown).

## Tests

All on x86_64 Linux, Rust 1.97.1. `check.sh` runs the first group on every run; the hand-run
scripts write the committed records in `records/`, against which `check.sh` verifies the claims
(`scripts/tested-claims.py`, rules in `tested-claims.txt`).

- **Emitted code**: rustc `-Dwarnings` on `generate rust` and `generate rust-poly`; naga-cli 30.0.2
  on `generate wesl`.
- **Vectors**: `check_vectors.py` (Python, exact products rounded once) equals the Lean vectors of
  the channel's arithmetic on 216 lines; `vectors_cpu.rs` checks that the compiled `beer_lambert`
  equals `pw * exp_native(y)` under bit equality up to NaN (216 compared, 42 both NaN, 6 of them
  with different bits, 0 mismatched) and is within `21u` on the 138 lines in H4's domain
  (largest `1.2371u`). The vectors are a finite sample; they guarantee nothing beyond themselves.
- **H5, the full sweep** (`run-rust-sweep.sh`, `records/rust-exp.json`, 2026-12-06): every one of
  the 2,237,399,042 `f32` in `D`, Rust's `f32::exp` through the emitted `exp_native`, glibc 2.39,
  the binary importing `expf@GLIBC_2.27`: 0 outside 1 ULP, 0 outside the relative form, 0
  undecided; largest error 0.5016 ULP; 170,410 results are not the nearest `f32`. The run took
  about 9 seconds. This covers one binary, one C library and one machine; Rust's documentation
  allows another result on another platform, version or call, so `rust_exp_within_bound` stays
  **assumed**.
- **H5, the sample in `check.sh`**: every 4096th magnitude with both signs (546,242 inputs), the
  same checker: 0 outside, largest 0.5012 ULP. The sample runs on the C library of CI's runner
  image, and CI re-observes its version and the imported symbol. The claim of the sample names
  glibc 2.43 (Ubuntu 26.04) and `expf@GLIBC_2.27`; the claim of the full sweep keeps glibc 2.39,
  the C library of that run by hand. If CI's C library differs from the sample's claim,
  `tested-claims.py verify` fails loudly, by design, rather than passing with claims that name a
  realization CI did not run.
- **Reference** (`check_reference.py`): Rust's `f64::exp` against Python's `decimal` at 60 digits
  on 34,142 inputs, within `2^-50` relative (largest 1.000 units of `2^-53`). That the margin
  holds on the other inputs is assumed.
- **H6** (`run-gpu.sh`, `records/gpu-exp.json`, 2026-12-06): Mesa lavapipe
  (`mesa-vulkan-drivers 25.2.8-0ubuntu0.24.04.5`, llvmpipe, LLVM 20.1.2) through wgpu 30.0.2, the
  emitted WGSL `exp_native`, 69,918,722 strided and 16,777,216 pseudo-random inputs: **322 and 65
  outside `3 + 2|x|` ULP**, every one confirmed outside with the `decimal` reference
  (`check_reference.py outside-wgsl`). They lie in `x ∈ [−0.0668, −0.0306]`, where `e^x` is just
  below 1 and the bound is about 3.1 ULP; the largest error/bound is 1.1197. Elsewhere the errors
  stay below the bound; the largest absolute error is 64.3 ULP near `x = 87`.
- **The relative reading**: none of those results is outside `(3 + 2|x|)·2^-23·e^x`, the form in
  which the Lean predicate `wgslExp` reads a ULP. For `e^x` in `[2^k, 2^(k+1))` a ULP is
  `2^(k−23)`, which lies between `2^-24·e^x` and `2^-23·e^x`; reading it as `2^-23·e^x` permits up
  to twice the WGSL statement near the bottom of a binade. So `wgslExp` is weaker than the
  specification, and lavapipe's results on these inputs are within it
  (`lavapipe_exp_within_relative_reading`, tested), though not within the specification.
- **Timing** (`run-timing.sh`, `records/timing.json`, one run of 31 repetitions on a shared
  4-CPU machine, information only): `exp` over 2^22 arguments, median 13.6 ms native against
  25.5 ms polynomial; three channels over 2^22 elements, 80.7 ms against 99.6 ms.

## Negative controls

1. **M1, M2** (CPU): `exp_native(x) * 1.0000004` and `exp` of the next `f32` above `|x|`. In
   `check.sh` (every 4096th magnitude) 546,242 and 26,418 inputs outside; in the record (every
   64th) 34,959,362 and 1,687,753 of 34,959,362.
2. **GPU**: `exp(x) * 1.00000095`: 84,056,967 of 86,695,938 inputs outside. Detected, as required;
   but since the unmutated `exp` also fails on this driver, the control shows that the checker
   reports violations, not that it separates a passing realization from a failing one.
3. **Reference**: `check_reference.py` rejects a copy with one `f64` value changed by `2^-40`
   relative; `check_vectors.py` rejects a `y` one ULP off.
4. **Refusal**: `lake exe generate check channel_error_bound_rust=proven` exits 1 with
   `required proven, actual assumed; the assumptions of the claim are not known`; the manifest
   lists the three assumptions that the derivation carries (its premises also include the proven
   `channel_bound_under_rust_contract` and `rust_lowering_relative`);
   `exp_polynomial_error_bound=proven` exits 0. The check reads what is known of the assumptions
   of each claim from `Claims.assumptionsOf`. That table says "rests on no named assumption" only
   for a claim that is `proven` by a Lean theorem which the CI of this repository builds and
   whose axioms it checks (in this experiment's build, or in another experiment of this
   repository against whose list of theorems `check.sh` verifies the name), and whose evidence
   and scope state no dependence: `conservative_extension`, `rust_lowering_relative`,
   `wgsl_lowering_relative`, `program_checked` and `exp_polynomial_error_bound`. Named
   assumptions are the names that a derivation carries; they do not cover a dependence stated
   only in the text of an evidence or a scope, a proof at a pinned commit outside the CI of this
   repository, or a test. The assumptions of every such claim are "not known", and so are those
   of the derived claim, since one of its premises is proved at a pinned commit elsewhere; the
   check refuses a claim whose assumptions are not known for every requirement that reads it, so
   `rust_exp_exhaustive=tested` exits 1.
5. **Lean**: the exclusion theorems of H3.
6. **Tested claims**: `tested-claims.py teeth` on `rust_exp_sample` (a count of `check.sh`) and on
   `lavapipe_exp_within_wgsl_bound` (a count of a committed record) both fail verification.

## Not proven, assumed, unknown

- `rust_exp_within_bound` (**assumed**): Rust's documentation states no precision for `f32::exp`.
  The bound of 1 ULP is stated by this experiment for x86_64 Linux with glibc's `expf`. This is
  in tension with principle 2 of [docs/transcendentals.md](../../docs/transcendentals.md) (a
  platform function needs a stated accuracy): here the accuracy is stated by the experiment and
  tested, not stated by the target. The experiment does not change that document; it shows the
  cost of the alternative in the claims: the channel's bound on Rust is `assumed`, and the
  requirement check refuses it where `proven` is required.
- `wgsl_exp_within_bound` (**assumed**, of the implementation the generated WGSL runs on): WGSL
  § 15.7.4.1 states the bound; it does not hold in general (lavapipe does not meet it). The Lean
  predicate `wgslExp` is weaker than that bound (above).
- `rust_f32_is_ieee_binary32`, `target_semantics_faithful` (assumed): as in the library.
- That the checkers (`exp_check.rs`, `check_reference.py`) implement the Lean predicates is not
  proven; it rests on reading and on the controls.
- `wgsl_channel_tolerance`, `other_platforms` (unknown): no WGSL tolerance for the channel; no
  other target, C library, Rust version, driver or GPU was run.

## Departures from the pre-registration

- **The full sweep of H5 is not in `check.sh`.** The pre-registration put it there; it runs by
  hand in `run-rust-sweep.sh` and is committed as `records/rust-exp.json`, and `check.sh` verifies
  the claims against that record and runs every 4096th magnitude itself. It took 9 seconds here,
  so a stratified subset was not needed.
- **The package build ran without `ulimit -v`** until the split below: mathlib's build cannot
  create its threads under 4 GiB of virtual memory. Since the split this package has no mathlib,
  and `check.sh` builds it and prints its axioms under a bound of 3 GiB of resident memory
  (`scripts/lean-mem.py`); the build of the bound layer in `experiments/assumed-ops-bound` runs
  without it, and CI fetches mathlib's build cache for that one.
- **Two lemmas are copied, not imported**: `exactRat_grid` and `units_grid` in
  `AssumedOpsBound/Bound.lean` (formerly `AssumedOps/Bound.lean`) are copies of the lemmas of
  the same names in `experiments/exp-f32/ExpF32/SinCosBound.lean`, so that the bound layer does
  not depend on `experiments/exp-f32` (it depends on `experiments/binary32-real` and this
  package only, besides the library).
- **The bound layer is split into `experiments/assumed-ops-bound` (2026-12-07, after the
  results).** The pre-registration put the bound layer in this package. The module
  `AssumedOps.Bound` moved unchanged to `AssumedOpsBound.Bound` there, which requires this
  package, binary32-real and mathlib, so that this package requires evidentc only. The
  declarations keep the namespace `AssumedOps.Bound`, so the theorem names are the same. The
  `#print axioms` lines of H3, H4 and `Binary32Real.exp_f32_error` moved with it (24 lines here
  became 16 here and 8 there). The claims that these theorems prove (`contract_instances`,
  `channel_bound_under_rust_contract`, `channel_bound_under_wgsl_contract`,
  `exp_polynomial_error_bound`) stay in this experiment's manifest, unchanged, because the
  derived claim `channel_error_bound_rust` and control 4 read them; their theorems are checked
  by `experiments/assumed-ops-bound/check.sh`, not by this one. The generated Rust, WGSL,
  vectors and manifest are unchanged.
- **The bound layer moved to takakazu-retained (2026-12-14).** `experiments/assumed-ops-bound`,
  whose destination is `retain`, is kept byte for byte as at takakazu `d4100d6` in
  [kamiazya/takakazu-retained](https://github.com/kamiazya/takakazu-retained/tree/3c1be83050ec17cca25cb949b26e66677c30db98/assumed-ops-bound) (commit `3c1be83`), whose CI builds it
  and checks its axioms in that source tree. The claims that name its theorems stay here,
  and their evidence names that repository and commit; `check.sh` requires it, and checks
  `Binary32Real.exp_f32_error` against `experiments/binary32-real/Axioms.lean`. To run the
  bound layer, check out takakazu at `d4100d6` and run `bash experiments/assumed-ops-bound/check.sh`.
- **The GPU host has its own `Cargo.lock`**: the lock of `tests/gpu-conformance`, pruned
  offline by cargo to the crates this host uses (wgpu 30.0.2, pollster 1.0.3); no new crate. It
  builds with `cargo --offline --locked`.
- **Control 2 cannot discriminate** on this driver, because the unmutated run fails too (above).
- **Acceptance condition 4 is not met** (H6 refuted). It is reported, not relaxed.

## Out of scope

As section 8 of the pre-registration: choosing between the polynomial and the native `exp` from
a requirement profile beyond the one refusal; shared subexpressions across outputs; assumed
operations other than `exp`, other arities, and the indexed, array and `u32` families; a WGSL
tolerance for the channel; other platforms, Rust versions, drivers and hardware; changes to
`docs/transcendentals.md` or to the library, including its capability interface
`Evidentc.Backend` (moved from experiments/target-capabilities). In that vocabulary the
contract reads: `exp` is library-backed in Rust and native in WGSL;
relation: within the stated bound; assurance: assumed. It is not imported, because its
`Relation.boundedUlps n` has a constant `n`, and WGSL's bound depends on `x`.

## Running

```sh
bash experiments/assumed-ops/check.sh          # proofs, generation, tests, verification of the records
bash experiments/assumed-ops/run-rust-sweep.sh # by hand: H5 in full, writes out/rust-exp-record.json
bash experiments/assumed-ops/run-gpu.sh        # by hand, needs lavapipe: H6, out/gpu-exp-record.json
bash experiments/assumed-ops/run-timing.sh     # by hand: H8, records/timing.json
```

The two run scripts fail unless their fresh record equals the committed one, the date apart. When
a tool, driver or count changes, the claims are stale: if the new run is the one to claim, copy
the fresh record into `records/`, update the claims in `AssumedOps/Claims.lean`, and regenerate.

`claims.pin` is one line per claim record of the manifest (id, status, digests of the evidence
and scope texts, the assumptions and premises it carries) with the entry of the generator's
assumption table for that id, as `lake exe generate assumptions` prints it, and one line per
claim id for the subject table and the range table that the check reads (`generate subjects`,
`generate domains`: none for every id, since `runCheckWith` reads neither) and one per
requirement that `check.sh` asks (`generate requires`). `claims.expect` is written by hand: the
number of records of each claim id. `check.sh` fails unless the committed pin equals what the
generator gives and the counts equal `claims.expect` (`scripts/claims-pin.py verify`), so a
replaced evidence, a dropped record, a changed status, a rewritten table entry or requirement
changes a committed file, and a dropped record fails even after the pin is regenerated. After an
intended change of the claims, the tables or the requirements, in this directory, edit
`claims.expect` by hand if the claims changed, then run
`python3 -I ../../scripts/claims-pin.py verify claims.pin --update --table out/assumptions.txt --subjects out/subjects.txt --domains out/domains.txt --requires out/requires.txt --expect claims.expect out/manifest.json`,
and review the diff of `claims.pin`. The manifest is a deterministic function of the committed
source, so the pin changes only when that source does. A digest fixes a text, not its adequacy.
It does not detect a generator, a pin and the expectation changed together (the diff shows the
change; only review judges it), nor evidence whose text is unchanged while what it names changed
(the digest is of the text). It does not pin the manifest's `assumed_operations`, and that the
generator prints the tables and the requirements that the check reads is known by reading the
source only.

## After the move to the library

2026-12-07. The general part of this experiment moved to the evidentc library at the repository
root, in namespace `Evidentc.Assumed` (it was `AssumedOps`), otherwise unchanged:

- from `AssumedOps/Contract.lean`, everything but `expOp`, to `Evidentc/Assumed.lean`: the
  program family with calls of assumed operations (`AssumedOp`, `Decl`, `AProgram`), its check,
  contracts (`Contract`, `Contract.Sub`), the relational semantics (`ExecDecls`,
  `AProgram.Permits`) and the theorems of H1 (`AProgram.checked_ofCore`, `permits_ofCore`) and
  `permits_mono`;
- `AssumedOps/Target.lean` to `Evidentc/Assumed/Target.lean`: the Rust and WGSL functions with
  calls, their semantics and printers (`Rust.FnDef.print_ofCore`, `Wgsl.FnDef.print_ofCore`);
- `AssumedOps/Lower.lean` to `Evidentc/Assumed/Lower.lean`: the lowerings and the theorems of H1
  (`AProgram.print_toRust_ofCore`, `AProgram.print_toWgsl_ofCore`) and H2
  (`AProgram.toRust_results_iff`, `AProgram.toRust_sound`, `AProgram.toWgsl_results_iff`,
  `AProgram.toWgsl_sound`, `AProgram.toWgsl_noConstArith`).

This experiment keeps `expOp` (in `AssumedOps/Contract.lean`, namespace `AssumedOps`), the channel,
the claims and the generator, which import the library's modules and open `Evidentc.Assumed`; the
bound layer stays in `experiments/assumed-ops-bound`. The statements of the hypotheses, their
outcomes, the claims (status, evidence and scope) and the generated files are unchanged. The
claims of this experiment and of experiments/exp-realization-choice still name the theorems by
their names before the move: `AssumedOps/Names.lean` declares each old name as a theorem with the
moved theorem's statement, proven by it (and `AssumedOps.AProgram.ofCore` as the moved
definition), and `AssumedOps/Target.lean`, which the claim `target_semantics_faithful` names,
imports `Evidentc.Assumed.Target`. `Axioms.lean` prints the axioms of both names of each moved
theorem; only `Axioms.lean` imports `AssumedOps/Names.lean`, so the modules that open both
namespaces see one name for each theorem.

## Calls of two arguments

2026-12-14, incubation of a change to the library's `Evidentc.Assumed`, which admits unary
calls only. The library's contracts (`allowed : AssumedOp → List F → F → Prop`), relational
semantics (`ExecDecls`, `AProgram.Permits`, the targets' `ExecLets` and `FnDef.Results`) and
lowerings (`AProgram.toRust`, `AProgram.toWgsl`) already read a call's argument list; only its
check (a call stands for `sqrt(x)`, arity 1) and its printers (the first argument only) are
unary. `AssumedOps/Binary.lean` (namespace `AssumedOps.Binary`) adds those two parts for calls of
one or two arguments, and reuses the rest unchanged:

- `checked`: the library's check of the program in which a call `y = op(x)` stands for
  `y = sqrt(x)`, as in the library, and a call `z = op(x, y)` for `z = x + y`, a core operation
  of two variables (the same rules on names, scope and reads), and every call has as many
  arguments as its operation's arity, 1 or 2.
- `rustPrint`, `wgslPrint`: the library's printers, with a call of two arguments printed as the
  method `x.powf(y)` in Rust and `pow(x, y)` in WGSL.
- H2 with calls of two arguments, proven for every checked program, every binary32 interface and
  every contract, stated as the library's with `checked` in place of `AProgram.checked`:
  `toRust_results_iff`, `toRust_sound`, `toWgsl_results_iff`, `toWgsl_sound`,
  `toWgsl_noConstArith`. Their proofs repeat the library's, which read the check only through
  the facts that the statements, the result and the core declarations are checked.
- Conservative extension: a program whose calls are all unary passes `checked` exactly when it
  passes the library's check (`checked_eq_of_unary`) and prints the library's text
  (`print_toRust_of_unary`, `print_toWgsl_of_unary`); its semantics is the library's definition,
  so it means what it did.
- `powOp` (in `AssumedOps/Contract.lean`, beside `expOp`): `x^y`, arity 2, reference `Real.rpow`,
  `x.powf(y)` in Rust and `pow(x, y)` in WGSL. No contract of it is stated, no claim names it,
  and nothing about the accuracy of `powf` or `pow` is tested.
- `powNative`, `let p: f32 = x.powf(y); return p;` (`powNative_checked`), whose printed Rust and
  WGSL are fixed by `#guard`. Negative control `refuses_wrong_arity`: the check refuses `pow`
  with one argument and with three, and the unary `exp` with two, while the library's check of
  each program's shape passes (`#guard`), so the arity rule is what refuses them.

The claims, the records, the generator and the generated files are unchanged; `Axioms.lean`
prints the axioms of the ten new theorems (36 lines). `powNative` is not generated, so rustc
and naga do not check its text in `check.sh`.
