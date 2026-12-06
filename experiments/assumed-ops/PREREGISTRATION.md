# assumed-ops: pre-registration

This document was written before any definition, proof or check of the experiment. It fixes the
question, the design, the hypotheses with their predictions, what is proven, tested and assumed,
the negative controls, the acceptance conditions and what would refute each hypothesis, so that
the results in `README.md` can be read against it. It is not updated as the work changes; a later
deviation is recorded in `README.md` with its reason.

Notation: `u = 2^-24`. "ULP" is WGSL's unit in the last place (WGSL § 15.7.4): the distance
between the two finite `f32` values around the exact result; for a normal result `t` it is at
most `2^-23·|t| = 2u·|t|`.

## 1. Question

The `f32` IR of evidentc gives every operation one meaning in binary32 with round-to-nearest-even
(`Evidentc.Binary32.rne`), and its `exp` is a program of the IR with a proven error bound
(`Evidentc.Ir.Exp.program`, `Binary32Real.exp_f32_error`: within `6·u` relative on `|x| ≤ 87`).
A kernel that calls the target's own `exp` instead runs about 1.8 times faster on the CPU (issue
#425), but the target's `exp` has no proven bound: Rust leaves the precision of `f32::exp`
unspecified, and WGSL states `3 + 2·|x|` ULP (`docs/transcendentals.md`, which cites the WGSL
Candidate Recommendation Draft of 28 November 2026, § 15.7.4.1 and § 17.5.23).

Can the `f32` IR call an operation whose result is only *assumed* to lie within a stated bound of
a mathematical reference, with

1. a semantics that is a set of permitted results, which for a program without such a call is
   exactly the existing deterministic semantics;
2. Rust and WGSL lowerings proven correct *relative to the assumption*: whatever the target's
   realization computes, as long as it meets the target's stated bound, the lowered program's
   result is one the IR permits;
3. an error bound of a small model composed through the assumed call and proven under the
   assumption;
4. a manifest that records the assumption as `assumed`, naming the operation, the target and the
   bound, and a requirement check that refuses a program with an assumed step where a proven
   bound is required;

and does the stated bound hold, as far as tests can show, for Rust's `f32::exp` on the CI
platform and for WGSL's `exp` on Mesa lavapipe?

`exp` is the only instance in this experiment. The contract is written so that another unary
operation (`log`, `sin`, `cos` of issue #340) would be a new instance, not a new mechanism, but
no other instance is built.

## 2. Design fixed before the implementation

### 2.1 Placement and reuse

- A new experiment `experiments/assumed-ops`. Nothing under `Evidentc/`, `std/` or another
  experiment changes; one unit is appended to `governance/units.json` (section 8).
- The definitions are siblings of the library's, as `experiments/scalar-params` does: the
  program, its check, its semantics and the Rust and WGSL function definitions reuse
  `Evidentc.Ir.FExpr`, `FExpr.evalWith`, `bindParams`, `execStmts`, the checked lowerings
  `Ir.FExpr.toRust` / `Ir.FExpr.toWgsl`, their theorems (`Ir.FExpr.toRust_evalF32`,
  `Ir.FExpr.toWgsl_evalF32`), the printers and templates, unchanged.
- Two layers, as `experiments/exp-f32` has:
  - **core** (Lean core, evident-std and evidentc only): the contract vocabulary, the program
    family with assumed calls, its relational semantics, the check, the lowerings and their
    theorems, the model program, the generator (`Main.lean`), which does not link mathlib;
  - **bound** (mathlib, through `experiments/binary32-real` as a Lake path dependency): the
    concrete bound predicates of `exp` against `Real.exp`, their non-vacuity, and the composed
    error bound of the model.
- mathlib is the pinned v4.19.0 of `binary32-real`; locally its build is taken from an existing
  `.lake` by hard links, CI uses `mathlib-cache`.

### 2.2 The program family

- An **assumed operation** (`AssumedOp`) is a record: a name (`exp`), an arity (`1`), the name of
  its mathematical reference (`Real.exp`, a string in the core; the bound layer defines the
  predicate with that function), its domain in words (finite `x` with `|x| ≤ 87`) and its
  printed forms (Rust method `exp`, WGSL built-in `exp`).
- An **`f32` program with assumed calls** (`AProgram`) is an `Evidentc.Ir.F32Program` whose
  declarations are either a core declaration `(name, e : FExpr)` or a call
  `(name, op, args)`, where every argument is a variable (as the library already requires of
  `sqrt` and `trunc`: in WGSL `exp` of a literal is a const-expression, and in Rust a method call
  on a float literal of unknown type does not compile). The result is an `FExpr`. A call is a
  declaration, never a subterm of an `FExpr`, so `FExpr`, its semantics and its lowerings are
  reused as they are.
- The check (`AProgram.checked`) is the library's `F32Program.checked` of the program with each
  call read as a declaration of a fresh `f32` value, plus: the number of arguments equals the
  arity, and every argument is an `f32` variable in scope. Names are checked as before (the
  existing `validName`; `exp` is a predeclared WGSL name, which the existing check already
  refuses as a variable name).

### 2.3 Contracts and semantics

- A **contract** over a carrier `F` is, for each assumed operation, a relation
  `allowed : List F → F → Prop` between the arguments and the permitted results. The core
  semantics is generic in it; the bound layer gives the instances.
- **Relational semantics.** `AProgram.Permits ops C args z`: there is a run of the program in
  which every core declaration and the result take their value from `FExpr.evalWith ops`, and
  every call returns *some* value `y` with `C.allowed op xs y`, chosen independently at each
  call. Independence per call is chosen because Rust's documentation says the precision of
  `f32::exp` may differ between two calls in one run; a realization that is a fixed function is
  a special case.
- **Outside the domain.** A call whose argument lies outside the operation's domain (a NaN, an
  infinity, `|x| > 87`) permits every result, a NaN included. A model that wants a bound must
  prove its arguments stay in the domain. This was preferred to giving the call no value
  (`none`, as the IR does for `ofBits` of a non-normal pattern) because the targets do return a
  value there, which the program then uses; giving it none would make the lowering theorem say
  nothing about such inputs rather than say that anything may happen.
- **One IR contract per target, and a shared one.** The IR does not give `exp` one bound: each
  target states its own (section 2.4), and the IR semantics is taken under a contract `C`. The
  lowering to target `t` is correct relative to `C` whenever the target's stated bound implies
  `C` (`B_t ⊆ C`). For a program lowered to both targets the shared contract is the looser,
  `C_wgsl`, which `B_rust` implies. This departs from principle 1 of `docs/transcendentals.md`
  ("one meaning in the IR") for assumed operations only; the deterministic operations keep their
  one meaning, and a program without assumed calls is unaffected (H1).

### 2.4 The stated bounds of `exp`

Both are stated on the domain `D`: finite `x` with `|x| ≤ 87`, the domain of the proven
polynomial, so that the two realizations of a model's `exp` cover the same inputs and `e^x` and
its neighbourhood stay normal.

| Contract | Bound on `D` | Source | Status |
|---|---|---|---|
| `B_rust`: Rust 1.97.1, `f32::exp`, on x86_64-unknown-linux-gnu | `z` finite and `|z − e^x| ≤ 2u·e^x` (at most 1 ULP) | **none in Rust's documentation** (section *Unspecified precision* of `f32::exp`, Rust 1.97.1). The bound is stated by this experiment for the platform on which CI runs, where `f32::exp` is a call of the C library's `expf` (glibc). It is tested on that platform (H5), not documented | `assumed` |
| `B_wgsl`: WGSL `exp(x)` on `f32` | `z` finite and `|z − e^x| ≤ (3 + 2·|x|)·2u·e^x` | WGSL CRD of 28 November 2026, § 15.7.4.1 (the accuracy table, row `exp`: `3 + 2·|x|` ULP) and § 17.5.23, as cited in `docs/transcendentals.md`; not re-read for this experiment | `assumed` |

- Both are relative over-approximations of the ULP form: a result within `n` ULP of a normal
  `e^x` is within `n·2u·e^x`, so the Lean predicate permits at least what the target's statement
  permits, and a theorem under it holds under the statement. The tests check the ULP form (the
  statement itself) and report the relative error too.
- `B_rust ⊆ B_wgsl` on `D` (`2 ≤ 2·(3 + 2|x|)`).
- The Rust bound is the one decision of this experiment that conflicts with principle 2 of
  `docs/transcendentals.md` ("a platform function needs a stated accuracy"): Rust states none.
  The experiment keeps the Rust contract, records it as an assumption tied to the platform and
  the C library, and does not change the document. Whether such a contract may be admitted
  outside an experiment is a decision for the maintainer, and is reported, not taken.
- Special values are outside `D` and unconstrained (section 2.3). What each target returns at
  `±0` (inside `D`: `1` is permitted, and so are its neighbours within the bound), `±∞`, NaN and
  `|x| > 87` is recorded as observed, without a claim.

### 2.5 Lowerings

- Rust: a call declaration prints `let y: f32 = x.exp();`; WGSL: `let y: f32 = exp(x);`. The
  other declarations and the result are printed by the library's lowerings.
- The target ASTs are siblings of `Evidentc.Rust.F32FnDef` and `Evidentc.Wgsl.F32FnDef` with the
  call as an extra kind of `let`. Their semantics is relational in the same way: a call returns
  any value that the *target's* stated bound allows (`B_t`), each call independently.

### 2.6 The model

The Beer–Lambert channel of #425, one channel: `paper * wash * exp(0 - v * k)`, `f32`
parameters `paper`, `wash`, `v`, `k`. The negation is `0.0 - y`, which is exact (the IR has no
negation and a literal cannot be negative, as in the `sin` programs). Declarations:
`a = v * k`, `y = 0.0 - a`, `e = exp(y)` (the call), `pw = paper * wash`, result `pw * e`.

Model domain `M`: `paper`, `wash` finite in `[2^-8, 1]`, `v`, `k` finite and `≥ 0` with
`v·k ≤ 16` (real product). On `M` the argument of the call is in `D`, and every intermediate
and the result are normal (the result is at least about `2^-40`). The reference is
`paper·wash·e^(−v·k)` over ℝ with the inputs taken as exact.

The same channel with the proven polynomial (the declarations of `Evidentc.Ir.Exp.program`
inlined after `y`) is generated for the timing only (H8); its composed bound is out of scope.

### 2.7 Manifest and requirement check

- The generator's manifest has the claims of the existing kind (`Evidentc.Claim`: id, status,
  evidence, scope) and a member `assumed_operations` listing, for each assumed operation and
  target: the operation, arity, reference, domain, bound, source and the id of the claim that
  assumes it.
- The two contracts are the claims `rust_exp_within_bound` and `wgsl_exp_within_bound`, status
  `assumed`, evidence the source of section 2.4, scope the bound on `D`, following the assumed
  claims of `experiments/exp-f32` (`rust_f32_is_ieee_binary32`, `wgsl_f32_ast_semantics_scope`).
- A claim about the generated code that rests on an assumption is derived with evident-std's
  `EvidentStd.Assurance.combine` from its premises (the proven theorem and the assumed claims),
  so its status is computed, not written: the channel's bound on Rust is `assumed` because
  `rust_exp_within_bound` and `rust_f32_is_ieee_binary32` are. The manifest renders such a claim
  with an extra key `assumptions` (the ids it carries); the other keys are those of
  `Evidentc.Claim.json`.
- The requirement check is the library's (`runCheck`, levels `proven` and `tested`).

## 3. Hypotheses

What each hypothesis rests on is marked **proven** (a Lean theorem, named in `README.md`),
**tested** (a run with stated tools, platform and counts), or **assumed**.

- **H1 (conservative extension; proven).** For an `AProgram` with no call: `Permits ops C args z`
  holds exactly when the core program's `F32Program.evalWith ops args = some z`, for every
  contract `C`; its check is the core check; its printed Rust and WGSL are the core printers'
  bytes. So every existing theorem about such a program carries over unchanged.
- **H2 (relative lowering correctness; proven).** For every checked `AProgram`, every binary32
  interface `ops`, every contract `C` and target `t` with `B_t ⊆ C`, and every argument list: every
  result of the Rust AST (respectively the WGSL AST) under `B_t` is permitted by the IR under
  `C`. With `B_t = C` the converse also holds (every permitted result is a result of the AST),
  so the lowering neither adds nor drops results. Expected to follow from the library's
  lowering theorems by induction on the declarations, with no new reasoning about `FExpr`.
- **H3 (contract instances; proven, bound layer).** The predicates `B_rust` and `B_wgsl` over
  `BitVec 32`, stated with `Binary32Real.toReal` and `Real.exp`, satisfy:
  `B_rust ⊆ B_wgsl`; *non-vacuity*: the proven polynomial `Evidentc.Ir.Exp.value Binary32.rne x`
  is a permitted result of `B_wgsl` for every `x ∈ D` (from `Binary32Real.exp_f32_error`, since
  `6u ≤ (3 + 2|x|)·2u`), so the WGSL contract has a realization that is proven, not assumed; and
  *exclusion*: a stated pair is not permitted by `B_wgsl` (for `x = 1`, the result `3.0`), so the
  contract is not the trivial relation. Whether the polynomial meets `B_rust` (`6u > 2u`) is not
  claimed.
- **H4 (composed bound under the assumption; proven, bound layer).** On `M`, every result that
  the channel's IR semantics permits under `C_rust` is finite and within `21·u` relative of
  `paper·wash·e^(−v·k)`, and under `C_wgsl` within `89·u`. Expected derivation: the argument
  `y = −fl(v·k)` is within `16·u` of `−v·k` (plus a term of at most `2^-150` for a subnormal
  product), which moves `e^y` by at most about `16·u` relative; the call adds its bound (`2u`,
  resp. `(3 + 2·16)·2u = 70u`); the two products add `u` each. The theorem states `21` and `89`,
  or smaller round values if the proof gives them; if the proof does not reach them, the
  constants proven are reported. These are bounds in the IR's semantics (round-to-nearest-even
  arithmetic, the call under the contract). For Rust they carry over to the generated code under
  `rust_f32_is_ieee_binary32` and `rust_exp_within_bound` (both assumed), so the manifest claim
  is `assumed`. For WGSL they do not carry over to a WGSL implementation, whose arithmetic may
  round up or down and reassociate; no WGSL tolerance for the channel is derived.
- **H5 (Rust's `exp` on the CI platform; tested).** Rust 1.97.1 (`RUSTUP_TOOLCHAIN=1.97.1`,
  release, `-O`), on x86_64 Linux: for **every** `f32` in `D` (2,237,399,042 bit patterns: the
  positive patterns `0x00000000` to `0x42AE0000` and their negatives, `-0` included), `x.exp()` is
  within `B_rust`, in the ULP form (at most 1 ULP of `e^x`) and in the relative form. Reference:
  `(x as f64).exp()` (Rust's `f64::exp`, whose own precision is also unspecified), so a separate
  check (`check_reference.py`) compares `f64::exp` with `e^x` computed by Python's `decimal`
  module at 60 significant digits on the Lean vectors and on a stratified sample (every
  `2^16`-th pattern of `D`, about 34,000 inputs) and requires agreement within `2^-50` relative;
  the ULP classification of a result is decided only when the reference is farther than that
  margin from the boundary, and an input whose classification the margin cannot decide is
  re-checked with the `decimal` reference. Prediction: the largest error is at most `0.51` ULP
  (the C library's `expf` is nearly correctly rounded), so the 1-ULP statement holds with a
  margin. The program also records the C library's version (`gnu_get_libc_version`) and checks
  that the compiled channel calls `expf` (its undefined dynamic symbols), so that the claim names
  the realization it tested. The sweep runs in `check.sh`, as the exhaustive sweep of
  `experiments/exp-f32` does.
- **H6 (WGSL's `exp` on lavapipe; tested, recorded).** On Mesa lavapipe
  (`VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/lvp_icd.json`), through wgpu 30.0.2, the WGSL
  function `exp(x)` is within `B_wgsl` in the ULP form on a stratified sweep of `D`: every bit
  pattern of `D` whose low 5 bits are zero (about 69.9 million, about 2^18 per binade) and
  `2^24` pseudo-random patterns of `D`, against the same `f64` reference. Prediction: within the
  bound on every input; the error grows roughly with `|x|` (an implementation through `exp2` of a
  rounded `x·log2(e)`), and the largest error is below half the bound. The host is a standalone
  crate in this experiment, adapted from `experiments/gpu-conformance` (its `Cargo.lock` reused,
  `cargo --offline --locked`, no new crate); the run is not in CI and writes
  `records/gpu-exp.json`, which `check.sh` verifies the claims against.
- **H7 (negative controls; tested and proven).** Section 4.
- **H8 (timing; information only, not an acceptance condition).** On the CPU (Rust 1.97.1,
  release, median of 31 runs, three channels per call as in #425), native `exp` against the
  proven polynomial: `exp` alone and the channel. Prediction: the native form is faster by a
  factor of about 1.5 to 2 (#425 measured 1.8). Recorded once by hand in `records/timing.json`, on
  a shared machine, with the rule `!unrecorded` in `tested-claims.txt`, as
  `experiments/monoid-scan` does; `check.sh` has no time threshold.

## 4. Negative controls

Each control must be detected; a control that is not detected fails the experiment.

1. **CPU checker, realizations that violate `B_rust`.** The sweep of H5, run with a mutated
   realization in place of `x.exp()`, must find at least one input of `D` outside `B_rust`:
   - `M1`: `x.exp() * 1.0000004` (the `f32` value `1 + 3·2^-23`, about `6u` relative);
   - `M2`: `exp` of the next `f32` above `|x|`, with the sign of `x` (an argument error of one
     ULP of `x`, about `2u·|x|` relative in the result, so detected for `|x|` above about 1).
   Each mutant runs on a stratified subset (every 64th pattern of `D`) to bound the time; its
   number of violating inputs is recorded.
2. **GPU checker, a realization that violates `B_wgsl`.** The WGSL host run of H6 with
   `exp(x) * 1.00000095` (the `f32` value `1 + 2^-20`, at least 4 ULP) must find at least one
   input outside `B_wgsl` (expected near `x = 0`, where the bound is 3 ULP). `M2` is not used
   here: a one-ULP argument error is within `3 + 2|x|` ULP, so `B_wgsl` permits it, which is
   recorded as a known limit of what the WGSL statement excludes.
3. **Reference check.** `check_reference.py` must reject a copy of its input in which one `f64`
   reference value is changed by `2^-40` relative.
4. **Refusal of an assumed step (the model's choice, #81).** The requirement check refuses the
   native channel where a proven bound is required: `lake exe generate check
   channel_error_bound_rust=proven` exits 1 and names the claim, its status `assumed` and the
   assumptions it carries; and, as the positive control of the same checker,
   `lake exe generate check exp_polynomial_error_bound=proven` exits 0 (the polynomial's bound,
   `Binary32Real.exp_f32_error`). The refusal is also a theorem of the core, by `decide` on the
   claims list (`refuses_assumed_for_proven`).
5. **Lean.** The exclusion half of H3 is the proven negative control of the contract: a result
   far from `e^x` is not permitted.
6. **Tested claims.** `scripts/tested-claims.py teeth` on the manifest, as every experiment with
   tested claims runs it.

## 5. What is proven, tested and assumed

| Statement | Kind |
|---|---|
| H1, H2 (the contract semantics, the check, the lowerings, conservative extension) | proven (core) |
| H3, H4 (bound predicates, non-vacuity, exclusion, composed bound under a contract) | proven (bound layer, mathlib) |
| Rust's `f32::exp` meets `B_rust` where the generated code runs | **assumed** (`rust_exp_within_bound`) |
| WGSL implementations meet `B_wgsl` | **assumed** (`wgsl_exp_within_bound`) |
| Rust's `f32` arithmetic is binary32 with round-to-nearest-even | assumed (reused from `experiments/exp-f32`) |
| The Rust and WGSL AST semantics and printers, the call included, match rustc and WGSL implementations | assumed |
| The checkers implement the Lean predicates `B_rust` and `B_wgsl` | not proven; by reading, with the controls of section 4 |
| `f32::exp` on the CI platform meets `B_rust` on every input of `D` | tested (H5), for that binary, C library and machine only; Rust's documentation allows another precision on another run |
| lavapipe's `exp` meets `B_wgsl` on the stratified sweep | tested (H6), for that driver and inputs only |
| The channel's error on WGSL | unknown (not derived) |
| Timing | information (H8) |

No claim says that a finite test is a guarantee: the exhaustive Rust sweep covers every input of
one compiled binary on one machine, and the documentation of `f32::exp` permits a different
result on another platform, Rust version, or call.

## 6. Acceptance conditions

The experiment accepts H1 to H7 when all of these hold:

1. `lake build` of the package checks every theorem of H1 to H4 and of control 4; `Axioms.lean`
   prints their axioms and `scripts/check-axioms.py` accepts them: `propext`,
   `Classical.choice` and `Quot.sound` only. No `sorry`, `admit`, `native_decide` or new axiom.
2. The generator emits Rust that `rustc -Dwarnings` accepts and WGSL that naga-cli 30.0.2
   validates, and the Lean vectors of the channel (with the call evaluated by the realization of
   the platform, the vectors of the core part matched under bit equality up to NaN) agree with an
   independent Python implementation.
3. The Rust sweep of H5 finds no input of `D` outside `B_rust`, and controls 1 and 3 are
   detected.
4. The lavapipe run of H6 finds no input outside `B_wgsl`, control 2 is detected, and the record
   is committed.
5. Control 4 behaves as stated, and `tested-claims.py verify` and `teeth` pass.
6. `python3 -I scripts/lint-experiments.py --strict .` reports no `E` finding, and nothing
   outside `experiments/assumed-ops/` changes but the one unit appended to
   `governance/units.json`.

The predictions (the `0.51` ULP of H5, "below half the bound" of H6, the factors of H8) are not
acceptance conditions: a different value within the bound is reported as a failed prediction
only.

## 7. What would refute

- **H1 or H2**: a program without calls whose permitted set differs from the core value, or a
  lowered program with a result the IR does not permit. Either is found by the proof failing; the
  weaker statement that is proven is then reported, with the reason.
- **H3**: the polynomial's bound not implying `B_wgsl` somewhere on `D`, or the exclusion failing.
- **H4**: no proof at `21u`/`89u`; the proven constants are reported. A Python or Rust run that
  finds a channel result under the native `exp` outside the proven bound on `M` would refute an
  assumption (the arithmetic or `B_rust`), not the theorem, and is reported as such.
- **H5**: one input of `D` where `x.exp()` is more than 1 ULP from `e^x` refutes `B_rust` on this
  platform. The bound is then **not** widened to pass: the claim `rust_exp_within_bound` is
  recorded as `refuted` with the input, and the Rust contract is withdrawn or restated in a later,
  separately registered step.
- **H6**: one input outside `3 + 2|x|` ULP refutes that lavapipe meets the WGSL statement; it is
  recorded with the input and the driver version, and the WGSL contract stays as the
  specification states it.
- **A control not detected** (section 4): the checker is too weak, which invalidates the
  corresponding tested claim until it is fixed.

## 8. Scope

In scope: the contract for assumed operations of the `f32` IR, `exp` as its one instance,
Rust and WGSL lowerings, the one-channel Beer–Lambert model, the manifest record, one refusal by
the existing requirement check, the tests and controls above, and the timing record.

Out of scope, each stated as such in `README.md`:

- **A model's choice between the proven polynomial and the assumed native `exp` (#81)** beyond the
  one refusal of control 4: no selection of a realization from a requirement profile, no named
  realizations, no record of which was chosen.
- **Shared subexpressions across several outputs** of one `f32` program (the three channels'
  common `paper * wash`); the timing calls three single-channel functions.
- Assumed operations other than `exp`, operations of arity other than 1, and assumed operations
  in the indexed, array or `u32` families.
- A WGSL error tolerance for the channel, and any claim about WGSL's arithmetic beyond the
  existing assumed scope (`wgsl_f32_ast_semantics_scope` of `experiments/exp-f32`).
- Platforms other than x86_64 Linux with the C library observed in CI, other Rust versions, other
  GPU drivers or hardware.
- Changes to `docs/transcendentals.md`, to the library, or to the capability interface of
  `experiments/target-capabilities`. That experiment's vocabulary (level, relation, assurance,
  named assumptions) is used in the README to describe the contract (`exp` is library-backed in
  Rust, native in WGSL; relation: within the stated bound; assurance: assumed), but it is not
  imported: its `Relation.boundedUlps n` has a constant `n`, and WGSL's bound depends on `x`.

The unit appended to `governance/units.json` is `assumed-ops/package`, proposed for
`evidentc-core` with the scope "assumed operations of the f32 IR (exp, with per-target stated
bounds), their relational semantics and lowerings relative to the assumption, Lean v4.19.0".
The package depends on mathlib through its bound layer, which is a gap for that destination
until the core modules are separated; the gap is stated, not hidden.
