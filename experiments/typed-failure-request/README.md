# typed-failure-request

A model of `model-frontend`'s term language denotes a total function: `a / b` is
`BitVec.udiv`, `0` when `b = 0`. The strict compilation request of `end-to-end-request` refuses
every model that divides by a variable, since the IR check admits a divisor only when it is
syntactically non-zero. This experiment gives the request the failures it allows. A division
or a remainder by a zero divisor fails with the name `zeroDivisor`, of kind `mathematical`, with
the dividend as its payload. A model whose failures the requirement allows compiles to two
functions for Rust and WGSL, a status and a value. A model whose failures the requirement does
not allow is refused with a typed reason. For every model and every input, a theorem states
that the outcome read back from the two target ASTs is admitted by the declaration of
`Evidentc.Outcomes` derived from the model. [PREREGISTRATION.md](PREREGISTRATION.md) fixes the
hypotheses, the acceptance criteria and the negative controls.

## Reading of the question

The completion criteria of issue #360 (typed failure semantics and a safety-gated compilation)
ask for a successful compilation only when the requested properties are established, for
typed refusals, for Rust and WGSL realizations that share one failure semantics without making
either target's error type the specification, and for rejecting a WGSL `select` that only hides
a division by zero. Read from those criteria, this is the variant A' of the design: the
requirement is `Outcomes.Requirement`, the artifact is two `u32` functions (status and value)
whose ASTs the theorems are about, and Rust's `Result` is built from them outside the proven
part, by the runner.

## The request

```
Request   = model (ModelFrontend.Model) + target (EndToEndRequest.Target) + name + guarantee (ConformanceHarness.Contract)
            + allowed (Evidentc.Outcomes.Requirement (List (BitVec 32)))
compile   = Artifact (status and value programs, their ASTs and texts)  or  Unsupported reason
```

`compile` refuses, and substitutes nothing, when:

- the guarantee is not implied by the adapter's (`Unsupported.guarantee`, by `implies` of
  `end-to-end-request`);
- a failure of `Model.decl` is not allowed by name and kind
  (`Unsupported.failureNotAllowed name kind witness`; `compile_failureNotAllowed`);
- an obligation of `Outcomes.unmet allowed decl` is unmet (`Unsupported.unmet`;
  `compile_unmet`);
- the frontend refuses the model (`frontend`), or the model has a division and a `let`
  (`fragment`);
- the status or the value program does not meet the target pass's precondition
  (`precondition`, naming the program, with the diagnostic and the adapter's issues).

The failure semantics is `Model.run`: operands are evaluated left to right, and the first zero
divisor is the outcome. `Model.decl` has the argument lists of the length of the parameters as
its space, one failure `zeroDivisor` when the model has a division or a remainder, and the
denotation as its success value. Its witnesses are searched for among a fixed list of inputs
(`candidates`).

The two programs come from `gen`. In the value program each divisor `d` is
`select(d == 0, 1, d)` (`nz`), the form that `Expr.nonZero` admits, and on a failure the value
is the dividend. The status program has no `select`: "`d` is zero" is `((d - 1) & ~d) >> 31`
(`isZero`, `isZero_val`). It reads every parameter `p` as `p & 0`, joined with `|` (`pad`,
`eval_pad`), because rustc with `-Dwarnings` rejects a parameter that a function does not read.
A model with no division gets the frontend's own program as its value program.

### compileProgram_sound and compile_sound

`compileProgram_sound` is the composition of `compile_sound` of `end-to-end-request`, stated for
an `Ir.Program` instead of a `ModelFrontend.Model`. It uses the same parts: `Target.chain` (the
target's pass followed by its open adapter as a pass), `Pass.Exact.comp` and
`Pass.Exact.eval_eq` of `transform-composition`, `OpenAdapter.toPass_exact`, and, for the
contract, `implies_sound` and `exactBits_obs_some`. Only the input differs.
`compile_sound` starts from `Model.toProgram_eval`. Here the program is the value program,
which has a `select` that the term language does not have; in its place stands the theorem of
the generated programs (`programs_eval`, from `gen_holds`). `end-to-end-request` is not changed.

## Claims

Proven (theorem names). The axioms of each theorem are listed in `Axioms.lean` and checked:
only `propext`, `Classical.choice` and `Quot.sound`.

- **H1, typed refusal:** `compile_failureNotAllowed`, `compile_unmet`, `compile_ok_inv`. `a / b`
  with no failure allowed, or with `zeroDivisor` allowed as a `realization` failure, is refused
  with `zeroDivisor`, `mathematical` and the witness `[0, 0]` (`Negative.divEmpty_refused`,
  `Negative.divKind_refused`).
- **H2, soundness of `Decl.Admits`:** `compile_admits`, for every request. It states:
  - both ASTs have a value;
  - the outcome read back from them is admitted;
  - a failure it reports is allowed;
  - `Decl.Allowed` holds;
  - the guarantee accepts each AST's observation.

  Its parts are `programs_eval`, `gen_holds`, `admits_run`, `admits_eq` and
  `compileProgram_sound`. No proof is per model. For `a / b`, the implementation that the
  artifacts read back is `Certified divReq divDecl` of `failure-outcomes`, on either target
  (`div_certified`).
- **H3, no silent totalization:** what refuses a `select` that only hides a failure is
  `compile_admits`: at an input where the model fails, the read-back outcome must be the
  declared failure, so a status that reports success there is not admitted.
  - `compile_paired` states one direction only: where the status AST returns `0`, the value AST
    returns the denotation.
  - `div_status_zero`: for `a / b`, where the status AST returns `0`, `b ≠ 0`. Its second
    conjunct is the Lean `if` that the guard denotes, `(if b = 0 then 1 else b) = b`, not a
    statement about the AST's `select`.
  - The guarded value program with a status that always reports success passes the targets
    (`Negative.hide_assembles`), and its outcome is not admitted (`Negative.hide_not_admitted`).
- **H5, no change without failures:** `compile_noDiv_text`, for every model with no division.
  The xoshiro128++ output of `model-frontend-models` has the value text of
  `EndToEndRequest.plusPlusRust` and `plusPlusWgsl` (`plusPlus_text_eq`).

Tested (`check.sh`, recorded and verified against the manifest by `scripts/tested-claims.py`,
with a teeth control). **H4:**

- The vectors come from `oracle.py`, written from the declared semantics with Python integers.
- The Rust text of both programs is compiled by rustc with `-Dwarnings` and run by
  `runner/div.rs` and `runner/divdiv.rs`, which wrap the two functions into a `Result`.
- The WGSL text is validated by naga, and the WGSL ASTs are evaluated in Lean
  (`report lean-run`).
- `report judge` decides each case with this experiment's contract: the observed outcome must
  be the expected one, the same value, or the same failure name with the same payload. It
  decides the run with `ConformanceHarness.verdict`. The Rust and WGSL dumps must be equal
  line by line.
- The counts are in the claims `rust_execution`, `wgsl_ast_runs`, `rust_mutants` and
  `wgsl_mutants` of `lake exe report manifest`.

Assumed: that the Rust and WGSL AST semantics and printers agree with rustc and WGSL
(`rust_semantics_faithful`, `wgsl_semantics_faithful`, as in the experiments that use the shared
lowering).

Unknown: the items of the claim `not_shown`.

Refuted: none of the predictions of the pre-registration.

## Negative controls

| Control | Prediction | Result | Where |
| --- | --- | --- | --- |
| `a / b`, no failure allowed | `failureNotAllowed` | as predicted | `Negative.divEmpty_refused` |
| `a / b`, `zeroDivisor` allowed as `realization` | `failureNotAllowed` | as predicted | `Negative.divKind_refused` |
| the unguarded program `a / b` | refused, `divisorNotNonZero` | as predicted, by `EndToEndRequest.compile` and `compileProgram`, both targets | `Negative.unguarded_refused`, `Negative.unguardedProgram_refused` |
| `select(b == 0, 1, b)` with a status that is always `0` | not admitted; verdict `fail` | as predicted | `Negative.hide_not_admitted`; claims `rust_mutants`, `wgsl_mutants` |
| `ok 0` for a zero divisor, as `BitVec.udiv` | not admitted; verdict `fail` | as predicted | `Negative.leanZero_not_admitted`; same claims |
| always `zeroDivisor` | not admitted; verdict `fail` | as predicted | `Negative.alwaysErr_not_admitted`; same claims |
| `(a / b) / c`, outer divisor first | verdict `fail` where `b = c = 0`, `a ≠ 0` | as predicted | `Negative.reversed_not_admitted`; same claims |
| a wrong count in the manifest | verification fails | as predicted | `tested-claims.py teeth` |

Each control program passes the targets' check, so the targets alone do not refuse it
(`Negative.*_assembles`). `compile` never returns it, because what `compile` returns is
admitted (`compile_admits`).

## Deviations from the pre-registration

- The status program needs no `select`: `isZero` passes the IR check, so the fallback to
  `select` was not used.
- "`d` is zero" is `((d - 1) & ~d) >> 31`, not the pre-registered `((d | (~d + 1)) >> 31) ^ 1`.
  Both are free of `select` and pass the IR check; the bound for the proof `isZero_val` follows
  from `Nat.and_le_left` and `Nat.and_le_right`, with no lemma on `|`.
- The manifest places each claim with a target and a layer, as the manifests of the pull
  request "Give manifest claims a target and a layer from a shared placement table" (#413) do.
  That pull request is not on the base of this experiment, so the table `places` is local and
  the JSON is written with `Report.ManifestClaim.json`. After #413 the manifest should use
  `Report.placedClaimsJson`.

## Limits

- `allowed.space` is not checked: `compile` does not read it, and `Decl.Covers` is not shown, so
  a requirement with a wider space than the declaration's (argument lists of the length of the
  parameters) is accepted. The criterion of #360 that the domain is not silently narrowed is
  therefore not established by this request; the proven claims say nothing about that space.
- `allowed` must list exactly the declared failures (`Decl.Allowed` is both ways, through
  `unmet`): a model with no division under a requirement that allows `zeroDivisor` is refused
  with `unmet`.
- One failure name, `zeroDivisor`. The status word has two values, so a model with several
  kinds of failure would need a status per name; that is not built.
- A model with a division and a `let` is refused (`fragment`). A divisor that contains a
  division (`a / (b / c)`) is covered by the theorems but by no instance or test.
- A model whose failure none of the candidates shows is refused with `unmet`, even when the
  failure occurs elsewhere: the search for witnesses is not complete.
- The WGSL is validated by naga and evaluated in Lean, not run on a GPU.
- The status program reads every parameter as `p & 0` for rustc's lint; the IR has no way to
  mark a parameter as unread.

## Retain record

- **Question.** Can the strict request of `end-to-end-request` carry the failures it allows, so
  that a model that may fail compiles only when its failures are allowed, with a theorem that
  the target ASTs read back an outcome that the declaration derived from the model admits?
- **Proposed destination.** `retain`.
- **Why it stays.** `scripts/placement-collect.py graph` gives the same closure of 12 packages,
  the experiment's own included, for `retain`, `evidentc-core` and `test-infrastructure`; the
  other 11 are evidentc and evident-std, and the
  experiments `end-to-end-request` (itself proposed for `retain` only), `failure-outcomes`,
  `model-frontend`, `model-frontend-models`, `target-capabilities`, `transform-composition`,
  `conformance-harness`, `xoshiro128-output` and `swar-byte-eq`. A package that requires an
  experiment has a dependency closure forbidden for evidentc-core, evident-std-core and
  shared-math, and one that requires a unit proposed only for `retain` cannot leave before it.
  It is not a harness for testing other code, so test-infrastructure would misdescribe it.
- **What would change that.** Admitting `end-to-end-request`'s request and the layers under it.

## Running

```sh
bash experiments/typed-failure-request/check.sh
```

It needs Lean (through elan), Python 3, rustc and naga-cli at the versions CI pins
(`RUSTUP_TOOLCHAIN=1.97.1`, naga-cli 30.0.2).
