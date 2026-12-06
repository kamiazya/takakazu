# end-to-end-request

Four experiments each supply one layer of a compiler for the `u32` programs of the shared IR:
the frontend of `model-frontend` reads a Lean definition into a model and translates it to an
`Ir.Program`; `transform-composition` states a contract for passes and its composition, with
the `u32` rewrite as a pass; `target-capabilities` gives open target adapters, each with its own
legality and a soundness obligation; `conformance-harness` gives comparator contracts, the
verdict of a run, and a Rust runner. This experiment states what a caller asks for and gets
back: a strict compilation request, compiled through those layers, whose end-to-end theorem is
composed from their theorems with no new proof per model. [PREREGISTRATION.md](PREREGISTRATION.md)
fixes the hypotheses, acceptance criteria and negative controls.

## The request

```
CompilationRequest = model (ModelFrontend.Model) + target + function name + guarantee (ConformanceHarness.Contract)
Target             = OpenAdapter + pass (IR to IR, exact, decidable precondition) + bridge (pass.post -> adapter.legal)
compile request    = CompiledArtifact (program, program after the pass, target AST, printed text)  or  Unsupported reason
```

`compile` refuses, and substitutes nothing, when:

- the required guarantee is not implied by the adapter's (`Unsupported.guarantee`, with both);
- the frontend's translation refuses the model (`Unsupported.frontend`, with its diagnostic;
  `compile_frontend_unsupported`, for every request);
- the program does not meet the pass's precondition (`Unsupported.precondition`, with the
  pass's diagnostic and the adapter's own issues of the program).

What an open adapter provides is exact: its obligation `OpenAdapter.sound` is equality of
values, so its guarantee is the contract `exactBits`. `OpenAdapter.offers` is not consulted:
`adapterGuarantee` follows from `sound`, which every open adapter keeps, and `rustOpenAdapter`
and `wgslOpenAdapter` offer `exact` (`openAdapters_offer`). The order `implies` on contracts is proven
sound for `Contract.accepts` (`implies_sound`): exact bits imply exact bits and equality up to
NaN, and nothing else; a tolerance in ulps rejects NaN words that exact bits accept, and a
declared failure is a different observation. The half of `compile_sound` about the contract is
not separate evidence: it follows from the half about the value, since equal values give equal
words, which exact bits accept (`exactBits_obs_some`), and from `implies_sound`.

The proofs compose: the adapter is a pass whose soundness is `OpenAdapter.sound`
(`OpenAdapter.toPass`); the target's pass followed by the adapter is `Pass.comp` with the
target's bridge (`Target.chain`); `compile_sound` applies `Pass.Exact.comp` and
`Pass.Exact.eval_eq` to it and `Model.toProgram_eval` to the frontend's program. A request for a
model then needs only `compile_ok`, with the existing theorem that the frontend translates the
model, and the model's `denote_eq`.

The Rust and WGSL targets (`rustTarget`, `wgslTarget`) are the open adapters with the rewrite of
`transform-composition` before them; the bridge is `legalFor_of_checked`, since the rewrite
establishes the IR check. The route therefore requires the IR check, which is stronger than
Rust's own legality: a program that Rust's adapter would emit but the check refuses (a rotation
by 0) is refused for Rust as well.

## Execution

`lake exe report spec SUITE` prints the test specification of `conformance-harness` for the
requests of one model and target, with the requests' guarantees as the contracts, and
`lake exe report source SUITE` the text of the artifacts that `compile` returns. For each model,
`check.sh`:

- builds the vectors of the model's own experiment and runs that experiment's independent
  oracle (`check_vectors.py`) on them first;
- compiles the Rust text with rustc and runs it with the shared runner of `conformance-harness`
  (`runner/harness.rs`, included unchanged by `runner/rust_xoshiro128_output.rs` and
  `runner/rust_swar_byte_eq.rs`), and checks the record of the run with `verify_record.py` of
  `conformance-harness`;
- validates the WGSL text with naga (`scripts/check-generated.sh wgsl`);
- evaluates the WGSL ASTs in Lean on the same vectors (`lake exe report lean-run`), decides
  each case with `ConformanceHarness.classify` and the run with `ConformanceHarness.verdict`, and
  compares the observations with those of the Rust run with the runner's `agree`. This is the
  Lean semantics of the AST, not an execution on a GPU.

## Negative controls

| Control | Result | Where |
| --- | --- | --- |
| A guarantee beyond the adapter: `ulps:0` for Rust, `declared-failure` for WGSL | `Unsupported.guarantee` with the required contract and `exact-bits`; `nan-equal`, which exact bits imply, compiles | `Negative.ulps_refused`, `Negative.declaredFailure_refused`, `Negative.nanEqual_accepted` |
| A model outside the fragment: a conditional | refused by `model_frontend`, so no model and no request | `#guard_msgs` |
| A model the translation refuses: a `let` that binds a parameter's name again | `Unsupported.frontend` with the frontend's diagnostic | `Negative.shadow_refused` |
| A program the route's precondition refuses: a shift by a `BitVec 32` amount; a rotation by 0 | `Unsupported.precondition` with the IR check's diagnostic and the adapter's own issues (`shiftByAmountRange` for both targets; none for Rust and `wgslRotationEmulation` for WGSL for the rotation) | `Negative.shiftBy_refused`, `Negative.rotlZero_refused`, `Negative.rotlZero_wgsl_illegal` |
| A pass whose postcondition does not fit the adapter: the identity of `transform-composition` before the WGSL adapter | the target does not elaborate with the identity as its bridge, and no bridge exists; `check.sh` requires a copy with the rewrite and `legalFor_of_checked` in its place to fail the `#guard_msgs` | `#guard_msgs`, `Negative.idPass_no_bridge` |
| A mutant that Rust and WGSL agree on: xoshiro128++ with a rotation by 8 | compiles for both targets, whose ASTs agree on every input (theorem) and on every case of the runs; the verdict against the model's vectors is `fail` for the Rust run and for the WGSL ASTs | `plusPlusMutant_agree`, `plusPlusMutant_ne`, claim `mutant_control` |
| A wrong tested value | the manifest with one count changed fails verification | `tested-claims.py teeth` |

## Reuse, counted

`count.py` counts the declarations listed in `reuse.txt`, by group: before (what each model's
experiment writes to reach Rust and WGSL: its IR programs, their checks, the proofs that they
return the reference, the lowered ASTs and the lowering theorems), after (the definitions that
`model-frontend-models` reads with the frontend, its theorems that the requests cite, and the
requests, instance theorems and suites here), and per target (its `Target` value). `check.sh`
also counts the lines of the Rust runner adapters. The values are in the claim `reuse_counts`,
verified against the run. They are a proxy for the work of writing these declarations, not a
measurement of that work: a line of a request and a line of a lowering proof are not the same
effort, and what is listed is a choice that `reuse.txt` makes readable. For the SWAR comparison
the before proves the byte mask, the after the SWAR definition, whose byte mask is the existing
theorem `ModelFrontendModels.byteEq_spec`, not counted.

## Limits

- `OpenAdapter` has a field `offers` for the relation an adapter offers, which the request does
  not consult: the obligation `sound` of every open adapter is equality, so every target here
  provides `exact-bits` (`adapterGuarantee`), and an adapter whose results only satisfy less
  (equality up to NaN, a tolerance) cannot be stated without changing `target-capabilities`.
- Resolved: the names of the contracts, outcomes and verdicts were defined in `Main.lean` of
  `conformance-harness`, an executable root that cannot be imported, and were repeated here.
  They moved into its library (`Contract.name`, `Outcome.name`, `Verdict.name`, in the commit
  "conformance-harness: move the names of contracts, outcomes and verdicts into the library"),
  which `Main.lean` here uses.
- Two vocabularies of guarantees: `Relation.satisfies` of `target-capabilities` and `implies`
  here. `satisfies` is exactly the inclusion of the accepted sets
  (`Relation.satisfies_iff_accepts`), with the same correspondence as here (`exact` and
  `exactBits`, `upToNaN` and `nanEqual`, `boundedUlps` and `ulps`). `implies` is sound for the inclusion
  (`implies_sound`) but is not shown to be complete, and it is not related to `satisfies` by a
  theorem: for `ulps n` against `ulps m` with `n > m` and `m` at least the largest distance
  between two non-NaN patterns, `satisfies` holds and `implies` does not.
- The route requires the IR check, which is stronger than Rust's own legality: a rotation by 0,
  which the Rust adapter would emit, is refused for Rust.
- The package holds the requests of two models besides the request itself, so the unit depends
  on the model experiments `xoshiro128-output` and `swar-byte-eq`; whether it is independent of
  one model (`common.generality`) is in doubt.
- The WGSL artifacts are validated by naga and evaluated in Lean, not run on a GPU.

## Deviations from the pre-registration

- H4 allowed one instance theorem to cite `ModelFrontendModels.byteEq_spec`, which trusts
  `Lean.ofReduceBool`. None does: the SWAR instances are stated against the SWAR definition, so
  no theorem here is named with `--native`.
- H5 says that the WGSL text's validation by naga is recorded as a line of the record. The record
  holds the naga version that validated it (`naga-cli`); the validation itself is a step of
  `check.sh` that fails when naga rejects the text.

## Retain record

- **Question.** Can a strict compilation request over the model frontend, the pass contract, the
  open target adapters and the comparator contracts be stated so that a compiled artifact comes
  with an end-to-end theorem composed from the existing theorems, with no proof per model, and a
  request that a layer cannot meet is refused rather than weakened?
- **What was tried.** `CompilationRequest` and `compile`, with the Rust and WGSL targets after the
  rewrite pass, on the xoshiro128 output functions and the SWAR byte comparison, executed through
  the runner of `conformance-harness`, with the negative controls above.
- **Result, with the statuses of its claims** (`lake exe report manifest`): proven, the request's
  soundness and refusals (`strict_compilation`, `strict_refusal`), the six instances by
  composition (`instances_by_composition`) and the negative controls that are theorems
  (`negative_controls`); tested, the elaboration controls, the runs (`execution`,
  `mutant_control`) and the counts (`reuse_counts`); assumed, that the Rust and WGSL AST
  semantics and printers agree with rustc and WGSL; unknown, the items of `not_shown`.
- **Why it stays.** It is a demonstration over four experiments, not one of them, and it holds
  model instances (it requires `model-frontend-models`, and through it `xoshiro128-output` and
  `swar-byte-eq`). The four layers are experiments whose units are proposed for evidentc-core
  (the frontend, the pass contract, the open adapters) and test-infrastructure (the comparator
  contracts); none of them is admitted. A package that requires an experiment has a dependency
  closure forbidden for evidentc-core, evident-std-core and shared-math; and it is not a harness
  for testing other code, so test-infrastructure would misdescribe it.
- **What would change that.** Admitting the four layers into their destinations, and splitting
  the request type and `compile_sound` from the instances. The request alone would then depend
  on admitted code only and could be assessed for evidentc-core (with the comparator contracts
  it names admitted there, or replaced by evidentc's own), and the instances would move with
  their models.

## Running

```sh
bash experiments/end-to-end-request/check.sh
```

It needs Lean (through elan), Python 3, rustc and naga-cli at the versions CI pins
(`RUSTUP_TOOLCHAIN=1.97.1`, naga-cli 30.0.2). It builds the generators of
`experiments/xoshiro128-output` and `experiments/swar-byte-eq` for their vectors.
