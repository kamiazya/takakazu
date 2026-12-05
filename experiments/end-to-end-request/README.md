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
compile request    = CompiledArtifact (program, target AST, printed text)  or  Unsupported reason
```

`compile` refuses, and substitutes nothing, when:

- the required guarantee is not implied by the adapter's (`Unsupported.guarantee`, with both);
- the frontend's translation refuses the model (`Unsupported.frontend`, with its diagnostic);
- the program does not meet the pass's precondition (`Unsupported.precondition`, with the
  pass's diagnostic and the adapter's own issues of the program).

What an open adapter provides is exact: its obligation `OpenAdapter.sound` is equality of
values, so its guarantee is the contract `exactBits`. The order `implies` on contracts is proven
sound for `Contract.accepts` (`implies_sound`): exact bits imply exact bits and equality up to
NaN, and nothing else; a tolerance in ulps rejects NaN words that exact bits accept, and a
declared failure is a different observation.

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
`lake exe report source SUITE` the text of the artifacts that `compile` returns. `check.sh`
compiles that text with rustc and runs it with the shared runner of `conformance-harness`
(`runner/harness.rs`, included unchanged by `runner/rust_xoshiro128_output.rs`) on the vectors
of the model's own experiment, after that experiment's independent oracle accepted them, and
checks the record of the run with `verify_record.py` of `conformance-harness`.

## Claims

`lake exe report manifest` prints the manifest, with each claim's status: proven (the theorems,
listed in `Axioms.lean`, which `check.sh` checks), tested (verified by `scripts/tested-claims.py`
against what `check.sh` observed), assumed (the Rust AST's semantics and printer agree with
rustc), and unknown.

## Running

```sh
bash experiments/end-to-end-request/check.sh
```

It needs Lean (through elan), Python 3 and rustc at the version CI pins
(`RUSTUP_TOOLCHAIN=1.97.1`). It builds the generator of `experiments/xoshiro128-output` for its
vectors.
