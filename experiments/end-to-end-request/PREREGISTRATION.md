# end-to-end-request: pre-registration

This document was written before any definition or proof of the experiment. It fixes the
question, the scope, the hypotheses, the acceptance criteria and the negative controls, so
that the results in `README.md` can be read against it. It is not updated as the experiment
changes; a later deviation is recorded in `README.md` with its reason.

## 1. Question

Four experiments each supply one layer of a compiler for the `u32` programs of the shared IR,
with its own contract:

- `model-frontend`: a Lean definition in a bounded fragment is read into a typed model, with a
  kernel-checked theorem `denote_eq` that the model is the definition, and translated to an
  `Ir.Program` with a theorem that the program returns the model's value
  (`Model.toProgram_eval`). `model-frontend-models` reads the xoshiro128 output functions and
  the SWAR byte comparison this way.
- `transform-composition`: a contract for semantics-preserving passes (`Pass`, with a
  precondition, a postcondition and a soundness field), its composition `Pass.comp` with a
  bridge from one pass's postcondition to the next one's precondition, and the `u32` rewrite as
  an exact pass (`rewritePass`).
- `target-capabilities`: open target adapters (`OpenAdapter`), each with its own legality, its
  own issues, a lowering to a target AST, a printer and the obligation `sound` that the AST of
  every legal program returns what the program returns; the Rust and WGSL adapters in that form
  (`rustOpenAdapter`, `wgslOpenAdapter`).
- `conformance-harness`: comparator contracts (`Contract`: exact bits, equality up to NaN, a
  tolerance in ulps, a declared failure), outcomes, the verdict of a run, and a Rust runner
  that applies them to an emitted function.

None of them states what a caller asks for and what it gets back. Can one strict compilation
request (a model, a target, a required guarantee) be stated over these layers so that a
successful compilation comes with an end-to-end theorem obtained by composing their existing
theorems, with no new proof per model and one small proof per target, while a request that a
layer cannot meet is refused with its reason rather than weakened?

## 2. Scope

- The models are those that `model-frontend-models` reads: the xoshiro128++ and xoshiro128**
  output functions of `xoshiro128-output`, and the SWAR byte comparison of `swar-byte-eq`. The
  targets are the open Rust and WGSL adapters of `target-capabilities`. The pass is the `u32`
  rewrite of `transform-composition`. The guarantees are the contracts of
  `conformance-harness`.
- Nothing under `Evidentc/` or `std/` changes, and none of the experiments above changes. A gap
  found in one of them is reported, not fixed here.
- The family is the scalar `u32` `Ir.Program` with one result; the relations are exact. Not in
  scope: floating point, several results, loops, state, declared failures of a model (no model
  here has one), and execution on a GPU.

## 3. Hypotheses

- **H1 (request and strict compilation).** A `CompilationRequest` holds a model (a
  `ModelFrontend.Model`), a target (an `OpenAdapter` with a route: a pass from the IR to the IR
  and a proof `bridge` that the pass's postcondition implies the adapter's legality), a
  function name, and a required guarantee (a `ConformanceHarness.Contract`). `compile` returns
  either a `CompiledArtifact` (the IR program, the program after the pass, the target AST and
  its printed text) or an `Unsupported` value with its reason: the guarantee is not implied by
  what the adapter provides, the frontend's translation refuses the model (with its
  diagnostic), or the program does not meet the pass's precondition (with the check's
  diagnostic and the adapter's own issues). There is no other outcome and no fallback: no
  other target, no weaker guarantee, no masked or changed program.
- **H2 (soundness by composition).** Proven for every request: if `compile` returns an artifact,
  then on every list of arguments of the length of the model's parameters the target AST
  evaluates to the model's denotation, and the required contract accepts the AST's observation
  where the model's is expected. The proof composes `Model.toProgram_eval`, the pass contract
  (`Pass.comp`, `Pass.Exact.comp`, `Pass.Exact.eval_eq`) with the adapter as a pass whose
  soundness is `OpenAdapter.sound`, and an implication order on contracts proven against
  `Contract.accepts`. The printed text is the adapter's printer applied to that AST.
- **H3 (refusal).** Proven for every request: if the required guarantee is not implied by the
  adapter's, or if the adapter's legality does not hold of the program after the pass, then
  `compile` returns `Unsupported`, and never an artifact.
- **H4 (instances by composition only).** For each of the three functions and each of the two
  targets, a request with the guarantee exact bits compiles, and the end-to-end theorem against
  the existing reference (`Xoshiro128Output.plusPlus`, `Xoshiro128Output.starStar`, the SWAR
  definition read by the frontend) follows from H2, the `denote_eq` theorems that the frontend
  added, the existing theorems of `model-frontend-models` (`*_toChecked`,
  `*_eq_reference`), and nothing proven about the model here. The per-target part is the
  route of each adapter: the rewrite pass and the bridge `legalFor_of_checked`.
- **H5 (execution).** The Rust text of each artifact is compiled by rustc with `-Dwarnings` and
  run by the Rust runner of `conformance-harness` (its `runner/harness.rs`, included unchanged)
  on the vectors of the model's experiment, first accepted by that experiment's independent
  oracle (`check_vectors.py`), under a specification whose contract is the request's
  guarantee; the verdict is `pass`, and the run is recorded and checked by
  `conformance-harness/verify_record.py`. The WGSL text of each artifact is validated by naga,
  recorded as a line of the record. The WGSL AST is not executed on a GPU; its observations on
  the same vectors are those of the Lean semantics of the AST, classified with
  `ConformanceHarness.classify` and decided by `ConformanceHarness.verdict` in Lean, and
  labelled as such.
- **H6 (reuse, counted).** The model-specific source lines and theorems are counted before (each
  experiment's own hand-written programs, lowerings and their proofs) and after (the
  definitions read by the frontend, the requests and the instance theorems), and the
  target-specific lines of each route. The counts are produced by a script from a list of
  declarations, not written by hand, and are a proxy for effort, not a measurement of it.

## 4. Acceptance criteria

- H1, H2, H3: definitions and theorems for every request, not examples only, each listed in
  `Axioms.lean` and depending on `propext`, `Classical.choice` and `Quot.sound` only (no
  `native_decide`, no `Lean.ofReduceBool`). Every theorem that a proven claim of the manifest
  names is in `Axioms.lean`, which `check.sh` checks.
- H4: each instance theorem is proven by applying H2 and existing theorems only; a proof that
  unfolds a model's program or AST, or reasons about its operations, does not meet H4. The
  instance theorem that cites `ModelFrontendModels.byteEq_spec` may trust `Lean.ofReduceBool`
  through it and is named with `--native` in `check.sh`; no other.
- H5: `check.sh` runs rustc, the oracles, the runner and naga, records what it observes with
  `scripts/tested-claims.py`, verifies the run records with `verify_record.py --require-pass`,
  and the manifest's tested claims against the record, with a teeth control.
- H6: the counts are recorded by `check.sh` and verified against the manifest by
  `scripts/tested-claims.py`; the list of declarations that is counted is a file of the
  experiment, so that what is counted can be read.

## 5. Negative controls

Each must be rejected, as a theorem, as an elaboration error that the build requires
(`#guard_msgs`), or as a step that `check.sh` requires to fail:

1. **Guarantee beyond the adapter.** A request whose guarantee is a declared failure, or a
   tolerance in ulps (which rejects NaN words that exact bits accept), returns `Unsupported`
   with the required and the provided guarantee; theorem.
2. **Model outside the fragment.** A definition that the command `model_frontend` refuses (a
   conditional) gives no model, so no request (`#guard_msgs`); a model that the frontend
   translates but whose program the pass's precondition refuses (a shift by an unbounded
   amount; a rotation by 0) returns `Unsupported` with the check's diagnostic and, for the
   rotation, the WGSL adapter's own issue; theorems.
3. **Pass whose postcondition does not fit the adapter.** A route with a pass that establishes
   nothing (the identity of `transform-composition`) before the WGSL adapter does not
   elaborate with the identity bridge (`#guard_msgs`), and no bridge exists (theorem).
4. **Mutant that Rust and WGSL agree on.** A changed xoshiro128++ definition (rotation by 8
   instead of 7) compiles for both targets; the two ASTs agree on every input (theorem, from
   H2), and the verdict against the model's vectors is `fail` for the Rust run (runner) and for
   the WGSL AST (Lean), with the counts recorded.
5. **Wrong tested value.** The manifest with one count changed fails the verification of the
   tested claims (`tested-claims.py teeth`).

## 6. What will not be claimed

That the printers print the ASTs the proofs are about, that the AST semantics agree with rustc
and WGSL (assumed, as in the experiments that use the shared lowerings), that rustc or naga
accept every artifact that `compile` returns, that a GPU computes the WGSL artifacts, that the
request fits other families, failures or approximate guarantees, or that the counts measure
the work of adding a model or a target.
