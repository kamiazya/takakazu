# typed-failure-request: pre-registration

This document was written before any definition or proof of the experiment. It fixes the
question, the scope, the hypotheses, the acceptance criteria and the negative controls, so
that the results in `README.md` can be read against it. It is not updated as the experiment
changes; a later deviation is recorded in `README.md` with its reason.

## 1. Question

`end-to-end-request` states a strict compilation request: a model of the frontend's term
language (`ModelFrontend.Model`), a target (an open adapter of `target-capabilities` after the
`u32` rewrite of `transform-composition`) and a required comparator contract of
`conformance-harness`; `compile` returns an artifact with an end-to-end theorem
(`compile_sound`), or a reason. Its models have no failure: the denotation of `a / b` is
`BitVec.udiv`, `0` for `b = 0`, and the IR check refuses a division whose divisor is not
syntactically non-zero (`Expr.nonZero`), so a model that divides by a variable is always
refused (`Unsupported.precondition`).

`failure-outcomes` and the shared `Evidentc.Outcomes` state what a function means when it may
fail: a declaration (`Decl`) of the input space, the failures in order of precedence with
their payloads, and the success values, with its outcome relation `Decl.Admits`; a
requirement (`Requirement`) of the failures that are allowed; and a static check whose unmet
obligations are named (`unmet`).

The question of issue #360 (typed failure semantics and a safety-gated compilation) that this
experiment takes up: can the strict request be given the failures it allows, so that a model
whose divisions may fail by a zero divisor is compiled to Rust and WGSL only when the
requirement allows that failure, and refused with a typed reason otherwise; and so that a
compiled artifact comes with a theorem, for every model and every input, that the outcome
read back from the target ASTs is the one the declaration derived from the model admits, with
no proof per model? Read from the completion criteria of #360, this is the variant A' of the
design discussion: the requirement is `Outcomes.Requirement`, the artifact is two `u32`
functions (a status and a value), and target-native error types (Rust's `Result`) are outside
the proven part.

## 2. Design fixed before the definitions

- **The request.** A request holds what `CompilationRequest` holds (a model, a target of
  `end-to-end-request`, a function name, a guarantee) and the failures it allows,
  `allowed : Evidentc.Outcomes.Requirement (List (BitVec 32))`.
- **The failure semantics of a model.** Division and remainder (`/`, `%`) by a zero divisor
  fail, with the name `zeroDivisor`, the kind `mathematical` and the dividend as the payload;
  evaluation is left to right and the first failure is the outcome (first-error semantics, as
  `Decl.expected`). A model without division or remainder has no failure. From this a
  declaration `Decl (List (BitVec 32)) (BitVec 32) (BitVec 32)` is derived for every model:
  the space is the argument lists of the length of the parameters, the success value is the
  model's denotation, and the witnesses are searched for among a fixed list of inputs.
- **Refusal.** A failure of the derived declaration that `allowed` does not list, by name and
  kind, is refused as `Unsupported.failureNotAllowed name kind witness`, with the input at
  which it occurs. Otherwise an unmet static obligation (`Outcomes.unmet`) is refused with its
  names. The refusals of `end-to-end-request` are kept: the guarantee (`implies`), the
  frontend's diagnostic, and the precondition of the target's pass, here for each of the two
  programs.
- **The two programs.** The status program returns `0` for success and `1` for the failure;
  the value program returns the value on success and the payload (the dividend of the first
  zero divisor) on failure. In the value program each divisor `d` is
  `select(d == 0, 1, d)`, the form that `Expr.nonZero` admits. The status program is first
  attempted without `select`, with `((d | (~d + 1)) >> 31) ^ 1` for "d is zero"; if that does
  not pass the IR check, the status program uses `select`, and `README.md` says so. A model
  with no division is compiled with the frontend's own program as its value program. The
  status program of `a / b` reads no `a`, and rustc with `-Dwarnings` rejects a function with
  a parameter that it does not read (`unused_variables`, observed with rustc 1.97.1 on a
  two-line function before this document): the status program reads every parameter `p` as
  `p & 0`, joined to the status with `|`, which does not change its value.
- **compile_sound cannot be used as it is.** `compile_sound` is about `CompilationRequest`,
  whose model is a `ModelFrontend.Model`. The term language `Exp` has no `select`, and a model
  that divides by a variable does not pass the IR check (`Expr.nonZero` admits a non-zero
  literal or a `select`), so the value program cannot be a model of the frontend and cannot be
  compiled by `compile`. Instead, a lemma `compileProgram_sound` is proven here for an
  `Ir.Program`, with the parts that `compile_sound` uses: `Target.chain`,
  `Pass.Exact.comp` and `Pass.Exact.eval_eq`, `OpenAdapter.toPass_exact`, `implies_sound` and
  `exactBits_obs_some`. `end-to-end-request` is not changed.
- **Reading back.** `readback s v` is `ok v` for `s = 0` and `err "zeroDivisor" v` otherwise.
  The Rust runner wraps the two functions into a `Result` outside the proven part.
- **Comparison.** A comparator contract that accepts, case by case, a value or a named failure
  with its payload is defined in this experiment only; `conformance-harness` is not changed,
  and its `verdict` decides a run.

## 3. Scope

- The models are written in the term language of `model-frontend`. The failing models are
  `a / b` and `(a / b) / c`; a model with no division serves for H5.
- A model with a division is compiled only when its body is one expression (no `let`); a model
  with a `let` and a division is refused with a typed reason. A divisor that itself contains a
  division, as in `a / (b / c)`, is out of scope: no instance and no test exercise it, and no
  claim is made about it beyond what the theorem for every model states.
- The failures are the zero divisors of `/` and `%`. Overflow, shifts and floating point are
  not in scope. The kinds `realization` and `resource` are not used.
- Nothing under `Evidentc/` or `std/` changes, and no other experiment changes except one
  documentation follow-up in `end-to-end-request` (its README and the module comment of
  `Request.lean`, on `OpenAdapter.offers`), in a separate commit.
- The WGSL text is validated by naga and its ASTs are evaluated in Lean, not run on a GPU.

## 4. Hypotheses

- **H1 (typed refusal).** Proven for every request: if the derived declaration has a failure
  that `allowed` does not list (by name and kind), `compile` returns
  `Unsupported.failureNotAllowed` with that name, kind and its witness, and never an artifact;
  if an obligation of `unmet allowed decl` is unmet, it returns `Unsupported.unmet`.
- **H2 (soundness of Decl.Admits with no proof per model).** Proven for every request: if
  `compile` returns an artifact, then on every list of arguments of the length of the
  parameters the two target ASTs both have a value, the outcome read back from them is
  admitted by the derived declaration (`Decl.Admits`), every failure name it reports is
  allowed, `Decl.Allowed` holds of the declaration and the requirement, and the required
  contract accepts each AST's observation where its program's is expected
  (`compileProgram_sound` applied to each program). For `a / b`, the implementation read back
  from the artifacts is `Certified divReq divDecl` of `failure-outcomes`.
- **H3 (no silent totalization).** The `select` of the value program is paired with the status
  program: proven for every compiled request, wherever the status AST returns `0`, the value
  AST returns the model's denotation; for `a / b`, wherever the status AST returns `0` the
  divisor is not zero, so the `select` chooses `b`. A value program alone, whose `select`
  only hides the zero divisor, is not admitted.
- **H4 (execution).** The Rust text of both programs is compiled by rustc with `-Dwarnings`
  (`scripts/check-generated.sh`) and run on vectors produced by an independent oracle in
  Python; the WGSL text is validated by naga and the WGSL ASTs are evaluated in Lean on the
  same vectors; each case is compared with the oracle's expected outcome by the contract of
  this experiment, and the run is decided by `ConformanceHarness.verdict`. Predicted verdicts:
  `pass` for `a / b` and `(a / b) / c` on both targets, and the Rust and WGSL observations
  equal case by case.
- **H5 (no change without failures).** Proven: for a model with no division, the value
  artifact's text is the text that `end-to-end-request`'s `compile` returns for the same model,
  target, name and guarantee.

## 5. Acceptance criteria

- H1, H2, H3, H5: theorems for every request (H2's `Certified` and H3's divisor statement for
  the instance), listed in `Axioms.lean` and depending on `propext`, `Classical.choice` and
  `Quot.sound` only; no `native_decide`, no `Lean.ofReduceBool`. Every theorem that a proven
  claim of the manifest names is in `Axioms.lean`.
- H4: `check.sh` runs the oracle, rustc, the runner, naga and the Lean evaluation, records the
  counts with `scripts/tested-claims.py`, and verifies the manifest against the record, with a
  teeth control. The counts in the manifest are not written by hand.
- A prediction that fails is reported as refuted, not removed.

## 6. Negative controls and predictions

1. **Zero divisor not allowed.** `a / b` with a requirement that allows no failure: refused,
   `failureNotAllowed "zeroDivisor" mathematical` with a witness whose divisor is `0`
   (theorem).
2. **Kind differs.** `a / b` with a requirement that allows `zeroDivisor` as a `realization`
   failure: refused with `failureNotAllowed` (theorem).
3. **Unguarded value program.** The frontend's own program of `a / b` (`a / b` with no guard),
   given to the same targets: refused by the precondition, with the adapter's issue
   `divisorNotNonZero` (theorem).
4. **select that hides the failure.** A value program with the guard `select(b == 0, 1, b)`
   and a status program that always returns `0`: its read-back outcome is not admitted at an
   input with `b = 0` (theorem), and its run has the verdict `fail` in Rust and in the WGSL
   ASTs (test).
5. **Lean's zero.** An implementation that returns `ok 0` for a zero divisor, as
   `BitVec.udiv` does: verdict `fail` (test), not admitted (theorem).
6. **Reordered failures.** For `(a / b) / c`, an implementation that checks the outer divisor
   `c` before the failure of `a / b`, with the dividend computed as `BitVec.udiv`: verdict
   `fail` (test), on the inputs where `b = 0`, `c = 0` and `a ≠ 0`.
7. **Always an error.** An implementation whose status is always `1`: verdict `fail` (test),
   not admitted at an input with a non-zero divisor (theorem).
8. **Wrong tested value.** The manifest with one count changed fails verification
   (`tested-claims.py teeth`).

## Addendum, 2026-12-06: the requested input space

Written before any definition or proof of this phase. The sections above are unchanged; this
addendum adds a phase and does not replace any hypothesis, criterion or control above.

### A.1 Question

A requirement names the input space it needs (`allowed.space`, a predicate on argument lists).
`compile` never reads it, and nothing shows that the declaration derived from the model covers
it (`Decl.Covers`: every input of the required space is in the declared one), so a request whose
space is wider than the declaration's is accepted and the theorems say nothing about the inputs
outside the declaration. The criterion of issue #360 that a compilation does not silently narrow
the domain of a request is not established. Can the request check `Decl.Covers` decidably and
refuse a request that it does not cover with a typed reason, without changing the statement of
any theorem above except by adding a conclusion?

### A.2 Design fixed before the definitions

- **The space as lengths.** `Decl.Covers` quantifies over every argument list, and the derived
  space is the lists of the length of the parameters, so for an arbitrary predicate it is not
  decidable. The request states the lengths of the lists in its space: a field
  `lengths : List Nat` with two proof obligations, that every list of `allowed.space` has a
  length in `lengths`, and that every length in `lengths` is that of some list of
  `allowed.space`. A space that depends on the values of the arguments stays expressible.
  `Evidentc/` does not change.
- **The check.** After the obligations of `unmet`, `compile` takes the first length in
  `lengths` that is not the number of the model's parameters; if there is one, the request is
  refused as `Unsupported.spaceNotCovered length parameters`.

### A.3 Hypotheses

- **H6 (the check decides coverage).** Proven for every request: `Decl.Covers` of the derived
  declaration and the requirement holds exactly when no length of `lengths` differs from the
  number of parameters; when `compile` returns an artifact, `Decl.Covers` holds; when the
  guarantee is implied, no failure is disallowed, no obligation is unmet and a length differs,
  `compile` refuses with `spaceNotCovered` and that length, and `Decl.Covers` does not hold.
  `compile_ok_inv` gains the check as a conclusion; no other statement above changes.
- **H7 (nothing else changes).** The requests of `a / b`, `(a / b) / c` and the xoshiro128++
  output, with the spaces they had (argument lists of length 2, 3 and 2), still compile, and the
  counts and verdicts of the tested claims do not change.

### A.4 Acceptance criteria

- H6: theorems listed in `Axioms.lean`, depending on `propext`, `Classical.choice` and
  `Quot.sound` only, no `native_decide`.
- H7: the theorems `div_compiles`, `divDiv_compiles` and `plusPlus_text_eq` with their
  statements, and `check.sh` with the tested claims verified against the manifest.
- The README and the manifest state the domain condition of #360 as established for this
  request, or state what remains.

### A.5 Negative control

9. **Wider space.** `a / b` under a requirement whose space is the argument lists of length 2
   or 3, with `zeroDivisor` of kind `mathematical` allowed and `lengths` `[2, 3]`: refused with
   `spaceNotCovered 3 2` (theorem), and `Decl.Covers` does not hold (theorem, at the list
   `[0, 0, 0]`).
