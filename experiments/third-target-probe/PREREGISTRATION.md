# third-target-probe: pre-registration

This document was written before any definition or proof of the experiment. It fixes the
question, the scope, the hypotheses, the acceptance criteria and the negative controls, so
that the results in `README.md` can be read against it. It is not updated as the experiment
changes; a later deviation is recorded in `README.md` with its reason.

## 1. Question

The shared compiler has two targets, Rust and WGSL. The split of the `u32` Program check in
`experiments/target-capabilities` sorts every restriction into the IR's portable domain
(`Scope.ir`), Rust's own and WGSL's own. A third target can show which of these boundaries are
accidental: a restriction filed under the IR that a third target does not need, a target
property that the interfaces cannot express, a semantic difference that no reason code
covers. Go and Kotlin/JVM are candidates. This phase asks, for a deliberately small fragment
and without committing to either target:

- How do the semantics of Go and Kotlin/JVM differ from Rust's and WGSL's in the points that
  the shared IR and its evidence rely on (`u32` and `u64` wrapping, shifts, binary32 rounding,
  FMA and NaN, typed failures, zero values and the construction of refined values, array
  bounds, garbage collection and concurrency)?
- Can a Go adapter for the shared `u32` `Ir.Program` be built on the interfaces of
  `experiments/target-capabilities`, with a lowering proven to preserve the value of every
  program legal for Go, and if not, which interface is missing?

## 2. Scope

- Versions pinned: the Go toolchain `go1.24.7 linux/amd64` and the Go specification of its
  distribution ("Language version go1.24"), the Go memory model of that distribution, and the
  source of `math/bits` of that distribution. Rust and WGSL are cited only as far as this
  repository already cites them (its claims and documents); a point not cited there is
  `unknown`.
- Kotlin/JVM: only what can be stated without a Kotlin compiler. This phase does not fetch or
  install a toolchain; every Kotlin claim that would need one is `unknown`, and the JVM and
  Kotlin/Native and Kotlin/JS are kept apart.
- The IR family `Evidentc.Ir.Program` only (`u32` expressions, statements with constant-bound
  loops, one result). `ArrayProgram`, `F32Program`, `u64` and the indexed families are compared
  in the semantics table, not lowered.
- Nothing under `Evidentc/`, `std/` or another experiment changes. The package depends on
  evidentc, on `experiments/target-capabilities` (which depends on evidentc only) and, to run
  the lowering on existing models, on `experiments/xoshiro128-output` and
  `experiments/tile-pattern` (both evidentc only).
- No Go module is fetched; the Go programs use the standard library only. Go is not added to
  the default CI or to `ci.json`: the check skips its Go steps, and says so, where the pinned
  Go is not installed.

## 3. Hypotheses

- **H1 (Scope.ir is not target-independent).** At least one reason that
  `experiments/target-capabilities` files under `Scope.ir` is not needed by Go's semantics:
  expected, the shift amount bound (Go defines `x << k` for every `k`) and the rotation amount
  bound (`math/bits.RotateLeft32` rotates by `k mod 32`). A program that is legal for Go and
  rejected by the IR validity of target-capabilities is exhibited.
- **H2 (Go lowering).** A Go AST for the fragment, a semantics of it written from the Go
  specification, a lowering from `Ir.Program`, a printer and reason-coded Go legality exist,
  with a theorem that, for every program with no issue that the Go AST semantics needs, and
  every list of arguments, the lowered Go function returns what the program returns.
  Expected Go reasons: constant expressions that may overflow (Go evaluates typed constant
  expressions exactly and rejects an unrepresentable result), redeclaration in one block,
  unused variables, keywords and predeclared identifiers; the zero divisor stays (a run-time
  panic).
- **H3 (interfaces).** The `Adapter` of target-capabilities cannot take a third target without
  editing closed types (`Target`, `Reason`), because its proof obligation is stated over
  `Program.legalFor : Target → ...`. A target-parametric adapter interface (the legality
  predicate and the reason type as parameters) admits the existing Rust and WGSL adapters and
  the Go adapter without changing their proofs.
- **H4 (models).** The Go adapter accepts the programs of xoshiro128-output and tile-pattern,
  and the compiled Go functions equal the models' references on vectors computed from the
  models.
- **H5 (Kotlin/JVM).** Without a Kotlin compiler, no Kotlin claim beyond what the specification
  text states can be made in this phase; the comparison records what would be tested.

## 4. Acceptance criteria

- H1, H2, H3: theorems listed in `Axioms.lean`, depending on `propext`, `Classical.choice` and
  `Quot.sound` only (no `native_decide`, no `Lean.ofReduceBool`).
- H2: the value-preservation theorem quantifies over every program and every argument list,
  not over examples.
- H4: `go build` and `go vet` accept the emitted file, and a Go program compares the emitted
  functions with the vectors, with a count of inputs and mismatches recorded and verified by
  `scripts/tested-claims.py`; a run without the pinned Go does not verify these claims and
  says so.
- The semantics comparison cites, for every Go claim, the section of the pinned specification
  (or the file of the pinned standard library) it rests on; a claim without such a citation is
  `unknown`.
- Every claim of the manifest is `proven` (with theorem names), `tested` (verified against what
  the check observed), `assumed`, `unknown` or `refuted`.

## 5. Negative controls

Each must be rejected, as a theorem or as a step that `check.sh` requires to fail:

1. **Zero-value bypass.** A Go type that wraps a `u32` with a checked constructor that refuses
   `0` is bypassed by its zero value (a variable declared without the constructor), also from
   another package; a division by the wrapped value then panics at run time. In Lean, a
   lowering that trusted a refined divisor type instead of the IR's `Expr.nonZero` is refuted on
   the zero value.
2. **Overflow.** A constant expression that overflows `uint32`, printed through an unchecked
   lowering, is rejected by the Go compiler; the Go legality rejects it with its reason code.
   Run-time wrapping is part of the vectors.
3. **Division by zero.** A constant zero divisor is rejected by the Go compiler; a run-time zero
   divisor panics; both are rejected by the Go legality (`divisorNotNonZero`).
4. **Unsupported capability.** A request that the Go capability table cannot meet (an exact
   binary32 multiply-add written without explicit conversions, which Go may fuse; a parallel
   loop with a claim of race freedom) is rejected with a diagnostic.
5. **Interface teeth.** A Go adapter whose legality drops the zero-divisor reason cannot be
   built (its proof obligation fails), shown by a counterexample to the obligation.

## 6. What will not be claimed

Agreement on two models and their vectors does not show that the Go compiler accepts every
program the Go legality accepts, nor anything about other Go versions, other platforms or the
`gccgo` and TinyGo implementations; the Go printer and the faithfulness of the Go AST semantics
to the specification are assumed, not proven; nothing is claimed about Kotlin beyond the cited
text; no Go backend is proposed for release.
