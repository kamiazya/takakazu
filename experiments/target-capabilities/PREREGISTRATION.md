# target-capabilities: pre-registration

This document was written before any definition or proof of the experiment. It fixes the
question, the scope, the hypotheses, the acceptance criteria and the negative controls, so
that the results in `README.md` can be read against it. It is not updated as the experiment
changes; a later deviation is recorded in `README.md` with its reason.

## 1. Question

The check of the shared `u32` IR, `Evidentc.Ir.Expr.checked` and `Evidentc.Ir.Program.checked`,
is the conjunction of the restrictions of both targets that the shared library emits: a left
operand that reads a variable for rustc (E0689, a method call on an integer literal of unknown
type) and for WGSL (an overflowing const-expression is a shader-creation error), a comparison
rule for rustc's `unused_comparisons` lint, and identifiers that are neither Rust nor WGSL
keywords, reserved words or predeclared WGSL names. Can that check be split into a
target-independent part and one legality predicate per target, each restriction carrying a
reason code, so that a backend states which operations it supports, with which semantic
relation and which assurance, rejects what it does not support with an explicit diagnostic,
and keeps the existing lowering theorems, without changing any emitted output?

## 2. Scope

- The IR family `Evidentc.Ir.Program` (expressions `Expr`, statements `Stmt` with constant-bound
  loops, one `u32` result). `ArrayProgram`, `F32Program` and the indexed families are out of
  scope for this phase and are stated as deferred.
- The targets are the Rust and WGSL ASTs of the shared library and their semantics
  (`Evidentc.Rust.U32FnDef.eval`, `Evidentc.Wgsl.U32FnDef.eval`), the lowerings
  `Ir.Program.toRust` and `Ir.Program.toWgsl`, and the printers `print`.
- Nothing under `Evidentc/` or `std/` changes. The experiment defines its predicates beside
  the existing ones and relates them by theorems.
- Two existing models that use `Program`: xoshiro128-output (`+`, `*`, rotation) and
  tile-pattern (constant shifts, shifts by an expression, `/`, `%`, `select`, loops). They are
  required as Lake path dependencies; their files do not change.
- The capability interface covers operations of this family and the `u32` type; ABI,
  execution profile, cost and environment identity are represented only as far as the
  diagnostics need them, and the rest is stated as deferred.

## 3. Hypotheses

- **H1 (split).** Reason-coded predicates `irValid`, `rustLegal` and `wgslLegal` on expressions,
  statements and programs exist with `checked = true ↔ irValid ∧ rustLegal ∧ wgslLegal`, for
  `Expr` and for `Program`. If the relation is not an equivalence, the relation that holds is
  proven and the reason recorded.
- **H2 (per-target sufficiency).** The value-preservation theorems of the Rust lowering hold
  under `irValid ∧ rustLegal` alone, and those of the WGSL lowering (value preservation and
  no const-expression `+`, `-`, `*` or `/`) under `irValid ∧ wgslLegal` alone. Expected:
  some conjuncts of each target's legality are needed only for the tools (lints,
  const-expression rules that the AST semantics does not model) and not by the proofs; the
  proofs are stated under the weaker hypothesis "no reason that the target's AST semantics
  needs", and which reasons those are is recorded.
- **H3 (capability interface).** A typed interface with support levels (native, emulated,
  library-backed, conditional, unsupported), semantic relations, prerequisites, assurance
  and evidence admits a function `legalize` that returns either a program with a proof of
  the target's legality or a non-empty list of diagnostics naming the operation, the reason
  and, for assurance, the required and the available level. Proven: acceptance implies the
  target's legality and the IR validity; a request that requires more assurance or a
  stronger relation than declared is rejected; a backend lacking one capability rejects
  every program that uses that operation and accepts every legal program that does not.
- **H4 (adapters).** Rust and WGSL adapters built on the interface accept the programs of
  xoshiro128-output and tile-pattern and produce exactly the ASTs of the existing checked
  lowerings (proven equal) and the same printed text (compared in `check.sh`), which rustc
  and naga accept through `scripts/check-generated.sh`.
- **H5 (capability difference).** At least one program is legal for one target and not for
  the other, with the reason code of the restriction: expected, a rotation by `0` (Rust's
  `rotate_left(0)` is defined; WGSL's emulation by two shifts needs `0 < k < 32`) and a
  comparison `x < 0` (Rust's lint only). The existing check rejects both for both targets.

## 4. Acceptance criteria

- H1 and H2: theorems, with every theorem listed in `Axioms.lean` and depending on
  `propext`, `Classical.choice` and `Quot.sound` only (no `native_decide`, no
  `Lean.ofReduceBool`).
- H3: theorems about `legalize` for every backend and program, not examples only.
- H4: theorems of AST equality for the four functions, and a `check.sh` step that compares
  the printed text of the adapters with the printed text of the existing lowering and fails
  on any difference; rustc (`-Dwarnings`) and naga accept the emitted files.
- H5: theorems that each program is legal for one target and that the adapter of the other
  rejects it with the expected reason code.
- Every claim of the manifest is `proven` (with theorem names), `tested` (with tools,
  versions and counts, verified by `scripts/tested-claims.py`), `assumed` or `unknown`.

## 5. Negative controls

Each must be rejected, as a theorem or as a failing step that `check.sh` requires to fail:

1. **False capability declaration.** A WGSL backend that declares rotation native (no
   prerequisite) is found inconsistent with the target's legality by the declaration check,
   and the claim behind it (the WGSL lowering preserves the value of every program legal
   under such a declaration) is refuted by a counterexample.
2. **Wrong numeric semantics.** A declaration that a target operation is exact with respect to
   the IR when its numeric semantics differs (WGSL's run-time shift takes the amount modulo
   32; the IR shifts by the amount itself) is refuted by a theorem, and the declaration with
   the prerequisite is proven.
3. **Missing target assumption.** A request in an environment that does not grant an
   assumption that a capability relies on is rejected with a diagnostic naming it.
4. **Invalid emitted source.** The program rejected for WGSL, printed through the unchecked
   lowering, is rejected by naga; the program rejected for Rust, printed through the unchecked
   lowering, is rejected by rustc with `-Dwarnings`; both through
   `scripts/check-generated.sh`, whose failure `check.sh` requires.
5. **Assurance above what is available.** A request requiring `proven` for an operation whose
   capability is only `tested` is rejected with the required and the available level.

## 6. What will not be claimed

Adapter conformance on two models does not show that every program the adapter accepts is
accepted by rustc or naga, nor anything about other targets or toolchain versions; the
printers are not proven; the tool-only reasons are justified by the cited tool behaviour and
tested on the emitted files, not proven.

## Addendum, 2026-12-05: the second IR family

Written before any definition or proof of this phase. The sections above are unchanged and
still govern the first phase; this addendum adds a second phase and does not replace any
hypothesis, criterion or control above.

### A.1 Question and choice of family

Does the split of the first phase carry over to a second IR family, with the same form
(reason codes, an exact equivalence with the existing check, lowering theorems under the IR
validity and the target's own legality), and does that family show a capability difference of
its own?

The family is `Evidentc.Ir.ArrayProgram`, with both of its checks: `ArrayProgram.checked`
(the program returns `[u32; N]` or `array<u32, N>`) and `ArrayProgram.inPlaceChecked` (the
program updates a state array in place). It was chosen over the `f32` indexed programs
because it has the most consumers among the IR families (17 experiments, against 4 for
`F32IndexedProgram`), because it shares `Expr` and `Stmt` with `Program`, so the reason codes
of the first phase must compose with family-specific ones rather than be restated, and
because it has a restriction that the `u32` family cannot express: the number of result
words. The `f32` indexed family, whose relations to the IR depend on the floating-point
operations, is left for a later phase.

### A.2 Hypotheses

- **H6 (split of `ArrayProgram`).** Issue lists `ArrayProgram.issues` and
  `ArrayProgram.inPlaceIssues` exist, built from the issues of the first phase for the body
  and every result, plus family reasons: a program with no result (WGSL only: an array type
  needs at least one element), a state array whose length is not the number of parameters,
  and a state name that is a parameter or is declared by the body (both targets). Proven:
  `checked = true ↔ issues = []` and `checked = true ↔ irValid ∧ rustLegal ∧ wgslLegal`, for
  both checks.
- **H7 (per-target sufficiency).** The value-preservation theorems of the Rust lowerings
  (`toRust`, `toRustInPlace`) hold under `irValid ∧ rustLegal`, and those of the WGSL
  lowerings (`toWgsl`, `toWgslInPlace`, value and no const-expression `+`, `-`, `*`, `/`)
  under `irValid ∧ wgslLegal`. Expected: the WGSL AST semantics of the array functions gives
  no value to a function that declares a name twice or with a parameter's name, so the reason
  `wgslRedeclaration`, which the `u32` lowering does not need, is needed here: whether a
  lowering theorem needs a reason depends on the family, not on the reason alone. If so, it
  is recorded with a counterexample.
- **H8 (family-specific capability difference).** A program with no result word is legal for
  Rust (`[u32; 0]`) and not for WGSL, with the reason code of the empty array; the existing
  check rejects it for both targets. Proven for the predicates and for per-target checked
  lowerings of the family; tested: rustc (`-Dwarnings`) accepts the Rust, and naga rejects
  the WGSL printed through the unchecked lowering.
- **H9 (a limitation of the first phase).** The README states that a declaration naming an
  extra reason (for example a WGSL backend that lists a Rust reason) is not detected. A check
  `Backend.extraDiagnostics` flags every prerequisite that does not apply to the backend's
  target or that the table does not raise for its operation; the Rust and WGSL backends pass
  it, and together with the existing declaration check the declared prerequisites of every
  realized operation are exactly the applicable reasons of the table.

### A.3 Acceptance criteria

- H6, H7, H9: theorems, listed in `Axioms.lean`, depending on `propext`, `Classical.choice`
  and `Quot.sound` only.
- H8: theorems for the predicates and the per-target lowerings, and `check.sh` steps for the
  tools, with the tool versions in the manifest verified by `scripts/tested-claims.py`.
- Every theorem and claim of the first phase stays, with the same statement. The types `Op`,
  `Reason` and `Diagnostic` may gain constructors for the new family; no existing constructor
  changes meaning, and `legalize` is not changed.

### A.4 Negative controls

1. The WGSL of the program with no result, printed through the unchecked lowering, is
   rejected by naga (`array element count must be positive`), a step `check.sh` requires to
   fail.
2. Without the empty-array reason, the claim that the WGSL lowering preserves the value is
   refuted by the program with no result (the IR returns no words; the WGSL AST gives no
   value).
3. Without the redeclaration reason, the same claim is refuted by a program that declares a
   name of a parameter.
4. A WGSL backend that lists a Rust reason as a prerequisite is flagged by the new check.

### A.5 What will not be claimed

`legalize` and the adapters stay typed on `Ir.Program`; the second family gets per-target
checked lowerings, not an adapter. Nothing about rustc or naga accepting every legal array
program is claimed. The `f32` families are not split.

## Addendum, 2026-12-05: per-adapter legality and the IR validity without amount bounds

Written before any definition or proof of this phase. The sections above are unchanged; this
addendum adds a third phase and does not replace any hypothesis, criterion or control above.

### B.1 Question

A probe of a third target (Go, for the `u32` family) found two boundaries of this experiment
that only the two existing targets justify. The amount bounds of shifts and rotations
(`shiftAmountRange`, `rotationAmountRange`, `shiftByAmountRange`) are under `Scope.ir`, the
part of the check called target-independent, although Go defines a shift by `40`, a rotation
by `40` and a shift by an unbounded expression; and an `Adapter` states its proof obligation
over `Program.legalFor backend.target`, with `Target` and `Reason` closed types, so an adapter
cannot carry a legality or a reason code that is not Rust's or WGSL's. Can the amount bounds
leave the IR validity, so that they restrict only the targets that need them, and can the
legality and the issue type become fields of an adapter, without changing any statement of
the first two phases and with the Rust and WGSL adapters carried by their existing proofs?

### B.2 Hypotheses

- **H10 (IR validity without amount bounds).** The three amount bounds get a scope of their
  own, a restriction of Rust and of WGSL and not of the IR, which counts as each of the two
  targets' own (`Scope.is`). Every theorem of the first two phases keeps its name and its
  statement, and still holds: the splits stay exact, the lowering theorems are unchanged, and
  `Program.legalFor` and `Reason.appliesTo` are the same functions. Proven in addition: `x << 40`
  is IR-valid and is legal for neither Rust nor WGSL, each with the single reason
  `shiftAmountRange`.
- **H11 (open adapter).** An interface `OpenAdapter` whose fields are its own issue type, the
  issues of a program, the legality, the proof that a program is legal exactly when it has no
  issue, the AST, the lowering, the AST's semantics, the printer and the proof obligation `sound`
  over its own legality; its definition names neither `Target` nor `Reason`. Proven: what an open
  adapter emits is the lowering of a legal program and returns what the program returns, and a
  rejection carries at least one issue. Every `Adapter` gives an open adapter whose `sound` is
  the adapter's own proof, not reproved; the open adapter emits every AST that the adapter emits,
  and the open Rust and WGSL adapters emit the shared lowering of every checked program. Expected:
  the capability interface (`Backend`, `legalize`, `Diagnostic`) stays on the closed types; that
  is recorded as a limitation, not opened in this phase.
- **H12 (per-target issues of the array family).** Every issue that `ArrayProgram.issuesFor t`
  returns applies to `t`.

### B.3 Acceptance criteria

- H10, H11, H12: theorems, listed in `Axioms.lean`, depending on `propext`, `Classical.choice`
  and `Quot.sound` only.
- Every theorem name of the first two phases is still printed by `Axioms.lean`, and every claim
  of the manifest is still present. A statement or claim text that changes is recorded in
  `README.md` with its reason.
- The outputs that `check.sh` and the check of target-capabilities-models compare (the
  diagnostics, the emitted files, the printed models) do not change.

### B.4 Negative controls

1. The open WGSL adapter rejects `x` rotated by `0` with the single issue
   `(rotl, wgslRotationEmulation)`, and the open Rust adapter rejects `x < 0 ? x : 1` with the
   single issue `(select, rustUselessComparison)`.
2. `x << 40`, IR-valid after H10, is still rejected by both closed and both open adapters.

### B.5 What will not be claimed

Nothing about a third target: no Go or other adapter is added here. The capability tables and
`legalize` are not made target-parametric. That the amount bounds are the only restrictions of
`Scope.ir` that some target does not need is not claimed; it is what the Go probe found for Go.

## Addendum, 2026-12-05: the relation an open adapter offers

Written before any definition or proof of this phase. The sections above are unchanged; this
addendum adds a fourth phase and does not replace any hypothesis, criterion or control above.

### C.1 Question

An `OpenAdapter` states one proof obligation, `sound`: the lowering of a legal program returns
what the program returns, equality of `Option (BitVec 32)`. It has no field that says which
relation to the IR it provides, so a caller that requires a relation (`Relation`: `exact`,
`upToNaN`, `boundedUlps n`, ordered by `Relation.satisfies` and characterized by
`Relation.satisfies_iff_accepts`) has nothing to check against, while a `Backend` declares a
relation per operation. Can an open adapter declare the relation it offers, as a field with a
proof obligation stated through `Relation.accepts`, so that a required relation is accepted
exactly when the offered one satisfies it, and rejected otherwise with a typed reason, without
changing any statement of the first three phases?

### C.2 Hypotheses

- **H13 (offered relation).** `Relation.relates r expected observed` lifts `Relation.accepts`
  to results that may have no value: both have none, or both have one and `accepts` holds of
  their bit patterns (expected: the program's result; observed: the AST's). `OpenAdapter` gains
  a field `offers : Relation` and a proof obligation `offers_sound`: for every legal program,
  name and list of arguments, `offers.relates (p.eval args) (eval (lower name p) args)`. The
  field `sound` stays, with its statement. Proven: `exact.relates x y ↔ x = y`; and if
  `r.satisfies s` then `r.relates x y → s.relates x y`, for all `x`, `y` (from
  `Relation.satisfies_iff_accepts`).
- **H14 (matching a required relation).** `OpenAdapter.emitFor required name p` rejects with a
  reason that names the required and the offered relation when `offers` does not satisfy
  `required`, whatever the program, and otherwise returns what `emit` returns, its issues
  carried in the same rejection type. Proven: what `emitFor` emits is what `emit` emits, and on
  every list of arguments its result and the program's are related by `required`; a rejection
  carries the relation reason or at least one issue.
- **H15 (the adapters of this experiment).** `Adapter.toOpen` offers `exact`, its
  `offers_sound` derived from the adapter's own `sound`, not reproved; so do `rustOpenAdapter`
  and `wgslOpenAdapter`. Expected and proven: both accept a required `exact` and `upToNaN`, and
  reject every `boundedUlps n` with the relation reason, as `exact` does not satisfy
  `boundedUlps n` (two equal NaN patterns). The `u32` family is exact: `sound` is equality, and
  the open adapters of experiments/third-target-probe are of that experiment's own
  `OpenAdapter` type, so its files do not change.

### C.3 Acceptance criteria

- H13, H14, H15: theorems, listed in `Axioms.lean`, depending on `propext`, `Classical.choice`
  and `Quot.sound` only.
- Every theorem name of the first three phases is still printed by `Axioms.lean` with the same
  statement, including `OpenAdapter.emit_eval` and the field `OpenAdapter.sound`; every claim of
  the manifest is still present with the same text, and the offered relation is a new claim. A
  statement or claim text that has to change is recorded in `README.md` with its reason and a
  theorem that the new statement implies the old one.
- The outputs that `check.sh` and the check of target-capabilities-models compare do not
  change, and the checks of target-capabilities-models and third-target-probe pass without
  editing their files.
- No `require` and no import outside this package is added: the dependency facts of the
  package (`scripts/placement-collect.py deps`) are the same before and after, and the unit
  `target-capabilities/package` stays proposed for `evidentc-core` in `governance/units.json`,
  which this phase does not edit.

### C.4 Negative controls

1. **Weak offer.** An open adapter equal to `rustOpenAdapter` except that it offers `upToNaN`
   (its obligation discharged from equality) is rejected for a required `exact` with the
   relation reason naming `exact` and `upToNaN`, on a checked program that `rustOpenAdapter`
   emits for the same requirement.
2. **False offer of a bounded error.** With the legality, the lowering and the semantics of
   `rustOpenAdapter`, the obligation `offers_sound` for `boundedUlps n` is refuted for every
   `n`, by a legal program and arguments whose result is a NaN pattern; so no open adapter with
   those fields offers `boundedUlps n`.
3. **False offer of exactness.** With the WGSL lowering and semantics and Rust's legality, the
   obligation for `exact` is refuted by the existing counterexample `x` rotated by `0`
   (`Negative.wgsl_rotation_zero_refuted`).

### C.5 What will not be claimed

Nothing about `f32` adapters: an open adapter's results are `u32` words, read as binary32 bit
patterns by `Relation.accepts`, as for every relation of this experiment. `Backend`, `legalize`
and `Adapter` do not change, and the relation of an open adapter is not related to the
per-operation relations of a capability table. No order on relations other than
`Relation.satisfies` is defined here, and nothing is shared with the request types of other
experiments.
