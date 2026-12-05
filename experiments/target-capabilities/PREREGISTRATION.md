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
