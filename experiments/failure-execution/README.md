# failure-execution

[failure-outcomes](../failure-outcomes/README.md) declares what success and each failure of a
function mean and checks a Lean function against the declaration. A Lean function cannot trap,
read out of range or diverge, so that experiment says nothing about executions. This experiment
adds an execution semantics for a small language of `u32` programs in which a run either
returns a declared outcome or is abnormal (an undefined numeric operation, an access out of
range, a read of an unassigned variable, an explicit abort), or runs out of fuel; a decidable
analysis proven sound against it, with safety, termination and a fuel bound kept apart; and the
connection to phase 1: an accepted program whose outcomes pass the phase-1 check is certified,
and every execution from a declared input returns the admitted outcome.

The hypotheses, the scope, the acceptance criteria and the falsification controls were fixed
before the definitions and proofs in [PREREGISTRATION.md](PREREGISTRATION.md). Deviations are
listed below.

This package (`FailureExecution`: the language, its semantics, the analyses and `Realizes`)
depends on Lean core and the shared evidentc library only (no mathlib); `check.sh` enforces
this. It reuses `Evidentc.Ir.CmpOp` (comparisons),
`Evidentc.Oob` (behaviour out of range, shared with the indexed IR) and the outcome semantics
of failure-outcomes, which moved to evidentc as `Evidentc.Outcomes` (`Outcome`, `Decl`,
`Requirement`, check and `Certified`). This package does not prove H5 (the kernels certified
against the phase-1 declarations, `FailureOutcomes.Examples`), H6 (the relation to the Rust and
WGSL ASTs) or H3's separation, and does not hold the falsification controls. They are proven in
[failure-execution-kernels](https://github.com/kamiazya/takakazu-retained/blob/c83e8d50299b44ff106c917db5e833c1234125a4/failure-execution-kernels/README.md), which requires this package and failure-outcomes.

## The language and its semantics (`FailureExecution/Lang.lean`)

| Construct | Meaning |
|---|---|
| `Ex` | variables, literals, wrapping `add`/`sub`, checked `addC` (overflow is abnormal), `div` (zero divisor is abnormal), `load arr i`, `len arr`, eager `select op a b t f` (evaluates all four operands, as the IR's `select` and WGSL's `select`), lazy `ite op a b t f` (evaluates the comparison, then only the chosen value, as Rust's `if`) |
| `St` | `set`, `store arr i e`, `cond` (real control flow), `fail name payload` (early exit with a declared failure), `abort`, `loop i k m body` (counted), `budget op a b m name body` (`while`, at most `m` iterations, then the declared failure `name`), `whileLoop` (unbounded) |
| `Abn`, `Abn.kind` | the abnormal events and their classes: `numeric` (`divZero`, `overflow`), `memory` (`oobRead`, `oobWrite`, `noArray`, `lenRange`), `indeterminate` (`uninit`), `abort` |
| `Res` | `ok` (a returned outcome, or the end of the statements), `abn e`, `fuel` |
| `Policy` | what a target does on an event: a substituted value or a stop. `Policy.strict` stops at every event; `Policy.rustRelease`, `Policy.wgsl o` are the target assumptions below |
| `exec pol n st ss`, `Program.run` | the semantics with fuel `n` (one step per statement executed); evaluation from left to right, the comparison first |

Fuel is the interpreter's step budget, not a resource of the program. A modelled resource is
the budget of `budget`, whose exhaustion is a declared failure (`FailureKind.resource` in phase
1's terms), returned like any other outcome.

## Properties (`Props.lean`, `Facts.lean`, `Analysis.lean`, `Bound.lean`, `Certify.lean`)

`Safe p pre`: no fuel gives an abnormal event from any input meeting `pre`. `Terminates p pre`:
some fuel gives a result other than `fuel`. `FuelBound p pre B`: every fuel at least `B` does.
`Diverges p inp`: every fuel gives `fuel`.

The safety analysis tracks facts (`Fact`: initialized, non-zero, below a constant or an array
length, a sum that fits, an array bound with a length below `2^32`) learned from guards, loop
counters and the host precondition (`Inv pre st`). It accepts a division only with a non-zero
divisor (a fact, a non-zero literal, or the substitution `select(b == 0, t, b)`), a read or
store only with an index in range, a checked sum only when it fits, a read of a variable only
when it is initialized on every path. For the eager `select` it requires all four operands to
be safe without using the comparison; for the lazy `ite` each value is checked under what its
branch learns. It rejects `abort` and a counted loop whose counter could wrap or is assigned
by its body. It accepts the unbounded `whileLoop` (it may be safe); the separate bound analysis
(`boundedL`, `costL`) rejects it and gives a static fuel bound otherwise.

`exec_sound`, `run_safe` and `Realizes.exec` would also hold for an analysis that rejects every
program. `FailureExecution/Examples.lean` shows, by kernel decision, which programs dividing `a`
by `b` it accepts and rejects (with `a` and `b` initialized): a division after
`if b == 0 { fail }` and the lazy `ite(b == 0, 0, a / b)` are accepted; the division alone and
the eager `select(b == 0, 0, a / b)` are rejected, and the eager `select` is abnormal
(`divZero`) under `Policy.strict` when `b = 0`, for every `a` and every fuel above zero.

## Claims

### Proven

Each theorem's axioms are listed by `Axioms.lean` (95 theorems of this package) and checked
by `check.sh`: only `propext`, `Classical.choice` and `Quot.sound`; no `Lean.ofReduceBool`, no
`native_decide`, no `sorry`, no mathlib.

| Claim | Theorems |
|---|---|
| H1: the result keeps the outcome, each abnormal class and exhausted fuel apart; the semantics is a function (deterministic) and monotone in the fuel | `Res`, `Abn.kind` (definitions); `exec_mono`, `run_mono` |
| H2: where the strict semantics has no abnormal event, every policy gives the same result | `step_policy`, `exec_policy`, `run_policy`, `Ex.eval_strict` |
| H3, safety: the analysis is sound for every program, state and fuel | `eval_sound` (expressions, also the unselected operands of an eager `select`), `exec_sound`, `run_safe` |
| H3, bound: programs without `whileLoop` stop within `Program.bound` under every policy, safe or not | `exec_bound`, `run_bound`, `fuelBound_of_bounded` |
| H3, together | `accepts_returns`: one outcome for every policy and every fuel at least the bound; `returns_of_safe`, `terminates_of_fuelBound` |
| H4: end to end | `Realizes.exec`: for every declared input, every policy and every fuel at least the bound, the run returns one outcome and the declaration admits it; `realizes_of_check` |
| The analysis is not vacuous: it accepts a guarded division and the lazy `ite` form, and rejects an unguarded division and the eager `select` form, which is abnormal at `b = 0` | `guardedDiv_accepted`, `lazyIte_accepted`, `unguardedDiv_rejected`, `eagerSelect_rejected`, `eagerSelect_abn` |

This package does not prove H3's separation, H5 or H6; see Unknown below.

### Tested

Nothing beyond the theorems. No target code is emitted, compiled or executed.

### Assumed

- **The target policies.** `Policy.strict` as Rust with overflow checks on, `Policy.rustRelease`
  as Rust without them, `Policy.wgsl o` as WGSL, per the table below. They are not proven
  against Rust or WGSL; this package relates nothing to the existing target ASTs (H6 belongs
  to [failure-execution-kernels](https://github.com/kamiazya/takakazu-retained/blob/c83e8d50299b44ff106c917db5e833c1234125a4/failure-execution-kernels/README.md)).
- **The host.** `enc` and `dec` of `Realizes` (how a declared input becomes arguments and
  arrays, and how payload words are read) are trusted host code. The host precondition must be
  established by the caller; the theorems assume it (the control that shows a violation
  is in [failure-execution-kernels](https://github.com/kamiazya/takakazu-retained/blob/c83e8d50299b44ff106c917db5e833c1234125a4/failure-execution-kernels/README.md)).
- The Lean kernel, and the evidentc definitions used (with the outcome semantics
  `Evidentc.Outcomes`, which this package uses in place of the failure-outcomes definitions).

| Event | Rust, overflow checks on (`Policy.strict`) | Rust, off (`Policy.rustRelease`) | WGSL (`Policy.wgsl o`) |
|---|---|---|---|
| `divZero` | panic ("attempt to divide by zero"); a constant divisor is rejected by rustc | panic | `a / 0u` is `a` at run time, a shader-creation error for a const-expression (§ 8.8; `Evidentc/Target/Wgsl.lean`) |
| `overflow` of `addC` | panic | wraps | `+` wraps (§ 6.2.3), at run time and for a const-expression; evidentc gives an overflowing const-expression no value, which is stricter than WGSL; WGSL has no checked `+` |
| `oobRead`, `oobWrite` | panic | panic | an out-of-bounds access, whose outcomes include a trap, a read of `0` or of any element, a write anywhere in the array or none (§ 6.5.7, § 8.5.3; `Evidentc/Target/Memory.lean`); `o` fixes one such behaviour for the whole program, a function of the array and the index (and of the written value) (`Oob`), not one chosen per access |
| `uninit` | rustc rejects (E0381) | same | a `var` without initializer holds the zero value |
| `abort` | `panic!` | same | no counterpart (no panic in WGSL) |
| fuel, divergence | a loop may run forever | same | unknown: a non-terminating shader may be stopped by the device or the browser (an external fault, outside the model) |

### Unknown, or not addressed

- H3's separation (programs that are safe and diverge, or terminate within the bound and are
  not safe), H5 (the kernels) and H6 (the target ASTs), and the falsification controls of the
  pre-registration: outside the scope of this package, which neither proves nor tests them.
  They are proven in [failure-execution-kernels](https://github.com/kamiazya/takakazu-retained/blob/c83e8d50299b44ff106c917db5e833c1234125a4/failure-execution-kernels/README.md).
- That any emitted Rust or WGSL code behaves as `exec` says: nothing is emitted. Statements,
  `fail`, loops, arrays, the checked `+` and the lazy `ite` have no lowering here.
- The Rust AST of evidentc evaluates both branches of `if` (stricter than Rust), so a lazy
  guard, valid Rust, would have no value in it at `b = 0` (`Targets.lazy_rust_ast_none` of
  [failure-execution-kernels](https://github.com/kamiazya/takakazu-retained/blob/c83e8d50299b44ff106c917db5e833c1234125a4/failure-execution-kernels/README.md); it is not proven here). A proven Rust realization of a lazy guard
  needs a lazy `if` in that AST; WGSL's `select` is eager by specification, so for WGSL the
  guarded forms are real control flow or operand substitution.
- Completeness of the analysis: it learns facts only from comparisons of the listed forms,
  rejects every `whileLoop` for the bound, also one that terminates, checks code after
  a `cond` under the facts both branches keep, and rejects `abort` even where unreachable for
  reasons it does not track.
- The payload of a `fail` is not checked against anything by the semantics; only phase 1's check
  of the outcome function relates it to the declaration.
- Floating point, concurrency and synchronization, which this language does not have.

### Refuted

None of H1 to H4. H3's separation, H5 and H6 are not tested by this package (see Unknown).

## Deviations from the pre-registration

- **The overflow guard.** The first form learned `fits x y` from `0xFFFFFFFF - y < x` being
  false. Proofs by `simp` of programs containing the literal `0xFFFFFFFF` failed with "(kernel)
  deep recursion detected" in Lean v4.19.0; the guard is the carry test `x + y < x` (wrapping)
  instead, which phase 1's `addImpl` also uses. The literal form is not supported, not proven
  unsound.
- **H5, indexed access** (for failure-execution-kernels). Phase 1's
  `getDecl` declares every list, including lists longer than `2^32`, which a `u32` index and
  length do not cover. The end-to-end kernel uses a declaration of that package whose
  declared and required space is the arrays with a `u32` length, with one failure
  (`outOfBounds`). The overlapping `empty` failure of phase 1 is not repeated there.
- **Counter wrap.** In the semantics the counter of `loop` is `BitVec.ofNat 32 k`, which wraps
  silently, so a wrapping counter is not an abnormal event; the intended control is a rejection only.
- **Split** (2026-12-05). The outcome semantics of failure-outcomes moved to evidentc
  (`Evidentc.Outcomes`), so that the language, the analyses and `Realizes` depend on Lean core
  and evidentc only. The kernels, the controls and the target relation are outside this package,
  in [failure-execution-kernels](https://github.com/kamiazya/takakazu-retained/blob/c83e8d50299b44ff106c917db5e833c1234125a4/failure-execution-kernels/README.md), so acceptance criteria 2 and 3 of the
  pre-registration, H3's separation, H5 and H6 are outside the scope of this package. H5 there
  is stated against the phase-1 declarations (`FailureOutcomes.Examples.divDecl`, `clampDecl`,
  `addDecl`), imported from failure-outcomes, not copied; its README lists the deviations of
  the kernels and controls.

## Deferred

From the issue's later items, not addressed here: target realizations checked with pinned tools
and executed (Rust `Result`/`Option` and `checked_add`, WGSL status words and masks, host-side
validation) with error identities and payload validity across the boundary; first-error versus
aggregate semantics across composition; a failure and effect analysis with composition rules
and elimination of redundant checks; bounded parallel and batch semantics with resource limits
and synchronization; safety-gated compilation with certificates bound to an emitted artifact;
floating point (Smith division, `FExpr.selectLt`). A lowering of this language to the IR or the
target ASTs (with a lazy `if` in the Rust AST) is the next independent question.

## Running

```sh
bash experiments/failure-execution/check.sh
```
