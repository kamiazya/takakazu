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

The package depends on Lean core, the shared evidentc library and failure-outcomes only (no
mathlib); `check.sh` enforces this. It reuses `Evidentc.Ir.CmpOp` (comparisons), `Evidentc.Oob`
(behaviour out of range, shared with the indexed IR), the IR's lowerings to the Rust and WGSL
ASTs, and failure-outcomes' `Outcome`, `Decl`, `Requirement`, check and `Certified`.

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

## Claims

### Proven

Each theorem's axioms are listed by `Axioms.lean` (173 theorems) and checked by `check.sh`:
only `propext`, `Classical.choice` and `Quot.sound`; no `Lean.ofReduceBool`, no `native_decide`,
no `sorry`, no mathlib.

| Claim | Theorems |
|---|---|
| H1: the result keeps the outcome, each abnormal class and exhausted fuel apart; the semantics is a function (deterministic) and monotone in the fuel | `Res`, `Abn.kind` (definitions); `exec_mono`, `run_mono` |
| H2: where the strict semantics has no abnormal event, every policy gives the same result | `step_policy`, `exec_policy`, `run_policy`, `Ex.eval_strict` |
| H3, safety: the analysis is sound for every program, state and fuel | `eval_sound` (expressions, also the unselected operands of an eager `select`), `exec_sound`, `run_safe` |
| H3, bound: programs without `whileLoop` stop within `Program.bound` under every policy, safe or not | `exec_bound`, `run_bound`, `fuelBound_of_bounded` |
| H3, together | `accepts_returns`: one outcome for every policy and every fuel at least the bound; `returns_of_safe`, `terminates_of_fuelBound` |
| H3, separation | `Controls.spin_safe` with `Controls.spin_diverges`, `spin_not_terminates`, `spin_no_bound` (safe, diverges); `Controls.divNoGuard_bound` with `divNoGuard_not_safe` (bounded, unsafe); `Controls.clampNoGuard_accepts` with `clampNoGuard_not_realizes` (safe and bounded, wrong outcome) |
| H4: end to end | `Realizes.exec`: for every declared input, every policy and every fuel at least the bound, the run returns one outcome and the declaration admits it; `realizes_of_check` |
| H5: kernels certified over all of their input space | `Kernels.div_realizes` (checked division vs `Examples.divDecl`), `clamp_realizes` (vs `clampDecl`), `add_realizes` (vs `addDecl`, guard `a + b < a`), `get_realizes` (indexed read with a bounds check vs `Kernels.getDecl`, arrays with a `u32` length) |
| H5: other kernels accepted | `sum_accepts` with `sum_returns` (counted loop over an array of at least four words); `halve_accepts` (budget loop), `halve_spent` (the declared `budgetSpent` at `x = 100`), `halve_done`; `lazy_accepts`; `subst_accepts` with `subst_zero` |
| H6: targets | `Targets.targets_agree`: an accepted expression whose IR form passes `Ir.Expr.checked` has one value under every policy, in the IR, the Rust AST and the WGSL AST; `subst_targets` for the substituted-divisor `select` at every pair of arguments |

Falsification controls (`Controls.lean`; rejection by `decide`, abnormal runs by `rfl` at the
stated input):

| Control | Theorems |
|---|---|
| zero division, validation removed | `divNoGuard_rejected`, `divNoGuard_abn` (5 / 0); `divNoGuard_wgsl` (WGSL returns 5), `divNoGuard_phase1` (that outcome fails the phase-1 check), `divNoGuard_not_safe` |
| zero division, refinement violated | `divRefined_accepts`, `divRefined_safe` under `ne0 b`; `divRefined_violated` (the precondition fails at `b = 0`) |
| eager selection | `eager_rejected`, `eager_abn` (divZero at `b = 0` although `0` is selected), `eager_wgsl` (WGSL returns the intended `0`); `lazy_zero`; in the target ASTs `Targets.eager_not_checked`, `eager_wgsl_none`, `eager_rust_none` |
| unsafe indexing | `getNoCheck_rejected`, `getNoCheck_abn`, `getNoCheck_zero` (WGSL reading `0`), `getNoCheck_phase1`; `storeNoCheck_rejected`, `storeNoCheck_abn`; `sumShort_rejected`, `sumShort_abn` (four reads, three words) |
| arithmetic overflow | `addNoGuard_rejected`, `addNoGuard_abn`, `addNoGuard_release` (wraps to 0) |
| uninitialized read | `uninit_rejected`, `uninit_abn`, `uninit_wgsl` (zero value) |
| unhandled error | `abort_rejected`, `abort_abn` |
| exhausted fuel | `sum_fuel` (fuel 3, below the bound 11, `sum_bound`) |
| nontermination, unsupported loop | `spin_rejected`, `spin_diverges`; `halveWhile_rejected` with `halveWhile_runs` (a terminating `whileLoop` is rejected too) |
| counter wrap, counter assigned | `wrap_rejected`, `counterAssigned_rejected` |
| unsafe value, safe execution | `clampNoGuard_accepts`, `clampNoGuard_phase1`, `clampNoGuard_not_realizes` |

### Tested

Nothing beyond the theorems. The runs on single inputs above are kernel-checked theorems about
those inputs, not tests of an implementation; no target code is emitted, compiled or executed.

### Assumed

- **The target policies.** `Policy.strict` as Rust with overflow checks on, `Policy.rustRelease`
  as Rust without them, `Policy.wgsl o` as WGSL, per the table below. They are not proven
  against Rust or WGSL; only the expression fragment of H6 is related to the existing target
  ASTs, whose own semantics are assumptions documented in `Evidentc/Target/Rust.lean` and
  `Evidentc/Target/Wgsl.lean`.
- **The host.** `enc` and `dec` of `Realizes` (how a declared input becomes arguments and
  arrays, and how payload words are read) are trusted host code. The host precondition must be
  established by the caller; `divRefined_violated` shows that nothing holds without it.
- The Lean kernel, and the evidentc and failure-outcomes definitions used.

| Event | Rust, overflow checks on (`Policy.strict`) | Rust, off (`Policy.rustRelease`) | WGSL (`Policy.wgsl o`) |
|---|---|---|---|
| `divZero` | panic ("attempt to divide by zero"); a constant divisor is rejected by rustc | panic | `a / 0u` is `a` at run time, a shader-creation error for a const-expression (§ 8.8; `Evidentc/Target/Wgsl.lean`) |
| `overflow` of `addC` | panic | wraps | `+` wraps (§ 6.2.3); WGSL has no checked `+` |
| `oobRead`, `oobWrite` | panic | panic | an out-of-bounds access, whose outcomes include a trap, a read of `0` or of any element, a write anywhere in the array or none (§ 6.5.7, § 8.5.3; `Evidentc/Target/Memory.lean`); `o` is one such behaviour per access |
| `uninit` | rustc rejects (E0381) | same | a `var` without initializer holds the zero value |
| `abort` | `panic!` | same | no counterpart (no panic in WGSL) |
| fuel, divergence | a loop may run forever | same | unknown: a non-terminating shader may be stopped by the device or the browser (an external fault, outside the model) |

### Unknown, or not addressed

- That any emitted Rust or WGSL code behaves as `exec` says: nothing is emitted. Statements,
  `fail`, loops, arrays, the checked `+` and the lazy `ite` have no lowering here.
- The Rust AST of evidentc evaluates both branches of `if` (stricter than Rust), so the lazy
  guard, valid Rust, has no value in it at `b = 0` (`Targets.lazy_rust_ast_none`). A proven
  Rust realization of a lazy guard needs a lazy `if` in that AST; WGSL's `select` is eager by
  specification, so for WGSL the guarded forms are real control flow or operand substitution.
- Completeness of the analysis: it learns facts only from comparisons of the listed forms,
  rejects every `whileLoop` for the bound (`halveWhile_rejected` terminates), checks code after
  a `cond` under the facts both branches keep, and rejects `abort` even where unreachable for
  reasons it does not track.
- The payload of a `fail` is not checked against anything by the semantics; only phase 1's check
  of the outcome function relates it to the declaration.
- Floating point, concurrency and synchronization, which this language does not have.

### Refuted

None of the pre-registered hypotheses.

## Deviations from the pre-registration

- **The overflow guard.** The first form learned `fits x y` from `0xFFFFFFFF - y < x` being
  false. Proofs by `simp` of programs containing the literal `0xFFFFFFFF` failed with "(kernel)
  deep recursion detected" in Lean v4.19.0; the guard is the carry test `x + y < x` (wrapping)
  instead, which phase 1's `addImpl` also uses. The literal form is not supported, not proven
  unsound.
- **H5, indexed access.** Phase 1's `getDecl` declares every list, including lists longer than
  `2^32`, which a `u32` index and length do not cover. The end-to-end kernel uses a declaration
  of this experiment (`Kernels.getDecl`) whose declared and required space is the arrays with a
  `u32` length, with one failure (`outOfBounds`). The overlapping `empty` failure of phase 1 is
  not repeated here.
- **Counter wrap.** In the semantics the counter of `loop` is `BitVec.ofNat 32 k`, which wraps
  silently, so a wrapping counter is not an abnormal event; the control is a rejection only.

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
