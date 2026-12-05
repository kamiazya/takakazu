# failure-execution-kernels

The kernels, the falsification controls and the target ASTs of
[failure-execution](../failure-execution/README.md), in a Lake package of their own. That
experiment defines a small language of `u32` programs, an execution semantics that keeps a
returned outcome apart from abnormal executions and exhausted fuel, a safety analysis and a
fuel bound proven sound, and `Realizes` (an accepted program certified against a declaration);
it depends on Lean core and evidentc only. This package applies them: three kernels are
certified end to end against the phase-1 declarations of
[failure-outcomes](../failure-outcomes/README.md) (`FailureOutcomes.Examples`), and the
controls show what the analyses reject and which properties they keep apart.

The hypotheses, the acceptance criteria and the controls are those of
[failure-execution's pre-registration](../failure-execution/PREREGISTRATION.md) (H3's
separation, H5, H6 and section 5); its README lists the deviations, also the split into two
packages (2026-12-05). The theorems were moved from there unchanged but for their names:
`FailureExecution.Kernels.*`, `.Controls.*` and `.Targets.*` are now
`FailureExecutionKernels.Kernels.*`, `.Controls.*` and `.Targets.*`.

The package depends on Lean core, the shared evidentc library, failure-execution and
failure-outcomes only (no mathlib); `check.sh` enforces this.

| Module | Content |
|---|---|
| `FailureExecutionKernels/Kernels.lean` | the kernels with their host preconditions, acceptance by `decide`, and the end-to-end theorems |
| `FailureExecutionKernels/Controls.lean` | the falsification controls |
| `FailureExecutionKernels/Targets.lean` | the expression fragment in evidentc's IR and its Rust and WGSL ASTs |

## Claims

### Proven

Each theorem's axioms are listed by `Axioms.lean` (83 theorems) and checked by `check.sh`: only
`propext`, `Classical.choice` and `Quot.sound`; no `Lean.ofReduceBool`, no `native_decide`, no
`sorry`, no mathlib. Names are relative to `FailureExecutionKernels`.

| Claim | Theorems |
|---|---|
| H3, separation | `Controls.spin_safe` with `Controls.spin_diverges`, `spin_not_terminates`, `spin_no_bound` (safe, diverges); `Controls.divNoGuard_bound` with `divNoGuard_not_safe` (bounded, unsafe); `Controls.clampNoGuard_accepts` with `clampNoGuard_not_realizes` (safe and bounded, wrong outcome) |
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

The target policies, the host encoding and decoding (`enc`, `dec` of `Realizes`) and the host
preconditions, as stated in failure-execution's README; the Lean kernel, and the evidentc,
failure-execution and failure-outcomes definitions used.

### Unknown, or not addressed

As in failure-execution's README: no emitted Rust or WGSL code; the Rust AST evaluates both
branches of `if` (`Targets.lazy_rust_ast_none`); completeness of the analysis.

### Refuted

None of the pre-registered hypotheses.

## Running

```sh
bash experiments/failure-execution-kernels/check.sh
```
