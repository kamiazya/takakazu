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
separation, H5, H6 and section 5); its README lists the deviations of the language, also the
split into two packages (2026-12-05), and this README those of the kernels and controls. The
theorems were moved from there unchanged but for their names (one control was added, see
Deviations): `FailureExecution.Kernels.*`, `.Controls.*` and `.Targets.*` are now
`FailureExecutionKernels.Kernels.*`, `.Controls.*` and `.Targets.*`.

The package depends on Lean core, the shared evidentc library, failure-execution and
failure-outcomes only (no mathlib); `check.sh` enforces this.

| Module | Content |
|---|---|
| `FailureExecutionKernels/Kernels.lean` | the kernels with their host preconditions, acceptance by `decide`, and the end-to-end theorems |
| `FailureExecutionKernels/Controls.lean` | the falsification controls |
| `FailureExecutionKernels/Targets.lean` | the expression fragment in evidentc's IR and its Rust and WGSL ASTs |
| `Main.lean` | the manifest of the claims (`lake exe report manifest`) |

## Claims

`lake exe report manifest` prints the manifest: each claim with its status, its evidence and
its scope. `check.sh` checks that every theorem a proven claim names is listed in
`Axioms.lean`, and verifies the tested claim against what the axioms step observed, with a
negative control (`tested-claims.py teeth`). The counts are in the manifest, not here. Names
below are relative to `FailureExecutionKernels`.

### Proven

Theorems in `Axioms.lean`, which `check.sh` checks depend on `propext`, `Classical.choice` and
`Quot.sound` only: no `Lean.ofReduceBool`, no `native_decide`, no `sorry`, no mathlib.

| Claim (manifest id) | Theorems |
|---|---|
| H3, separation (`h3_separation`) | `Controls.spin_safe` with `Controls.spin_diverges`, `spin_not_terminates`, `spin_no_bound` (safe, diverges); `Controls.divNoGuard_bound` with `divNoGuard_not_safe` (bounded, unsafe); `Controls.clampNoGuard_accepts` with `clampNoGuard_not_realizes` (safe and bounded, wrong outcome) |
| H5: certified against the phase-1 declarations over the whole `u32` input space (`h5_certified`) | `Kernels.div_realizes` (vs `FailureOutcomes.Examples.divDecl`), `clamp_realizes` (vs `clampDecl`), `add_realizes` (vs `addDecl`, guard `a + b < a`); the declarations are imported from failure-outcomes, not copied |
| H5: indexed access (`h5_indexed`) | `Kernels.get_realizes`, against `Kernels.getDecl` of this package (arrays with a `u32` length; see Deviations) |
| H5: other kernels accepted (`h5_accepted`) | `sum_accepts` with `sum_returns` (counted loop over an array of at least four words); `halve_accepts` (budget loop), `halve_spent` (the declared `budgetSpent` at `x = 100`), `halve_done`; `lazy_accepts`; `subst_accepts` with `subst_zero` |
| H6: targets (`h6_targets`) | `Targets.targets_agree`: an accepted expression whose IR form passes `Ir.Expr.checked` has one value under every policy, in the IR, the Rust AST and the WGSL AST; `subst_targets` for the substituted-divisor `select` at every pair of arguments; `eager_not_checked`, `eager_wgsl_none`, `eager_rust_none` for the `select` that hides a division by zero |
| What H6 does not reach (`h6_lazy_if_not_reached`) | `Targets.lazy_rust_ast_none`: the Rust AST evaluates both branches of `if`, so the lazy guard has no value in it at `b = 0` |
| Falsification controls (`controls`) | the table below |

Falsification controls (`Controls.lean`; rejection by `decide`, abnormal runs by `rfl` at the
stated input):

| Control | Theorems |
|---|---|
| zero division, validation removed | `divNoGuard_rejected`, `divNoGuard_abn` (5 / 0); `divNoGuard_wgsl` (WGSL returns 5), `divNoGuard_phase1` (that outcome fails the phase-1 check), `divNoGuard_not_safe` |
| zero division, refinement violated | `divRefined_accepts`, `divRefined_safe` under `ne0 b`; `divRefined_violated` (the precondition fails at `b = 0`, where the same program is abnormal, `divNoGuard_abn`) |
| eager selection | `eager_rejected`, `eager_abn` (divZero at `b = 0` although `0` is selected), `eager_wgsl` (WGSL returns the intended `0`); `lazy_zero`; in the target ASTs `Targets.eager_not_checked`, `eager_wgsl_none`, `eager_rust_none` |
| unsafe indexing | `getNoCheck_rejected`, `getNoCheck_abn`, `getNoCheck_zero` (WGSL reading `0`), `getNoCheck_phase1` (against `Kernels.getDecl`), `getNoCheck_phase1Decl` (against phase 1's `Examples.getDecl`); `storeNoCheck_rejected`, `storeNoCheck_abn`; `sumShort_rejected`, `sumShort_abn` (four reads, three words) |
| arithmetic overflow | `addNoGuard_rejected`, `addNoGuard_abn`, `addNoGuard_release` (wraps to 0) |
| uninitialized read | `uninit_rejected`, `uninit_abn`, `uninit_wgsl` (zero value) |
| unhandled error | `abort_rejected`, `abort_abn` |
| exhausted fuel | `sum_fuel` (fuel 3, below the bound 11, `Kernels.sum_bound`) |
| nontermination, unsupported loop | `spin_rejected`, `spin_diverges`, `spin_safe`; `halveWhile_rejected` with `halveWhile_runs` (a terminating `whileLoop` is rejected too) |
| counter wrap, counter assigned | `wrap_rejected`, `counterAssigned_rejected` |
| unsafe value, safe execution | `clampNoGuard_accepts`, `clampNoGuard_phase1`, `clampNoGuard_not_realizes` |

### Tested

`axiom_reports`: the axiom reports that Lean prints for `Axioms.lean` in the run of `check.sh`,
accepted by `scripts/check-axioms.py`; the Lean version and the number of reports in the
manifest are verified against that run. The runs on single inputs above are kernel-checked
theorems about those inputs, not tests of an implementation; no target code is emitted,
compiled or executed.

### Assumed

`target_policies`: the target policies, as stated in failure-execution's README. `host`: the
host encoding and decoding (`enc`, `dec` of `Realizes`) and the host preconditions. Also the
Lean kernel, and the evidentc, failure-execution and failure-outcomes definitions used.

### Unknown, or not addressed

`emitted_code`: no Rust or WGSL code is emitted. `analysis_complete`: completeness of the
analyses. H6 does not reach the checked `+`, array reads and stores, `len`, the lazy
conditional, statements, `fail` and loops.

### Refuted

None of the pre-registered hypotheses (H3's separation, H5, H6) and no control.

## Deviations from the pre-registration

The deviations of failure-execution's README apply (the overflow guard as a carry test; the
split into two packages). In addition:

- **H5, indexed access.** Phase 1's `getDecl` declares every list, also lists longer than
  `2^32`, which a `u32` index and length do not cover. `get_realizes` is against
  `Kernels.getDecl` (arrays with a `u32` length, one failure `outOfBounds`). H5's three named
  end-to-end theorems are against the phase-1 declarations, as registered.
- **Zero division with a violated refinement: criterion 3 unmet as written.** Criterion 3 asks
  that the analysis reject each control. This program is accepted under its precondition
  `ne0 b` (`divRefined_accepts`), which is what the control is meant to show: the guarantee is
  conditional on the host. What is proven is that the precondition fails at `b = 0`
  (`divRefined_violated`), that the program is abnormal there (`divNoGuard_abn`) and that it is
  rejected without the refinement (`divNoGuard_rejected`). No rejection under the refinement is
  claimed.
- **Counter wrap: criterion 3 unmet for the abnormal run.** The counter of `loop` is
  `BitVec.ofNat 32 k`, which wraps silently, so a wrapping counter is not an abnormal event of
  the semantics and no input reaches one. Only the rejection is proven (`wrap_rejected`).
- **Unsafe indexing against phase 1's declaration.** `getNoCheck_phase1Decl` was added in this
  package (2026-12-05), after the theorems moved from failure-execution, so that the value
  read under the WGSL policy is shown to fail the phase-1 declaration itself, as section 5
  states; `getNoCheck_phase1` checks it against `Kernels.getDecl`.

- **Controls that the analyses accept.** Three more controls do not have the form "rejected
  by the analyses" that the `controls` claim describes for the others. The clamp without its
  guard is accepted (`clampNoGuard_accepts`), as the pre-registration designed it; it fails the
  phase-1 check (`clampNoGuard_phase1`). The bounded loop's program is accepted; the control is
  its run with fuel below the bound, which stops on fuel (`sum_fuel`). The endless loop is safe
  (`spin_safeUnder`, `spin_safe`) and is rejected only by the bound analysis (`spin_rejected`).

## Running

```sh
bash experiments/failure-execution-kernels/check.sh
```

## Retained record

- **Question:** for the language of failure-execution, are the guarded kernels certified end to
  end against the phase-1 declarations, do the pre-registered controls fail as intended, and do
  safety, termination and correctness separate (H3's separation, H5, H6)?
- **What was tried:** three kernels proven `Realizes` against the imported
  `FailureOutcomes.Examples` declarations of division, clamp and addition; an indexed read
  against a package-local `getDecl`; 37 control theorems; the expression fragment related to
  evidentc's IR and its Rust and WGSL ASTs.
- **Results:** proven `h3_separation`, `h5_certified`, `h5_indexed` (deviation: local
  declaration), `h5_accepted`, `h6_targets`, `h6_lazy_if_not_reached`, `controls`; tested
  `axiom_reports`; assumed `target_policies`, `host`; unknown `emitted_code`,
  `analysis_complete`. Criterion 3 is unmet for the refined division and for the counter wrap.
  Nothing is refuted.
- **Why it stays:** it is evidence about a research language and its controls. Nothing here is
  emitted code or a reusable library, and the H6 relation stops where the ASTs stop (lazy `if`,
  the checked `+`, arrays, statements).
- **What would change that:** a lazy `if` in evidentc's Rust AST, lowerings for statements and
  arrays, or a decision to emit code from this language. Any of these would make the kernels
  candidates for a model-kernel placement.
