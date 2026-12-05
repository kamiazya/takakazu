# failure-execution: pre-registration

This document was written before any definition or proof of the experiment. It fixes the
hypotheses, the scope, the acceptance criteria and the falsification controls, so that the
results in `README.md` can be read against it. It is not updated as the experiment changes;
a later deviation is recorded in `README.md` with its reason.

It continues [failure-outcomes](../failure-outcomes/README.md), which declares what success
and each failure of a function mean (`Decl`, `Requirement`) and checks a Lean function
against a declaration (`Satisfies`, `Certified`). That experiment's implementations are Lean
functions; an execution that traps, reads out of range or diverges cannot be expressed there.

## 1. Question

For a small, explicitly defined language of `u32` programs, can an execution semantics keep
apart returning a declared outcome from the abnormal executions (trap or abort, undefined
numeric operation, indeterminate value, invalid memory access, exhausted fuel, divergence),
with the evaluation order explicit, and can a decidable analysis, proven sound against that
semantics, accept a program only when no execution from inputs that meet stated host
preconditions is abnormal, with safety, termination and a resource bound kept as separate
properties? And does an accepted program whose returned outcomes satisfy a phase-1
declaration then have a certified end-to-end meaning?

## 2. Scope

The language (to be defined in this experiment, reusing evidentc's `Ir.CmpOp` and `Oob`):

- expressions over `u32` variables and literals: wrapping `+` and `-`; a checked `+` whose
  overflow is abnormal; `/` whose zero divisor is abnormal; a read of a named array at a
  computed index; the length of an array; an eager `select` that evaluates its comparison and
  both values (as the IR's `select` and WGSL's `select`); a lazy conditional expression that
  evaluates only the chosen value (as Rust's `if`). Evaluation order: left to right, the
  comparison first;
- statements: assignment; a store to an array at a computed index; `if`/`else` with real
  control flow; an early exit with a declared failure name and payload; `abort` (an explicit
  panic); a loop with a literal count; a budget loop (`while` a comparison holds, at most `m`
  iterations, and a declared failure when the budget is spent: a modelled, handled resource
  failure); an unbounded `while`;
- a program: parameter names, array names, a body and a result expression; it returns an
  outcome of failure-outcomes (`Outcome`).

The semantics is a function of a fuel (a step budget of the interpreter, not of the program),
an out-of-bounds and numeric policy, and the input. Its result is a returned outcome, an
abnormal event (with its kind), or exhausted fuel. Divergence is defined as exhausted fuel for
every fuel. The strict policy stops at every abnormal event; target policies (Rust with and
without overflow checks, WGSL with any out-of-bounds behaviour) continue with a substitute
value where the target defines one, so that a hidden abnormal intermediate can be shown.

The analysis: a list of facts known at each program point (initialized variable, non-zero
variable, variable below a constant or an array length, two variables whose sum fits, array
bound with a length below `2^32`), learned from guards and loop counters and given as host
preconditions; a check of every partial operation; rejection of `abort`, of the unbounded
`while` and of loops whose counter could wrap; and a static fuel bound.

Out of scope, deferred: floating point; concurrency, synchronization and parallel dispatch;
host/device transfer; composition of programs (calls); aggregation of several failures;
emitted target code checked with pinned tools and executed (only the existing target ASTs of
evidentc are related); safety-gated compilation and certificates bound to artifacts;
completeness of the analysis.

## 3. Hypotheses

- **H1 (semantics).** The result type of the semantics distinguishes a returned outcome, each
  kind of abnormal event and exhausted fuel; the semantics is deterministic and monotone in
  the fuel (a result other than exhausted fuel does not change with more fuel).
- **H2 (policy independence).** When the strict semantics returns an outcome, every policy
  returns the same outcome: a program with no abnormal event does not depend on how a target
  treats such events.
- **H3 (sound analysis).** If the analysis accepts a program under host preconditions, then for
  every input meeting them and every fuel the strict semantics is not abnormal (safety), and
  with fuel at least the static bound it is not exhausted (resource bound, which implies
  termination). The three properties are separate: there are programs that are safe and
  diverge, and programs that terminate within the bound and are not safe.
- **H4 (end-to-end).** An accepted program whose outcome function, at the static fuel bound,
  passes the phase-1 check against a declaration and requirement is `Certified`, and its
  execution under every policy and every fuel at or above the bound returns that outcome.
- **H5 (kernels).** Checked division and clamp with guards, indexed access with a bounds
  check, a counted loop over an array, and a budget loop are accepted; checked division,
  clamp and checked addition are, in addition, certified end-to-end against the phase-1
  declarations over the whole `u32` input space.
- **H6 (targets).** Where the existing evidentc target ASTs reach (the `u32` IR and its Rust
  and WGSL lowerings), an accepted expression of the language that the IR's check admits has
  the same value in the IR, the Rust AST and the WGSL AST. What they do not reach is stated
  as assumed or unknown, not proven.

## 4. Acceptance criteria

1. H1 to H4 are theorems for every program, input, policy and fuel of the language (not on
   samples).
2. Each kernel of H5 has a theorem of acceptance (by `decide` or a proof), and the three named
   end-to-end theorems are over all of their `u32` input space.
3. Every control of section 5 has a theorem: the analysis rejects it, and (where it is a
   semantic violation) an input where the strict semantics is abnormal or every fuel is
   exhausted.
4. `Axioms.lean` reports only `propext`, `Classical.choice` and `Quot.sound`; no
   `native_decide`, `bv_decide` or `Lean.ofReduceBool`; no mathlib; no `sorry`. Each module
   stays within the memory bound of `check.sh` (4 GiB of virtual memory per Lean process).

A criterion that is not met is reported as unmet, not relaxed.

## 5. Falsification controls

- **zero division**: division without a guard (removed validation), and division whose
  host precondition (a refined, non-zero divisor) does not hold at an input;
- **eager selection**: `select(b == 0, 0, a / b)`, evaluated eagerly: its selected value is
  defined at `b = 0`, under the WGSL policy it returns `0`, and it must still be rejected and
  be abnormal under the strict semantics;
- **unsafe indexing**: a read and a store without a bounds check, abnormal at an index out of
  range; under the policy that reads `0`, a value is returned that the phase-1 declaration
  rejects;
- **arithmetic overflow**: a checked addition without the guard;
- **uninitialized read**: a variable read before any assignment on some path;
- **unhandled error**: `abort` reachable;
- **exhausted fuel and nontermination**: an unbounded `while` that never ends (exhausted for
  every fuel, and rejected), and the same program shown safe, so that safety does not imply
  termination; a bounded program run with fuel below its bound;
- **counter wrap**: a counted loop whose counter would reach `2^32`;
- **unsafe value, safe execution**: clamp without the invalid-bounds guard is accepted by the
  execution analysis and rejected by the phase-1 check, so that execution safety is not taken
  for correctness.

## 6. What would refute the hypotheses

- H2 or H3 are refuted by a program, input and fuel where the stated implication fails, or if
  no proof can be given for the stated language and the language must be narrowed (that
  narrowing would be recorded as a deviation).
- H3's separation claim is refuted if a control intended to separate the properties satisfies
  both.
- H5 is refuted for a kernel if the analysis rejects it or the end-to-end theorem fails at an
  input.
- H6 is refuted if an accepted expression admitted by the IR check has different values in the
  IR and in a target AST.

## Note added on 2026-12-05: the package split

Added after the results, not a change of the hypotheses above. The outcome semantics of
failure-outcomes (`Outcome`, `Decl`, `Requirement`, the check, `Certified`) moved to the
evidentc library as `Evidentc.Outcomes`, unchanged but for its namespace. The experiment is now
two Lake packages: `experiments/failure-execution` holds the language, the semantics, the
analyses and `Realizes` (H1 to H4), and depends on Lean core and evidentc only;
`experiments/failure-execution-kernels` holds the kernels, the falsification controls and the
target ASTs (H3's separation controls, H5, H6), under the names `FailureExecutionKernels.*`.
H5 is still certified against the phase-1 declarations of failure-outcomes
(`FailureOutcomes.Examples`), which the kernels package requires; they were not copied into
this experiment. The acceptance criteria above apply to both packages, each with its own
`check.sh` and `Axioms.lean`.
