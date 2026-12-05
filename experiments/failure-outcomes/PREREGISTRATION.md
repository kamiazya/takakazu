# failure-outcomes: pre-registration

This document was written before any definition or proof of the experiment. It fixes the
hypotheses, the scope, the acceptance criteria and the falsification controls, so that the
results in `README.md` can be read against it. It is not updated as the experiment changes;
a later deviation is recorded in `README.md` with its reason.

## 1. Question

Can a model author declare what success and each failure of a function mean, in Lean,
such that a mechanical check, proven correct against an explicit semantic model, accepts a
declaration together with an implementation only when the implementation returns exactly
the declared outcome on every input of the declared input space, and rejects the usual ways
of obtaining a check that passes without meaning it?

## 2. Scope

The fragment is first order and bounded:

- a function from one input type `α` to a success value of type `β` or a failure;
- a declared input space, a Boolean predicate on `α`;
- a finite, ordered list of failure cases, each with a name (its identity), a kind
  (mathematical, realization or modeled resource failure), a Boolean predicate on the input,
  a payload computed from the input, and a witness input;
- overlap between failure cases is resolved by precedence: the first case in the list whose
  predicate holds is the outcome (first-error semantics). Aggregation of several failures is
  not in scope;
- a success relation between input and value, a Boolean predicate;
- a requirement, stated apart from the declaration: the input space it demands, the failure
  cases (name and kind) it allows, and whether success must be reachable;
- an implementation is a Lean function from `α` to an outcome (a value, or a failure name with
  a payload). Its execution is Lean evaluation; where an existing definition of the shared
  evidentc library computes a value (`Expr.eval` of the `u32` IR), the implementation uses it.

Out of scope for this phase, and to be stated as deferred: an execution semantics with trap,
panic, undefined behaviour, invalid memory access, resource exhaustion and divergence;
target realizations in Rust and WGSL; effect analysis and composition rules; safety-gated
compilation and certificates bound to emitted artifacts; aggregation of failures; floating
point (`FExpr.clamp` and its NaN and signed-zero cases).

## 3. Hypotheses

- **H1 (semantic model).** The outcome of a declaration at an input can be defined as a
  function of the declaration alone, and the properties totality, failure soundness and
  completeness, success soundness and completeness, non-vacuity of every declared outcome,
  absence of narrowing of the input space, and agreement of the declared failures with the
  requirement can be stated as propositions about the declaration, the requirement and the
  implementation.
- **H2 (decidable check).** A check made of Boolean obligations that do not quantify over
  the input space (static obligations) and one Boolean obligation per input (pointwise
  obligations) implies all the properties of H1 except one: that a failure is declared only
  where no success value exists (justification), which quantifies over the success values
  and is decidable only for an enumerated value type. Proven: check passes implies the
  properties. On a finite input type with a complete enumeration the whole check is decided
  by the kernel.
- **H3 (DSL).** A Lean macro for declarations elaborates, for the supported fragment, to
  exactly the hand-written semantic object (equality by `rfl`), and plain Lean definitions of
  the same structure remain usable in its place.
- **H4 (examples).** Clamp with invalid bounds, checked `u32` division, checked `u32`
  addition, a composition of addition and division with overlapping failures, and indexed
  access out of bounds can each be declared and proven correct for the whole `u32` input
  space, not a sample of it, with implementations that use evidentc's `Expr.eval` where it
  defines the operation.

## 4. Acceptance criteria

The experiment supports the hypotheses when all of these hold, checked by `check.sh`:

1. The theorem that the check implies the semantic properties is proven, for every input
   space, not only finite ones.
2. Every example has a theorem that its declaration and implementation satisfy every
   property of H1, including justification, over its whole declared input space.
3. Every falsification control of section 5 has a theorem that the check returns `false`,
   and, where the control violates a semantic property, a theorem that the property fails.
4. The DSL examples equal their hand-written objects by `rfl`, and each DSL negative control
   is proven different from the intended object and rejected by the check.
5. `Axioms.lean` reports only `propext`, `Classical.choice` and `Quot.sound`; no
   `native_decide`, `bv_decide` or `Lean.ofReduceBool`; no mathlib; no `sorry`.

A criterion that is not met is reported as unmet, not relaxed.

## 5. Falsification controls

Each control is a declaration, a requirement or an implementation that a correct check must
reject:

- **always-error implementation**: returns a failure on every input, also where success is
  required;
- **always-error declaration**: declares a failure on every input, with an implementation
  that agrees with it; it must be rejected without reference to the implementation;
- **missing case**: a declaration of division without the zero-divisor failure;
- **unhandled failure**: an implementation of clamp that returns a value when the bounds
  are invalid;
- **overlapping failures reordered**: the declaration of addition followed by division with
  its two failures swapped, checked against the implementation for the original order;
  and indexed access whose two overlapping failures, reordered, leave one shadowed;
- **unreachable required outcome**: a declared failure that no input of the input space
  selects (overflow of unsigned division), and success required where none is reachable;
- **silently narrowed domain**: a declaration whose input space excludes the zero divisor
  instead of declaring it a failure; and a declaration that adds an `unsupported` failure on
  inputs where a success value exists;
- **incorrectly elaborated predicate**: a declaration whose failure predicate is not the one
  intended (`lo ≥ hi` for `hi < lo`, `b ≠ 0` for `b = 0`).

## 6. What would refute the hypotheses

- H2 is refuted if a control passes the check while violating a property of H1, or if a
  property cannot be implied by any Boolean obligation of the stated forms.
- H3 is refuted for a construct if the macro elaborates to an object that is not equal to the
  hand-written one, and for the fragment if no construct can be shown equal.
- H4 is refuted for an example if a property fails for some input of its declared space.
