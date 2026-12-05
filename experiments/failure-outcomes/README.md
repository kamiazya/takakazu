# failure-outcomes

A function defined by a mathematical model may have no value on some inputs (a zero divisor,
invalid bounds), or a value that the representation cannot hold (an overflowing sum). This
experiment makes those failures part of the specification: a declaration states the input
space, each failure with its predicate, payload, kind and precedence, and what a success value
is; a requirement, stated apart, says which input space and which failures are demanded; and
a Boolean check, proven correct against an explicit semantic model, accepts an implementation
only when it returns exactly the declared outcome on every input of the declared space.

The hypotheses, the scope, the acceptance criteria and the falsification controls were fixed
before the proofs in [PREREGISTRATION.md](PREREGISTRATION.md).

The package depends on Lean core and the shared evidentc library only (no mathlib).

The model and the notation have moved to the evidentc library at the repository root, as
`Evidentc/Outcomes.lean` and `Evidentc/Outcomes/Dsl.lean` (namespace `Evidentc.Outcomes`, which
was `FailureOutcomes`), so that other experiments use them without depending on this package.
They import Lean core only. This experiment keeps the examples, the falsification controls, the
finite enumeration and the notation examples, which import those modules, and still lists and
checks the axioms of the moved theorems. `check.sh` enforces both import boundaries.

## The model (`Evidentc/Outcomes.lean`)

| Definition | Meaning |
|---|---|
| `FailureCase α ε` | a name (the failure's identity), a kind (`mathematical`, `realization`, `resource`), a predicate `applies`, a `payload`, and a `witness` input |
| `Decl α β ε` | the declared input `space`, the `failures` in order of precedence, the `success` relation between input and value, and a `successWitness` |
| `Requirement α` | the required input space, the allowed failures (name and kind), whether success must be reachable |
| `Outcome β ε` | what an implementation returns: `ok v`, or `err name payload` |
| `Decl.expected d x` | the name and payload of the first failure case that applies at `x`, or `none` (first-error semantics) |
| `Decl.Admits d x o` | the outcome relation: `err n e` exactly when `expected x = some (n, e)`; `ok v` when no failure applies and `success x v` |

`Satisfies req d impl` collects the properties: the declared space contains the required one
(`covers`: no narrowing); the declared failures are exactly the allowed ones (`allowed`);
failure names are distinct; every failure case is the outcome at some declared input
(`nonVacuous`: neither unsatisfiable nor shadowed by a case of higher precedence); success is
reachable where required; every declared input has an admitted outcome (`total`); and the
implementation's failures and successes are sound and complete with respect to the declared
outcome. `Certified` adds `Decl.Justified`: a failure is declared only where no value is a
success, which rejects a failure that hides an input the model could answer.

Justification quantifies over the success values, so it is not part of the Boolean check: it
is decided by `justifiedAll` when the value type is enumerated (`justified_of_justifiedAll`),
and proven per declaration otherwise.

The check has static obligations (`staticObligations`, each named, so `unmet` lists the unmet
ones) and one pointwise obligation per input (`checkAt`); `counterexample` returns the first
input of a list where the pointwise obligation fails.

## The notation (`Evidentc/Outcomes/Dsl.lean`)

`declare_outcomes` is a macro that writes an ordinary `def` of a `Decl`, one `FailureCase` per
`fail` line, in the order written:

```lean
declare_outcomes dslDiv : Decl (U32 × U32) U32 U32 where
  space (fun _ => true)
  fail zeroDivisor mathematical when (fun x => x.2 == 0) payload (fun x => x.1) witness ((1, 0))
  success (fun x q => decide (IsQuot x.1.toNat x.2.toNat q.toNat)) witness (((7, 2), 3))
```

Predicates, payloads and relations are ordinary Lean terms that the macro does not interpret,
and a declaration the notation does not cover is written as a plain `Decl` value (the escape
hatch; the controls use it). The notation has no theorem of its own: correspondence is proven
per declaration, by `rfl` against the hand-written object. Elaboration with reification
(a syntax of predicates with its own denotation, giving inspectable obligations per predicate)
was not built; it is one of the open comparisons.

## Examples (`FailureOutcomes/Examples.lean`)

Each over the whole `u32` input space, by proof, not enumeration. Implementations compute with
evidentc's `Expr.eval` of the `u32` IR or `Oob.load` of the indexed IR; the guard deciding a
failure is a Lean `if`.

| Declaration | Failures, in precedence order | Implementation |
|---|---|---|
| `divDecl` checked division | `zeroDivisor` (mathematical: floor division `IsQuot` has no solution) | `Expr.div` |
| `addDecl` checked addition | `overflow` (realization: the exact sum does not fit) | `Expr.add` and the carry as a `select` value |
| `clampDecl` clamp | `invalidBounds` when `hi < lo` (mathematical: `IsClamp` has no solution) | a `select` chain in the shape of `FExpr.clamp` |
| `addDivDecl` `(a + b) / c` | `overflow`, then `zeroDivisor`; they overlap | carry, guard, `Expr.div (Expr.add ..)` |
| `getDecl` indexed read | `empty`, then `outOfBounds`; they overlap | `Oob.load` under `Oob.trap` |

## Claims

Proven (theorem names; the axioms of each are listed in `Axioms.lean` and checked: only
`propext`, `Classical.choice` and `Quot.sound`):

- The check implies every property of `Satisfies`, for every input type and space:
  `Evidentc.Outcomes.satisfies_of_check`. The pointwise obligation is also necessary:
  `Evidentc.Outcomes.checkAt_of_satisfies`. On a list containing every required or declared
  input, `Evidentc.Outcomes.satisfies_of_checkAll`; with the values enumerated,
  `Evidentc.Outcomes.justified_of_justifiedAll`.
- Each example is `Certified` over all of its `u32` input space: `Examples.div_certified`,
  `Examples.add_certified`, `Examples.clamp_certified`, `Examples.addDiv_certified`,
  `Examples.get_certified` (inputs of `getDecl`: every list of `u32` and every `u32` index).
- On `BitVec 4 × BitVec 4` the kernel decides the whole check and justification by enumeration:
  `Finite.div4_certified`, and rejects the always-error implementation: `Finite.alwaysErr4_rejected`.
- The notation gives the hand-written objects: `DslExamples.dslDiv_eq`, `dslClamp_eq`,
  `dslAddDiv_eq` (`rfl`).
- An unmet static obligation makes the whole check fail, for every implementation and list of
  inputs: `Evidentc.Outcomes.staticCheck_eq_true_iff_unmet_eq_nil`,
  `Evidentc.Outcomes.checkAll_eq_false_of_unmet`.
- Falsification controls (`FailureOutcomes/Controls.lean`, `FailureOutcomes/DslExamples.lean`).
  Each has a theorem that the check returns `false`: `*_rejected` (the pointwise check at a
  counterexample) or `*_checkAll` (the whole check, for every implementation and list of inputs,
  from `*_unmet`); and a theorem that a property fails (`*_not_*`). The exception is the last
  row: justification is not part of the Boolean check, so only its negation is proven.

  | Control | Theorems |
  |---|---|
  | always-error implementation | `alwaysErrImpl_rejected`, `alwaysErrImpl_not_satisfies` |
  | always-error declaration, with an implementation that agrees everywhere | `alwaysErrDecl_conforms`, `alwaysErrDecl_unmet`, `alwaysErrDecl_checkAll`, `alwaysErrDecl_not_justified`, `alwaysErrDecl_not_successReachable` |
  | missing case | `missingDecl_unmet`, `missingDecl_checkAll`, `missingDecl_not_allowed`; without it in the requirement `missingDecl_rejected`, `missingDecl_not_satisfies`, `missingDecl_not_total`; DSL `dslDivMissing_ne`, `dslDivMissing_unmet`, `dslDivMissing_checkAll`, `dslDivMissing_not_allowed` |
  | unhandled failure | `unguardedClamp_rejected`, `unguardedClamp_not_satisfies`, `zeroSkipGet_rejected`, `zeroSkipGet_not_satisfies`, `trapGet_rejected`, `trapGet_not_satisfies` |
  | right failure name, wrong payload | `wrongPayload_rejected`, `wrongPayload_not_satisfies` |
  | duplicated failure names | `dup_unmet`, `dup_checkAll`, `dup_not_distinct` |
  | allowed kind differs from the declared one | `kindMismatch_unmet`, `kindMismatch_checkAll`, `kindMismatch_not_allowed` |
  | overlapping failures reordered | `addDivSwapped_static` (both still reachable), `addDivSwapped_rejected`, `addDivSwapped_not_satisfies`; `getSwapped_unmet`, `getSwapped_checkAll`, `getSwapped_not_nonVacuous`; DSL `dslAddDivSwapped_ne`, `dslAddDivSwapped_rejected`, `dslAddDivSwapped_not_satisfies` |
  | unreachable required outcome | `divOverflow_unmet`, `divOverflow_checkAll`, `divOverflow_not_nonVacuous`; success: `alwaysErrDecl_checkAll`, `alwaysErrDecl_not_successReachable` |
  | silently narrowed domain | `narrowed_rejected`, `narrowed_not_covers`; an `unsupported` failure: `unsupported_unmet`, `unsupported_checkAll`, `unsupported_not_allowed`, `unsupported_not_justified` |
  | incorrect predicate | `clampLe_rejected`, `clampLe_not_satisfies`, `clampLe_not_justified`; DSL `dslDivWrongPred_ne`, `dslDivWrongPred_unmet`, `dslDivWrongPred_checkAll`, `dslDivWrongPred_rejected`, `dslDivWrongPred_not_satisfies` |
  | intermediate overflow with an exact success relation | `addDivExact_not_justified` (justification only) |

  An unknown failure kind is refused by the macro (`#guard_msgs` in `DslExamples.lean`).

  Of the controls above, these are not among those that section 5 of the pre-registration
  names: right failure name with a wrong payload, duplicated failure names, allowed kind
  differing from the declared one, intermediate overflow with an exact success relation, and,
  under unhandled failure, the indexed reads `zeroSkipGet` and `trapGet` (the pre-registration
  names only clamp there).

Assumed:

- That each declaration and requirement says what is meant. `rfl` against a hand-written
  object shows that the notation and the object agree, not that either is intended;
  justification and the requirement catch some, not all, wrong declarations (`unsupported_static`
  shows a declaration that the check accepts when its requirement allows the extra failure).
- The Lean kernel and the evidentc definitions used (`Expr.eval`, `Oob.load`).
- That the required space is the intended one. Its non-emptiness is not checked: a requirement
  with an empty space demands nothing of the domain, and the check does not reject it.

Unknown, or not addressed:

- Completeness of the static check. Necessity is proven for the pointwise obligation only
  (`checkAt_of_satisfies`). The static check tests non-vacuity and success reachability at the
  declared witnesses, so it may reject a declaration whose `NonVacuous` and `SuccessReachable`
  hold, when a witness is badly chosen.
- That the implementations here describe any executed code. The implementation is a Lean
  function; an execution that traps, panics, reads out of range or diverges cannot be
  expressed as an `Outcome` (`trapGet_rejected` can only report the trap as an undeclared
  failure).
- The kind of a failure is a label: nothing checks that a `realization` failure has a
  mathematical solution, or that a `resource` failure is a handled budget. No example uses
  `resource`.

Refuted: none.

## Deferred

The later items of the question are not part of this experiment's present scope: an
execution semantics that separates a declared outcome from trap, panic, undefined or
indeterminate execution, invalid memory access, resource exhaustion and divergence; verified
target realizations in Rust and WGSL (including evaluation order and eager `select`, as in
`FExpr.selectLt`); a failure and effect analysis with composition rules (here composition is
one hand-written declaration, `addDivDecl`); safety-gated compilation with certificates bound
to an emitted artifact; aggregation of several failures (only first-error precedence); and
floating point (`FExpr.clamp` with NaN and signed zeros).

## Running

```sh
bash experiments/failure-outcomes/check.sh
```
