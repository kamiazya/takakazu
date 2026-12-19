# Pre-registration: several realizations of one model, and declared, guarded substitution (P1)

Written before any prototype code. Its sha256 and time are recorded in `PREREG.sha256`, and the file is
made read-only. Any change after that is a deviation and is reported as such in the report.

Base: `kamiazya/takakazu` main `6b164d73e5a49c77f670fe5cf2b77b9c71417a17`, Lean `v4.36.0`, Lean core +
evidentc + evident (std), no Mathlib. Inventory: `INVENTORY.md`.

## Question

Can the existing concepts express (1) several realizations of one Lean model, (2) an explicitly declared
relation between two of them, and (3) a check that accepts a substitution only when input range,
guarantee (status), accuracy and failure conditions are compatible, and refuses it otherwise with an
existing `Refusal.Kind`? Where they cannot, what exactly is missing?

## Design to be tested (provisional, research only)

Reused as is: `Evidentc.Outcomes.Decl` / `FailureCase` / `FailureKind` / `Outcome` / `Decl.expected`
(input space, failures, success relation), `Evident.Verification.Assurance.Claim` / `Status` /
`Requirement` / `check` / `derive` (status), `Evidentc.Transform.Refusal.Kind` (refusal kinds).

New and marked **provisional** (the smallest structure needed; not an IR or DSL):
- `Realization`: a name, a claim (std `Claim`), an outcome declaration (`Outcomes.Decl`) and an
  implementation `α → Outcome β ε`.
- `Need`: what the consumer of a declaration requires: the input space (`Outcomes.Requirement.space`),
  the allowed failures (`Outcomes.Requirement.failures`), an acceptable-value relation (accuracy), and a
  required status.
- `Compatible need b` (Prop): on every input of `need`'s space, `b` declares the input; `b`'s declared
  failure there, if any, is allowed; every success value `b` declares is acceptable; and `b`'s claim
  status is at least the required one. A substitution A → B is *valid* for `need` when `Compatible need b`.
- A declared substitution table: entries (from, to, need) that carry a proof of `Compatible`.
  Selection looks a pair up by name and never returns anything not in the table.
- A diagnosis over a finite sample of inputs and values, returning diagnostics, each with a
  `Refusal.Kind`.

Refusal-kind mapping, fixed now:

| Diagnostic | `Refusal.Kind` | Reason from the kind's docstring |
|---|---|---|
| undeclared substitution | `capability` | "not with the relation required": no relation is declared |
| input outside `b`'s declared space | `precondition` | "outside the domain" |
| a success value of `b` not acceptable (weaker accuracy) | `capability` | as `relationTooWeak` |
| a failure of `b` that `need` does not allow (added failure) | `capability` | the relation of outcomes is weaker |
| `b`'s claim status below the required one | `evidence` | as `assuranceTooLow` |
| inconsistent table (unknown or duplicate realization name) | `internal` | "declarations ... inconsistent" |

## Cases

- **(a) same computation, two layouts/targets** (after fixture C): a per-byte saturating add as one
  model function; a per-byte form (CPU-shaped) and a per-word form (four bytes packed in one 32-bit
  word, GPU-shaped) as two Lean definitions, related by a theorem. The per-word form calls the model's
  per-byte function; neither copies the model. The per-word form declares a `resource` failure
  above a dispatch limit (words per call), as fixture C's 1-D dispatch limit.
- **(b) equal results, different algorithms**: sum left-to-right vs pairwise (adjacent pairs, repeated),
  over `Int` and over wrapping 32-bit words, related by a theorem.
- **(c) substitutability depending on range and precision**: the model `7x/10` rounded down on natural
  numbers; an exact Nat version; a wrapping 32-bit version valid only for `7x < 2^32`; a checked 32-bit
  version that reports an `overflow` failure (kind `realization`) outside that range; a fixed-point
  version `(x * 45875) >> 16` (wrapping 32-bit arithmetic) with a stated error bound on `x < 65536`.
  Accuracy is stated as `|10 v - 7 x| ≤ t` in tenths.

## Hypotheses

- **H1.** Each of (a), (b), (c) can be written as separate Lean definitions plus a theorem relating them,
  without a copy of the model function. Measured by: the realizations refer to the model function by
  name; the theorems are proven.
- **H2.** The compatibility of a substitution over input range, status, accuracy and failures is
  expressible using `Outcomes.Decl` and std `Status` plus the provisional `Need`/`Compatible`, and a
  soundness theorem holds: a valid substitution's implementation meets `need` on every input of its
  space.
- **H3.** The diagnosis refuses every negative control below with the kind fixed above, and refuses no
  valid substitution in the sample. Its refusals are sound: a theorem shows that any reported
  diagnostic of the accuracy, range or failure kind implies `¬ Compatible`.
- **H4.** std `check` by claim id alone *accepts* the same-claim-id negative controls (so id is not
  equivalence), while `Compatible` is false for them.
- **H5.** `Refusal.Kind` suffices for every refusal (no new kind). `Backend.Diagnostic` and
  `Backend.Relation` cannot express declaration-level substitution refusals or a non-binary32 accuracy
  (predicted, from the inventory).
- **H6.** No implicit fallback: selection returns only table entries (theorem).

## Negative controls (each must be refused, with the kind given)

- N1 same claim id, incompatible input range: (c) the wrapping 32-bit version (claim id `scale_7_10`,
  status proven) for a need over all `x < 2^32` → `precondition`. Also (a): a per-word variant whose
  space excludes long inputs, same claim id → `precondition`.
- N2 weaker accuracy: (c) fixed point (`t = 12`) for a need of `t = 9` → `capability`.
- N3 added failure condition: (c) the checked 32-bit version for a need that allows no failure →
  `capability`; (a) the per-word form with its dispatch-limit failure for a need over inputs longer than
  the limit → `capability`.
- N4 undeclared substitution: (b) a right fold `foldr` sum that equals the model (proven) but is not in
  the table → `capability` (undeclared), not accepted.
- N5 status too low: a realization whose claim is `tested` for a need of `proven` → `evidence`.
- N6 (mutation of the checker, to show the checks have teeth): disable each of the four checks in turn
  and confirm at least one control is then accepted; then restore.

## Positive controls (each must be accepted)

- P1 (a) per-word for per-byte, on a need restricted to inputs within the dispatch limit.
- P2 (b) pairwise for left-to-right, over `Int` and over wrapping words.
- P3 (c) wrapping 32-bit for exact on a need restricted to `7x < 2^32`; fixed point for exact on a
  need of `t = 12` and `x < 65536`.

## Falsification

The research hypothesis "existing concepts plus the small provisional structure suffice" is
**refuted** if any of: a negative control is accepted; a positive control is refused; a refusal kind
differs from the table above; a theorem listed above cannot be proven without `sorry` or a new axiom
(Lean `#print axioms` must show at most `propext`, `Classical.choice`, `Quot.sound`); a case can only be
written by copying the model function.
H5's prediction about `Backend.Diagnostic` / `Relation` is refuted if they can express the refusals
without changing their types.

## Evidence levels used in the report

[proof] theorem name and axioms; [kernel-decided] `decide` on a finite enumeration; [evaluated]
`#guard` / `#eval` on stated inputs (a test); [code reading]; [inference]; [not checked].

## Resource limits

Disk: stop if free space is below 150 MB. No Mathlib, no `lake exe cache get`. Evidentc by git URL at
the pinned commit only.
