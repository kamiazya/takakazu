# Pre-registration: re-evaluating the Lean-native frontend (F1–F4)

Research only; nothing here is adopted. The base is `kamiazya/takakazu` main `6b164d73e5a49c77f670fe5cf2b77b9c71417a17`.

The earlier records are inventoried in `INVENTORY.md`, which is copied from the survey. They are reused without re-running:
- #375, #663, #689 / #692 at commit `a5f3a24`;
- #754 M8 and M9;
- #759, #761, and #765–#768.

Re-running an earlier result is allowed only as a control, and it is labelled as such.

This file is frozen by its sha256 before any experiment code is written. Any later change is reported as a deviation.

## 0. What changed since the earlier conclusions, and why they are re-evaluated

| Earlier verdict | Changed condition that justifies re-evaluation | New criterion (stated as new) |
|---|---|---|
| H-C (hybrid) refuted by the trusted-line count (#689, phase 2) | D1 demoted line counts to an auxiliary measure. Several realizations per model now need a *checked reference to a declaration*. | Binding by checked reference vs by string (F2), and edits per **realization added** (F1-E) |
| H3-2: A needs fewer edits than C to add an op and a type | That count was measured on IR-op additions only | Re-measured on adding a realization, an operation and a type, separately |
| Typeclass search unfit for selecting a realization | Overlap is now the normal case (one model, several realizations) | Re-tested only as a control (F2-T). It is expected to stay refuted for selection, and is tested as a reading aid for laws |
| "A different function, substituted via a theorem, cannot be expressed in the plan" (#759 X1) | It is now the target (#766 expressed it, but with string names) | The binding mechanism, not whether it can be expressed (F2) |
| `Frontend.Exp` as the generic frontend output | It is closed at 16 BitVec 32 constructors, and cannot hold realizations or laws | Whether `Exp` is still needed, and where (F1, F5) |
| Kernel-term closure as a runtime dependency graph refuted (#754 M8, M9) | No new condition. Kept as is | F4 measures only what a plan with several realizations adds |

## 1. Hypotheses and falsifiers

### F1 — frontend approaches

Approaches:
- **A**: extend `Frontend.Exp`.
- **B**: walk the elaborated `Lean.Expr` directly.
- **C′**: keep the `Lean.Expr` plus semantic information up to a checked boundary, then convert to an IR per selected realization.

The #692 artefacts are reused as the starting code for A, B and C′.

- **H1.1 (rejection safety).** On the corpus in §3, C′ accepts nothing on the reject list (0 false accepts), and accepts at least the accept items that A accepts.
  - *Falsified if:* C′ accepts a reject item, or rejects an accept item that A accepts.
- **H1.2 (semantic retention).** C′ keeps the following up to the boundary, and A loses at least one of them:
  - type arguments;
  - implicit and instance arguments;
  - the resolved instance (by constant name and defeq check);
  - the source position of every accepted or rejected node.

  *Falsified if:* C′ loses any of these on an accept item, or A keeps all of them.
- **H1.3 (extension cost, new criterion).** Adding one realization of an existing model touches no trusted frontend file under C′, but needs edits to `Exp` / `Translate` under A.
  - Adding one operation and one type is measured too, as in #689. The old result (A ≤ C) is expected to hold for those.
  - *Falsified if:* C′ needs trusted-frontend edits to add a realization.
- **H1.4 (diagnostics).** Every rejection carries a refusal kind and a source range that points at the offending sub-term.
  - *Falsified if:* any reject item gives no range, or the range points at the whole declaration.
- **H1.5 (cost).** C′ costs at most 2× A in elaboration time and peak memory on the corpus. Each is measured 5 times; the median is used.
  - *Falsified if:* either exceeds 2×.

### F2 — binding one model to several realizations

The mechanisms compared are:
- N: the declaration name, as in #766;
- E: `Expr` and type, i.e. a realization theorem whose statement mentions the model constant;
- T: a type class and its instances;
- R: an attribute plus an `EnvironmentExtension` that records declaration names and type-checks them against the model on registration;
- S: a structure that bundles the model, the realization and the proof;
- P: the existing Evident / Evidentc pieces (`Outcomes`, `Assurance`, `Refusal`).

- **H2.1.** R + E with P selects deterministically and reproducibly, checks the relation by the kernel, and needs no new DSL or IR.
  - It refuses the #766 control "same need name, different content", which N accepts.
  - It refuses a realization whose theorem names a different model.
  - Its selection does not change under import order or local instances.
  - *Falsified if:* any of these fails, or a registry outside the Lean environment is needed.
- **H2.2.** T selects an unintended realization under overlap or a local instance. This repeats the #689 control under the new setting.
  - *Falsified if:* T never does, which would reopen T for selection.
- **H2.3.** S expresses one model with several realizations, but needs the model or proof repeated when two models share a realization or a library.
  - *Falsified if:* S needs no repetition in case D.
- **H2.4.** Automatic search is evaluated separately from determinism, reproducibility and checkability. The hypothesis is that an explicit choice plus a checked candidate list gives all three, and that convenience costs one explicit plan line per model.
  - *Falsified if:* explicit choice needs more than one plan line per model in cases A–D.

### F3 — use cases

At least three cases are run.

- **A (integer).** Reuse #689 M3: one `Int` model with 1-word and 2-word realizations selected by input range.
  - Record whether out-of-range inputs are refused only at selection time, or also at run time.
  - *Hypothesis:* only at selection, as in M3.
  - *Falsified if:* the generated code refuses at run time.
- **B (CPU/GPU).** The same model with a Rust realization and a WGSL realization, bound by the F2 mechanism. Reuse #765 / #766.
- **C (equivalent numeric procedures).** An independent minimal example, not taken from any downstream project: two algebraically equal formulas for one quantity, over a field.
  - *Hypothesis:* real equality is provable over a field (here `Rat`). Finite-precision (`Float`) results differ on some inputs, and bit-equality with a fixed reference implementation holds for exactly one procedure.
  - The three kinds of claim are kept apart.
  - *Falsified if:* the binding cannot state the three separately.
- **D (shared library).** Shared definitions and types used by two Exports and two Layouts.
  - *Hypothesis:* no model, type or proof is duplicated.
  - *Falsified if:* any is copied.
- **H3 (overall).** The F2 binding covers A–D with no copy of any model or proof.

### F4 — dependencies

These dependency classes are distinguished:
- mathematical definitions;
- proofs;
- types and instances;
- the selected realization;
- the Lean compiler runtime;
- the target.

- **H4.1.** The math, proof and type/instance classes can be computed from the `Expr` before selection. Realization, runtime and target dependencies are known only after selection.
  - *Falsified if:* a realization dependency is visible before selection.
- **H4.2 (tree shaking).** After selection:
  - (T1) the dependencies of unselected realizations are removed;
  - (T2) a CPU-only artefact has no GPU dependency;
  - (T3) proof-only dependencies are absent from the runtime set;
  - (T4) shared definitions are emitted once;
  - (T5) removing a needed dependency is detected.

  Each is tested with a negative control. The #761 M9 tools are reused for the runtime classes.
  - *Falsified if:* any of T1–T5 fails or its control is not caught.

## 2. Evaluation criteria (for all of F1–F4)

The criteria are:
- reuse of existing Lean assets;
- new representations, and why each is needed;
- the trusted computing base;
- the amount of proof, and how reusable it is;
- the edit sites for each extension;
- the risk of accepting a wrong model;
- compile time and memory;
- the migration cost from the current API.

Lines of code are recorded but decide nothing.

## 3. Accept / reject corpus (the F1 corpus; also sent to the independent reviewers)

Each item is a Lean declaration with an expected verdict.

**Accept (`A-`) items:**
- A-01 `BitVec 32` arithmetic and bitwise operations of the current frontend;
- A-02 the same with explicit `@HAdd.hAdd` and all implicit arguments;
- A-03 a `let` binding;
- A-04 a `have` used only in a proof position;
- A-05 a `@[reducible]` alias of a supported operation;
- A-06 a non-recursive auxiliary definition that is called;
- A-07 a structure with two `BitVec 32` fields and its projections;
- A-08 structural recursion over `Nat` with a fixed bound;
- A-09 an `implemented_by` / `_unsafe_rec` replacement with a stated contract;
- A-10 the M3 `Int` model;
- A-11 a coercion `Nat → Int` inserted by elaboration in the M3 model;
- A-12 `mdata` around a supported node (a type ascription, for example);
- A-13 an `outParam` instance (`HAdd`) resolved to the standard instance;
- A-14 `letI` / `haveI` that bind the standard instance.

**Reject (`R-`) items:**
- R-01 a local instance that redefines `+` on `BitVec 32`;
- R-02 `letI` binding a non-standard instance;
- R-03 a user type class whose method has the same name as a supported operation;
- R-04 a definitionally equal but non-standard instance (#689 N10);
- R-05 a coercion to a type with no realization (`Int → Float`);
- R-06 an `opaque` / `axiom` constant in the body;
- R-07 unbounded or well-founded recursion with no runtime replacement;
- R-08 `implemented_by` with no contract;
- R-09 `sorry`;
- R-10 a free variable of an unsupported type;
- R-11 an operation of the same name on a different type (`Nat.add` vs `BitVec.add`);
- R-12 a model whose realization theorem names a different model (F2);
- R-13 two needs with the same name and different contents (F2);
- R-14 a `Float` reassociation claimed as an equal procedure (F3-C).

A reject item must be rejected with a refusal kind and a source range (H1.4). The list may grow during the experiments, but an item may not be removed or flipped after its result is seen; a later addition is reported as such.

## 4. Environment and limits

- Lean v4.36.0, Lean core + evidentc + evident, no Mathlib, no `lake exe cache get`.
- Every `lake` invocation is run under `ulimit -v 8388608` (8 GiB) and one job at a time.
- evidentc is required by local path to the already-built package at the base commit.
- Disk is limited. An experiment stops if free space falls below 150 MB.

## 5. Reporting

- English only.
- Every result is labelled proof, kernel-decided, measured, code reading or inference.
- Refuted hypotheses are reported first, as pre-registered.
- Post-hoc changes are marked.
- Every experiment gets an independent review and a re-review before it is published.
