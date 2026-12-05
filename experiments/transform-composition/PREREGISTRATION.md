# transform-composition: pre-registration

This document was written before any definition or proof of the experiment. It fixes the
question, the scope, the hypotheses, the acceptance criteria and the negative controls, so
that the results in `README.md` can be read against it. It is not updated as the experiment
changes; a later deviation is recorded in `README.md` with its reason.

## 1. Question

The shared library proves each rewrite and each lowering on its own: `Ir.Program.rewrite_eval`
for the `u32` rewrite, `Ir.Program.toRust_eval` and `Ir.Program.toWgsl_eval` for the two
lowerings, and, for each pair that is used together, a theorem proven again by hand
(`Ir.Program.rewrite_toRust?_eval`, `Ir.Program.rewrite_toWgsl?_eval`). There is no common
statement of what a pass guarantees, so every new chain of passes needs a new end-to-end proof.
Can one small contract for a semantics-preserving pass (source and target semantics, a
precondition, a postcondition it establishes, and a relation between the observations of the
source and the target) be stated so that the existing passes are instances of it built from
their existing theorems, and so that the end-to-end theorem of a chain follows from one
composition theorem instead of a new proof, while a chain whose stages do not fit is rejected?

## 2. Scope (phase 1)

- The contract and its composition theorems are generic in the languages. They are
  instantiated on the `u32` family `Evidentc.Ir.Program` only: the rewrite
  `Ir.Program.rewrite` (IR to IR) and the lowerings `Ir.Program.toRust` and
  `Ir.Program.toWgsl` (IR to the target ASTs `Evidentc.Rust.U32FnDef` and
  `Evidentc.Wgsl.U32FnDef`).
- The relations of phase 1 are exact (equal observations on equal inputs) or arbitrary
  relations composed as relations. Approximate relations with error bounds, failure
  precedence, evaluation order and effects, termination and resources, cost, and the binding
  of evidence to revisions are not part of phase 1; they are listed in the README as deferred.
- Nothing under `Evidentc/` or `std/` and no other experiment changes. The package depends on
  evidentc only (the closure rule of `evidentc-core`), so the per-target legality of
  `experiments/target-capabilities`, which is another experiment, is not used; the legality
  step is the existing check `Ir.Program.checked`.

## 3. Hypotheses

- **H1 (contract and composition).** A structure `Pass S T` between two languages (each a type
  of programs with an evaluation from inputs to observations) with a run function, a
  precondition, a postcondition, a relation from target inputs to source inputs, a relation
  from source observations to target observations, a proof that related inputs give related
  observations under the precondition, and a proof that the postcondition holds of the output
  under the precondition, admits a composition `Pass.comp f g bridge` whose only extra input is
  a proof `bridge` that the postcondition of `f` implies the precondition of `g`. Proven for
  every pair of passes: the composite is a `Pass` (its soundness is a field, so it is proven
  once, in the definition); exactness (identity relations) is kept by composition.
- **H2 (checked form).** A checked pass that returns either a program or a diagnostic composes
  by sequencing, and its soundness (whatever it accepts is related to its input) composes
  without a bridge, while its completeness (every program that meets the precondition is
  accepted) needs the bridge. A total pass with a decidable precondition gives a checked pass,
  and for the two lowerings this is the existing checked lowering `toRust?` or `toWgsl?`.
- **H3 (instantiation and reuse).** The rewrite and the two lowerings are passes whose fields
  are filled with existing theorems of the shared library and no new proof about their
  semantics. The end-to-end theorems rewrite then Rust and rewrite then WGSL are derived from
  the composition with the same rewrite pass value, and the existing hand-proven theorems
  `Ir.Program.rewrite_toRust?_eval` and `Ir.Program.rewrite_toWgsl?_eval` are rederived as
  corollaries of the composition.
- **H4 (emitted code).** For one program on which the rewrite changes something, the checked
  chains emit a Rust function that rustc accepts with `-Dwarnings` and a WGSL function that
  naga validates (`scripts/check-generated.sh`), and the printed text is that of the existing
  route (`p.rewrite.1.toRust?`, `p.rewrite.1.toWgsl?`).

## 4. Acceptance criteria

- H1, H2, H3: theorems for every pass, program and input, not examples only, each listed in
  `Axioms.lean` and depending on `propext`, `Classical.choice` and `Quot.sound` only (no
  `native_decide`, no `Lean.ofReduceBool`). Every theorem that a proven claim of the manifest
  names is in `Axioms.lean`, which `check.sh` checks.
- H3: the fields of the three instance passes are proven by citing existing theorems; the
  end-to-end theorems are proven by the composition theorems and the instance passes.
- H4: `check.sh` runs rustc and naga on what the checked chains emit, compares the text with
  that of the existing route, and records the tool versions; the manifest's tested claims are
  verified against that record by `scripts/tested-claims.py`, with a teeth control.

## 5. Negative controls

Each must be rejected, as a theorem, as an elaboration error that the build requires
(`#guard_msgs`), or as a failing step that `check.sh` requires to fail:

1. **Mismatched intermediate language.** Composing the Rust lowering with a pass whose source
   is the IR (the Rust AST fed to the WGSL lowering) does not elaborate.
2. **Missing side condition.** Composing a pass whose postcondition does not establish the next
   precondition needs a bridge that cannot be proven: for the identity pass with postcondition
   `True` before the WGSL lowering, the implication is refuted by a theorem, and the end-to-end
   statement it would give (every program, rotated or not, keeps its value through the WGSL
   lowering) is refuted by a counterexample.
3. **Rejected legalization.** The checked chain rejects a program that the check refuses (a
   rotation by 0) with the existing diagnostic, and no end-to-end statement is made for it.
4. **Wrong tested value.** The manifest with another tool version fails the verification of
   the tested claims (`tested-claims.py teeth`).

## 6. What will not be claimed

That the printed text is the AST (the printers are not proven), that rustc or naga accept
every program the chains accept, anything about the families other than `Program`, about
approximate passes or about other targets. That the contract fits passes that phase 1 does
not instantiate is a hypothesis for later phases, not a result of this one.
