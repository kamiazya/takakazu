# model-frontend: pre-registration

This document was written before any definition or proof of the experiment. It fixes the
question, the scope, the hypotheses, the acceptance criteria and the negative controls, so
that the results in `README.md` can be read against it. It is not updated as the experiment
changes; a later deviation is recorded in `README.md` with its reason.

## 1. Question

Every model that reaches the shared `u32` IR (`Evidentc.Ir.Program`) builds its program by
hand: it writes the parameters, the declarations and the result as IR constructors, and then
proves that the program returns the mathematical function on every input. The function and
the program say the same thing twice, in two languages. Can a small frontend take the
function as an ordinary Lean definition, in a bounded fragment, produce an inspectable typed
representation of it and the IR program, with a proof that the program returns the
definition on every input, and reject what it does not support with a diagnostic instead of
a silent substitute? And does it give, for existing models, the very programs they wrote by
hand, so that their existing lowering theorems apply unchanged?

## 2. Scope (phase 1)

- The fragment: a non-recursive Lean definition whose parameters all have type `BitVec 32`
  and whose result has type `BitVec 32`, whose body is a sequence of `let` bindings of type
  `BitVec 32` followed by an expression built from parameters, earlier `let` names, literals,
  `+`, `-`, `*`, `/`, `%`, `^^^`, `&&&`, `|||`, `~~~`, shifts `<<<` and `>>>` by a closed
  natural number or by a `BitVec 32`, and `BitVec.rotateLeft` by a closed natural number.
  Everything else (conditionals, `match`, other functions, other types, `let` inside an
  expression, loops, several results, `f32`) is outside phase 1 and must be rejected.
- Two packages, as two experiments: `model-frontend` (the term language, the translation and
  its theorems, the reifier, the negative controls), which depends on evidentc only, and
  `model-frontend-models`, which requires `model-frontend` and the existing experiments
  `xoshiro128-output` and `swar-byte-eq` and applies the frontend to their models.
- Nothing under `Evidentc/` or `std/` and no existing experiment changes.
- Declared failures, laws, shapes, contracts, domain bounds other than those of the IR check,
  realization choices and abstract types are not part of phase 1. In particular two of the
  negative controls asked for this line of work, reordered failures and lost law or shape
  constraints, cannot be exercised by a fragment that has none of these; they are listed as
  not covered, not as passed.

## 3. Hypotheses

- **H1 (translation).** A well-scoped term language (`Exp n`, `Body n`, variables `Fin n`)
  with a denotation into `BitVec 32`, and a translation of a model (parameter names and a
  body) into `Ir.Program` that returns a diagnostic when a name is bound twice, satisfy: for
  every model, every program the translation returns, and every list of arguments of the
  length of the parameters, the program evaluates to the denotation. Proven once, for every
  model.
- **H2 (reification).** A command that reads a Lean definition in the fragment produces a
  model and a theorem, checked by the kernel, that the model's denotation equals the
  definition on every input. A definition outside the fragment is rejected with an error that
  names the unsupported term or parameter.
- **H3 (existing models).** For `Xoshiro128Output.plusPlusProgram`,
  `Xoshiro128Output.starStarProgram` and `SwarByteEq.program`, the program the frontend
  generates from a Lean definition of the same function equals the hand-written program
  (a theorem), so the existing theorems `Ir.Program.toRust?_eval` and `Ir.Program.toWgsl?_eval`
  and the existing kernels' theorems apply to it unchanged; and the generated program returns
  the Lean definition on every input by H1 and H2, with no proof about the program written by
  hand.

## 4. Acceptance criteria

- H1: a theorem for every model, program and argument list, listed in `Axioms.lean` and
  depending on `propext`, `Classical.choice` and `Quot.sound` only.
- H2: for each model the generated theorem is listed in `Axioms.lean` with the same axioms;
  the rejections are `#guard_msgs` blocks that the build requires, and `check.sh` shows that a
  changed expected message fails the build (teeth).
- H3: theorems (equality of programs, and the end-to-end statements for Rust and WGSL obtained
  by rewriting with that equality and citing existing theorems), in `Axioms.lean` of
  `model-frontend-models`, none trusting `Lean.ofReduceBool`.
- Every theorem that a proven claim of a manifest names is listed in `Axioms.lean`, which
  `check.sh` checks; tested claims are verified by `scripts/tested-claims.py`, with a teeth
  control.

## 5. Negative controls

Each must be rejected, as a theorem, as an elaboration error that the build requires
(`#guard_msgs`), or as a failing step that `check.sh` requires to fail:

1. **Wrong variable binding.** (a) A definition that binds a name twice (shadowing) is rejected
   by the translation with a diagnostic, not renamed. (b) A translation that reads the wrong
   variable is refuted: the program with its parameters exchanged is not the generated one,
   and returns another value on some input (a theorem).
2. **Scope and type mismatch.** (a) A term that reads a variable outside its scope does not
   elaborate. (b) A definition with a parameter that is not `BitVec 32` is rejected with the
   parameter's name. (c) A subterm of another type (a natural number) is rejected.
3. **Silently narrowed domain.** A shift by a `BitVec 32` amount that the IR check cannot bound
   is translated as written and refused by the checked translation with the check's message;
   the masked shift that would pass the check is refuted as a translation (another value on
   some input).
4. **Unsupported Lean terms.** A conditional, a call of another function, a `let` inside an
   expression and a definition without its parameters are each rejected with an error that
   names the term.
5. **Wrong tested value.** The manifest with another Lean version fails the verification of
   the tested claims (`tested-claims.py teeth`).
6. **Not covered in phase 1:** reordered failures, lost law or shape constraints.

## 6. What will not be claimed

That the frontend accepts every Lean definition of a supported function (it reads syntax as
elaborated, not meaning), that its diagnostics point to the subterm's source position (phase 1
reports at the command), anything about loops, several results, `f32`, failures, laws or
abstract types, that the fragment reduces the proof burden of models outside it, or that the
reifier itself is correct: it is not trusted, since every model it produces comes with a
theorem that the kernel checks.
