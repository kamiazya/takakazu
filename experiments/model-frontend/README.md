# model-frontend

A model that reaches the shared `u32` IR (`Evidentc.Ir.Program`) writes its function twice: as
a Lean definition, and as IR constructors with a proof that the two agree. This experiment
reads the function once, as an ordinary Lean definition in a bounded fragment, and produces an
inspectable typed representation of it and the IR program, with theorems that the program
returns the definition on every input. What it does not support it refuses with an error, and
substitutes nothing. The package depends on evidentc only; nothing under `Evidentc/` changes.
[PREREGISTRATION.md](PREREGISTRATION.md) fixes the hypotheses, acceptance criteria and
negative controls. Applying the frontend to existing models is the separate experiment
`model-frontend-models`, in its own pull request.

## The path from a definition to a target

```
Lean definition f  --model_frontend (not trusted)-->  Model M,  theorem M.denote_eq : M.denote [x..] = f x..
Model M            --Model.toProgram (proven)----->   Ir.Program p,  Model.toProgram_eval
Ir.Program p       --Model.toChecked--------------->  p passes Ir.Program.checked, or the check's message
p                  --existing toRust? / toWgsl?---->  Rust and WGSL ASTs,  Model.toRust_eval, Model.toWgsl_eval
```

`model_frontend M from f` reads `f` as elaborated and adds the model `M` and the theorem
`M.denote_eq`, whose proof is `rfl`, checked by the kernel when the command adds it. The
reader is therefore not trusted: a wrong read fails with a kernel error, which fails the
build; the unchecked constant that Lean leaves in that file's environment would show up as an
axiom of its own and be refused by the axiom check. Every refusal of the command is raised
before anything is added. The theorem relates the elaborated definition, not the intent of its author.

| Module | What it holds |
| --- | --- |
| `ModelFrontend.Term` | `Exp n` and `Body n`, a well-scoped term language over `BitVec 32`: variables are de Bruijn indices with a proof that they are in scope, `let` bindings keep their names; `Model` (parameter names and a body); the denotation |
| `ModelFrontend.Translate` | `Model.toProgram` (one `decl` per `let`, each operation as the IR operation of the same name), `Model.toChecked`, and their theorems |
| `ModelFrontend.Reify` | the command `model_frontend` |
| `ModelFrontend.Negative` | the negative controls |

The fragment: parameters of type `BitVec 32`; a sequence of `let x : BitVec 32 := v`; a result
built from variables, literals, `^^^`, `&&&`, `|||`, `~~~`, `+`, `-`, `*`, `/`, `%`, `<<<` and
`>>>` by a closed `Nat` or by a `BitVec 32`, and `BitVec.rotateLeft` by a closed `Nat`.
`lake exe report sample` prints the program generated from `def sub2 (a b : BitVec 32) := a - b`:

```
{ params := ["a", "b"],
  body := [],
  result := Evidentc.Ir.Expr.sub (Evidentc.Ir.Expr.var "a") (Evidentc.Ir.Expr.var "b") }
```

The translation adds one condition of its own: a name bound twice (a parameter, or a `let`
that shadows) is refused, since the IR reads variables by name and would read the wrong
binding; it is not renamed. Everything else the IR check decides. In particular a shift by a
`BitVec 32` amount that the check cannot bound below 32 is translated as written and refused by
`Model.toChecked` with `Ir.Program.uncheckedMessage`; the frontend does not insert a mask, which
would change the value for amounts of 32 or more.

## Claims

`lake exe report manifest` prints the manifest; `check.sh` checks that every theorem a proven
claim names is in `Axioms.lean`, and verifies the tested claim against what it observed.

Proven (theorems in `Axioms.lean`, depending on `propext`, `Classical.choice` and `Quot.sound`
only):

- For every model, every program `Model.toProgram` returns and every list of arguments of the
  length of the parameters, the program returns the model's denotation
  (`Model.toProgram_eval`, from `Exp.toIr_eval`, `Body.toIr_eval`, `lookup_agrees`).
- The checked translation returns only checked programs, refuses the others with the check's
  message only, is accepted by both existing checked lowerings, and, composed with them, the
  Rust and WGSL ASTs return the denotation (`Model.toChecked_checked`,
  `Model.toChecked_of_not_checked`, `Model.toChecked_lowerings`, `Model.toRust_eval`,
  `Model.toWgsl_eval`, citing `Ir.Program.toRust?_eval` and `Ir.Program.toWgsl?_eval`).
- For each model the command read in this package, its `denote_eq` theorem.
- The negative controls below that are theorems.

Tested: the seven `#guard_msgs` blocks of `ModelFrontend.Negative` are required by the build,
with Lean 4.19.0, and `check.sh` shows that one of them fails once its unsupported call is
replaced by a supported term. An elaboration error is not a theorem.

Unknown: that the command accepts every definition whose elaborated form is in the fragment;
that errors point to the subterm (they are reported at the command).

## Negative controls

| Control | How it is rejected |
| --- | --- |
| Wrong variable binding: a `let` that binds a parameter's name again | refused by the translation (`shadow_rejected`, `scopeOuter_rejected`); the program without the refusal reads the `let` and returns `1` where the model returns `0` (`scopeOuterNaive_refuted`) |
| Wrong variable binding: parameters exchanged | the generated program keeps the order of the definition (`sub2_program`); a hand-written program with the parameters exchanged returns another value (`sub2Swapped_refuted`, a refutation of that hand-written program, not a check of the frontend) |
| Scope mismatch: a variable outside its scope | does not elaborate (`#guard_msgs`) |
| Type mismatch: a parameter of type `Bool`, a `let` of type `Nat` | refused with the name and type (`#guard_msgs`) |
| Silently narrowed domain: a shift by an unbounded amount | refused by the check (`shiftBy_refused`); the masked shift is accepted (`masked_accepted`) and returns another value at amount `32` (`masked_refuted`) |
| Unsupported Lean terms: a conditional, a call of another function, a `let` inside an expression, a definition not written with its parameters | refused with the term (`#guard_msgs`) |
| Wrong tested value | `tested-claims.py teeth` with another Lean version |
| Reordered failures; lost law or shape constraints | not covered: the fragment has no failures, laws or shapes |

## Deviations from the pre-registration

- Variables are a natural number with a proof that it is in scope (`Exp.var i h`), not `Fin n`
  as pre-registered: a numeral of `Fin n` is taken modulo `n` (`(1 : Fin 1) = 0`), so a term
  that reads a variable outside its scope would elaborate and read another variable.
- Literals include a closed `Nat.cast`: Lean elaborates some numerals in a chain of operations
  as a cast (in the SWAR comparison that `model-frontend-models` reads, the `1` of `(m >>> 7) &&& 1`).
- The teeth of the elaboration controls are weaker than pre-registered. The pre-registration
  (section 4, H2) says that `check.sh` changes an expected message and the build fails. It
  changes an input instead (the call of `rotl` in `callsRotl` becomes `x.rotateLeft 7`, so the
  command succeeds where `#guard_msgs` requires an error), and only for that one of the seven
  `#guard_msgs` blocks; the other six have no teeth of their own.

## Running

```sh
bash experiments/model-frontend/check.sh
```
