# model-frontend-models

Applies the frontend of the experiment `model-frontend` to two existing models, whose IR
programs were written by hand: the xoshiro128++ and xoshiro128** output functions of
`xoshiro128-output`, and the SWAR byte comparison of `swar-byte-eq`. Each function is written
once as an ordinary Lean definition and read with `model_frontend`. The package requires
`model-frontend`, `xoshiro128-output` and `swar-byte-eq`, and changes none of them; it is kept
apart from `model-frontend` so that the frontend depends on evidentc only.

## What it shows

The program that the checked translation generates from each definition is the hand-written
program, with the same parameters, `let` names, operations and literals (`plusPlus_toChecked`,
`starStar_toChecked`, `byteEq_toChecked`, by `rfl`). Every existing theorem about those
programs and their kernels therefore applies to the generated programs unchanged, and the
existing kernels' Rust and WGSL ASTs return the definitions by the existing lowering theorems
(`plusPlusRust_eval`, `plusPlusWgsl_eval`, `starStarRust_eval`, `starStarWgsl_eval`,
`byteEqRust_eval`, `byteEqWgsl_eval`).

That each program returns its definition on every input follows from the frontend alone
(`plusPlusProgram_eval`, `starStarProgram_eval`, `byteEqProgram_eval`), with no proof about the
program written here. The program declared with its parameters in the other order is read
with that order and is not the hand-written one (`plusPlusSwapped_ne`).

## What stays written by hand

| Model | Hand-written before | Through the frontend |
| --- | --- | --- |
| xoshiro128 output | the two programs as IR constructors; `plusPlusProgram_eval` and `starStarProgram_eval` | the two definitions with `BitVec.rotateLeft`; one rewrite each to the reference with the existing lemma `rotateLeft_eq_rotl` (`plusPlus_eq_reference`, `starStar_eq_reference`) |
| SWAR byte comparison | the program as IR constructors; its specification `program_eval` (`bv_decide`) | the definition; the specification is still `SwarByteEq.program_eval`, applied to the generated program (`byteEq_spec`) |

The reference of xoshiro128-output writes the rotation as its own function `rotl`, which the
frontend refuses rather than unfolds: unfolding would give two shifts and an `|` in the IR, not
the rotation the hand-written program uses. `byteEq_spec` is the one theorem here that trusts
`Lean.ofReduceBool`, through `SwarByteEq.program_eval`; `check.sh` names it with `--native`.

The comparison counts what is written in the sources; it is not a measurement of effort, and
says nothing about models outside the fragment (loops, several results, `f32`).

## Claims

`lake exe report manifest` prints the manifest; `lake exe report models` the typed
representations that the frontend read. The proven claims name theorems listed in
`Axioms.lean`, which `check.sh` checks. That the semantics of the Rust and WGSL ASTs agrees
with rustc and WGSL is assumed, as in the existing experiments.

## Deviations from the pre-registration

The pre-registration of the experiment `model-frontend` (its `PREREGISTRATION.md`, section 4,
H3) registered the theorems of this package as "none trusting `Lean.ofReduceBool`".
`byteEq_spec` does trust it: it cites the existing theorem `SwarByteEq.program_eval`, proved
with `bv_decide`, to connect the SWAR definition to the byte mask `matchMask`. The theorems
that H3 is about (the equalities of programs, the values of the programs and the end-to-end
theorems of the kernels) do not; `byteEq_spec` was added beyond H3, to show that an existing
specification theorem applies to the generated program, and `check.sh` names it with
`--native`, the only such theorem.

## Retain record

This package is a record of research that stays in this experiment; it is not meant to move.

- **Question.** Does the frontend of `model-frontend` reproduce, for existing models whose IR
  programs were written by hand, exactly those programs, so that the existing theorems about
  them and their kernels apply unchanged, and what remains written by hand?
- **What was tried.** The xoshiro128++ and xoshiro128** output functions of
  `xoshiro128-output` and the SWAR byte comparison of `swar-byte-eq`, each written once as a
  Lean definition and read with `model_frontend`; the checked translation compared with the
  hand-written program; the existing lowering and specification theorems applied to the
  generated programs; the parameters declared in the other order as a control.
- **Result, with the statuses of its claims** (the manifest, `lake exe report manifest`):
  - proven: the three generated programs are the hand-written ones (`plusPlus_toChecked`,
    `starStar_toChecked`, `byteEq_toChecked`); each program returns its definition on every
    input by the frontend alone (`plusPlusProgram_eval`, `starStarProgram_eval`,
    `byteEqProgram_eval`), and the xoshiro128 definitions equal the reference by one rewrite
    each (`plusPlus_eq_reference`, `starStar_eq_reference`); the existing Rust and WGSL ASTs
    return the reference or the definition (`plusPlusRust_eval`, `plusPlusWgsl_eval`,
    `starStarRust_eval`, `starStarWgsl_eval`, `byteEqRust_eval`, `byteEqWgsl_eval`); the
    SWAR definition computes the byte mask (`byteEq_spec`, trusting `Lean.ofReduceBool`
    through `SwarByteEq.program_eval`); the parameters in the other order give another program
    (`plusPlusSwapped_ne`);
  - assumed: the semantics of the Rust and WGSL ASTs agree with rustc and WGSL;
  - unknown: whether the frontend reduces the work of writing models; what is still written
    by hand is counted from the sources above, not measured.
- **Why it stays.** It is evidence for the frontend, not a result of its own. It generates no
  code (the kernels and their crates stay those of `xoshiro128-output` and `swar-byte-eq`),
  spans two mathematical problems, and restates the definitions of existing model kernels, so
  it is not a model kernel; it is not a reusable checking responsibility either.
- **What would change that.** If the model kernels `xoshiro128-output` and `swar-byte-eq`
  were rewritten to obtain their programs through the frontend, these definitions and
  theorems would move into those kernels, and this package would be removed rather than
  placed. A frontend that covered more of the IR (loops, several results) would call for a new
  comparison, not for moving this one.

## Running

```sh
bash experiments/model-frontend-models/check.sh
```
