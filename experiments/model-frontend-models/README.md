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

## Running

```sh
bash experiments/model-frontend-models/check.sh
```
