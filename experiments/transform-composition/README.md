# transform-composition

The shared library proves each rewrite and each lowering on its own (`Ir.Program.rewrite_eval`,
`Ir.Program.toRust_eval`, `Ir.Program.toWgsl_eval`), and proves each pair that is used together
again (`Ir.Program.rewrite_toRust?_eval`, `Ir.Program.rewrite_toWgsl?_eval`). There is no common
statement of what a pass guarantees, so a new chain of passes needs a new end-to-end proof.

This experiment states one small contract for a semantics-preserving pass and proves its
composition once, for every pair of passes. The existing `u32` rewrite and the Rust and WGSL
lowerings are instances of it, built from their existing theorems; the end-to-end theorems of
the two chains, which share one rewrite pass, follow from the composition. A chain whose stages
do not fit does not elaborate, or needs a side condition that is refuted. The package depends
on evidentc only, and nothing under `Evidentc/` changes. [PREREGISTRATION.md](PREREGISTRATION.md)
fixes the hypotheses, acceptance criteria and negative controls.

## The contract

A language `Lang I O` is a type of programs with an evaluation from inputs `I` to observations
`O`. A `Pass S T` has:

| Field | Meaning |
| --- | --- |
| `run` | the transformation, from programs of `S` to programs of `T` |
| `pre` | where it applies |
| `post` | what it establishes of its output, for a later pass |
| `inRel`, `outRel` | the relation from target inputs to source inputs, and from source observations to target observations |
| `sound` | under `pre`, related inputs give related observations |
| `establishes` | under `pre`, the output meets `post` |

The relation is on whole-program observations (refinement of input-output behaviour), not a
step-by-step simulation. An exact pass relates equal inputs to equal observations (`Pass.exact`,
`Pass.Exact`).

`Pass.comp f g bridge` runs `f`, then `g`. Its one proof obligation is `bridge`, that the
postcondition of `f` implies the precondition of `g`; the relations of the composite are the
relational compositions of those of `f` and `g`, as for the realizations of
`experiments/realization-relations` (that package is not required, since it requires other
experiments). Exactness is kept (`Pass.Exact.comp`).

A `Checked S T` returns a program or a diagnostic. Its soundness is about what it accepts, so a
sequence of checked passes is sound with no bridge (`Checked.comp`); what the sequence
establishes and that it accepts every program of a precondition need the bridge
(`Checked.Ensures.comp`, `Checked.Accepts.comp`). A pass with a decidable precondition gives the
checked pass that tests it (`Pass.toChecked`).

## The instances

| Pass | From, to | Pre | Post | Built from |
| --- | --- | --- | --- | --- |
| `rewritePass` | IR, IR | `Ir.Program.checked` | `Ir.Program.checked` | `Ir.Program.rewrite_eval`, `Ir.Program.rewrite_checked` |
| `rustLower name` | IR, Rust AST | `Ir.Program.checked` | none | `Ir.Program.toRust_eval` |
| `wgslLower name` | IR, WGSL AST | `Ir.Program.checked` | `noConstArith` | `Ir.Program.toWgsl_eval`, `Ir.Program.toWgsl_noConstArith` |

`rustChain` and `wgslChain` compose the same `rewritePass` with each lowering, with the identity
as the bridge. The checked chains `rustChecked` and `wgslChecked` sequence the rewrite, which
accepts every program, with the lowering that tests the check; they are, as functions, the
existing route `p.rewrite.1.toRust? name` and `p.rewrite.1.toWgsl? name` (`rustChecked_run`,
`wgslChecked_run`, by `rfl`).

`lake exe report rust` prints what the checked Rust chain emits for the sample program
`(x + (6 ^ 3)) * (x + (6 ^ 3))`, where `^` is exclusive or, on which the rewrite folds `6 ^ 3` and shares `x + 5`:

```rust
pub fn sample(x: u32) -> u32 {
    let cse_0 = x.wrapping_add(5u32);
    cse_0.wrapping_mul(cse_0)
}
```

## What is proven, tested and assumed

Proven (theorems, listed in `Axioms.lean`, depending on `propext`, `Classical.choice` and
`Quot.sound` only; `check.sh` also checks that every theorem a proven claim names is listed):

- Composition for every pair of passes: `Pass.comp` (its soundness is a field, proven once in
  the definition), `Pass.Exact.comp`, `Pass.Exact.eval_eq`; for checked passes `Checked.comp`,
  `Checked.Ensures.comp`, `Checked.Accepts.comp`, `Checked.Exact.comp`, `Checked.Exact.eval_eq`,
  and `Pass.toChecked_accepts`, `Pass.toChecked_ensures`, `Pass.toChecked_run_of_not`.
- The instances are exact passes: `rewritePass_exact`, `rustLower_exact`, `wgslLower_exact`.
- End to end, for every checked program and every list of arguments, by the composition alone:
  `rustChain_eval`, `wgslChain_eval`, `wgslChain_noConstArith`; the checked chains accept every
  checked program (`rustChecked_accepts`, `wgslChecked_accepts`) and keep the value of what they
  accept (`rustChecked_exact`, `wgslChecked_exact`), and the existing theorems
  `Ir.Program.rewrite_toRust?_eval` and `Ir.Program.rewrite_toWgsl?_eval` are rederived from the
  composition (`rewrite_toRust?_eval'`, `rewrite_toWgsl?_eval'`).

Tested by `check.sh` (the values in the manifest are verified against what it observed by
`scripts/tested-claims.py`, with a teeth control): rustc with `-Dwarnings` and naga accept what
the checked chains emit for the sample program, whose text is byte-equal to that of the existing
route and differs from the lowering without the rewrite; and the elaboration controls below.
One program, not a statement about others.

Assumed: that the Rust and WGSL AST semantics agree with rustc and WGSL on the emitted subset,
and that the printers print the ASTs the proofs are about.

## Negative controls

| Control | Result | Where |
| --- | --- | --- |
| Mismatched intermediate language: the Rust lowering composed with the WGSL lowering | does not elaborate (the WGSL lowering, a pass from the IR, where a pass from Rust is expected) | `#guard_msgs` in `TransformComposition/Negative.lean`; `check.sh` requires a copy with the composition made to fit to fail |
| Missing side condition: the identity pass (post `True`) before the WGSL lowering | the identity bridge does not elaborate; no bridge exists (`Negative.no_bridge`); the statement it would give is refuted on `x` rotated by 0, where the IR gives `1` on `[1]` and the WGSL AST no value (`Negative.unchecked_wgsl_refuted`) | `#guard_msgs`, theorems |
| Rejected legalization: `x` rotated by 0 through the checked chains | refused with `Ir.Program.uncheckedMessage` (`Negative.wgslChecked_rejects`, `Negative.rustChecked_rejects`); `report rejected` prints it | theorems, `check.sh` |
| Wrong tested value: the manifest with another rustc version | fails verification | `tested-claims.py teeth` in `check.sh` |

An elaboration error is checked by Lean's build, not proven: the message text is that of the
pinned Lean version.

## Scope and what is not shown

The instances are the `u32` family `Ir.Program` and exact relations. Not shown: approximate
passes and the composition of error bounds (for which `experiments/realization-relations` and
`experiments/binary32-real` have the mathematical results), failure precedence, evaluation
order and effects, termination, memory and environment assumptions, the binding of evidence to
revisions (stale evidence), the other families and rewrites (`F32Rewrite`, `F32DivRecip`,
`IndexedRewrite`), and the per-target legality of `experiments/target-capabilities` as the
legalization step, which this package cannot require while it depends on evidentc only. In this phase
the contract did not reduce the proof: the end-to-end theorems re-derived here were already
one-line rewrites, and the composed versions are about as short. Whether it reduces the work of
adding a pass or a target is not measured.

## Checks

```sh
bash experiments/transform-composition/check.sh
```

The proofs build under a bound of 3 GiB of resident memory per Lean process
(`scripts/lean-mem.py`). The check needs rustc and naga-cli at the versions CI pins
(`RUSTUP_TOOLCHAIN=1.97.1`).
