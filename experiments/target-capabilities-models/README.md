# target-capabilities-models

A demonstration of the capability interface of
[target-capabilities](../target-capabilities/README.md) on two existing models whose programs
use the shared `u32` IR. This README is its retain record (docs/placement-policy.md, Retained
results): it is meant to stay here as an experiment, not to move.

## Question

Hypothesis H4 of [target-capabilities' pre-registration](../target-capabilities/PREREGISTRATION.md):
do the Rust and WGSL adapters built on the capability interface accept the programs of
existing models and produce exactly the output of the existing checked lowerings? And, as a
use of H3 on real programs: does a partial backend reject a model that needs the missing
operation while accepting one that does not?

## What was tried

The programs of xoshiro128-output (`xoshiro128pp_output` and `xoshiro128ss_output`: `+`, `*`,
rotation) and tile-pattern (`tile_pattern_word`: constant shifts, shifts by an expression, `/`,
`%`, `select`, a loop), required as Lake path dependencies and left unchanged, are lowered
through `TargetCapabilities.rustAdapter` and `TargetCapabilities.wgslAdapter` and compared with
their existing ASTs. The WGSL backend without rotation (`wgslNoRotation`) is run on both models.

## Result

| Claim | Status | Evidence |
| --- | --- | --- |
| `adapters_same_ast` | proven | `plusPlus_rust`, `starStar_rust`, `tile_rust`, `plusPlus_wgsl`, `starStar_wgsl`, `tile_wgsl` |
| `partial_backend_on_models` | proven | `noRotation_rejects_plusPlus`, `noRotation_accepts_tile` |
| `adapters_same_text` | tested | `check.sh`: diff of the printed text, 3 functions per target |
| `rust_output_parses` | tested | rustc 1.97.1 `-Dwarnings` on the emitted Rust |
| `wesl_output_validates` | tested | naga-cli 30.0.2 on the emitted WGSL |
| `rust_semantics_faithful`, `rust_printer_faithful`, `wgsl_semantics_faithful`, `wgsl_printer_faithful` | assumed | the Rust and WGSL AST semantics and printers agree with the tools |
| `target_wide_acceptance` | unknown | nothing about other programs, toolchain versions or targets |

The theorems are listed in `Axioms.lean` and depend on `propext`, `Classical.choice` and
`Quot.sound` only. `lake exe report diagnostics` prints:

```text
xoshiro128pp_output, WGSL without rotation: rejected: TargetCapabilities.Diagnostic.unsupported (TargetCapabilities.Target.wgsl) (TargetCapabilities.Op.rotl)
tile_pattern_word, WGSL without rotation: accepted
```

The proven part is the AST equality. The text comparison in `check.sh` prints both sides
through the same printers (`Rust.U32FnDef.print`, `Wgsl.U32FnDef.print`; the existing side
through `Ir.Program.toRust?` and `Ir.Program.toWgsl?`), from ASTs the theorems prove equal, so
it shows only that the report is wired to the adapters and to the existing lowerings. It does
not compare with the files that the generators of xoshiro128-output and tile-pattern emit, which
add templates and doc comments around the same functions.

The pre-registration's acceptance criterion for H4 speaks of "four functions"; the models have
three functions (xoshiro128-output's two and tile-pattern's one), each in two targets, so the
result is six theorems of AST equality. The pre-registration is left as written.

## Why it stays here

It depends on two model experiments, which no shared core may require, and it proves nothing
general: its theorems are instances of `rustAdapter_emit_checked`, `wgslAdapter_emit_checked`,
`legalize_without_rejects` and `legalize_without_eq` of target-capabilities on fixed programs.
Its value is as a record that the interface reproduces the existing output on real models and
as a regression check of that.

## What would change that

A destination that holds conformance checks of adapters on many models (test infrastructure
that runs every model with a shared-IR program through every adapter) would absorb it; so would
a change that makes the experiments' generators emit through the adapters, after which the
comparison would move into those experiments' own checks.

## Checks

```sh
bash experiments/target-capabilities-models/check.sh
```

The proofs build under a bound of 3 GiB of resident memory per Lean process
(`scripts/lean-mem.py`). The check needs rustc and naga-cli at the versions CI pins
(`RUSTUP_TOOLCHAIN=1.97.1`).
