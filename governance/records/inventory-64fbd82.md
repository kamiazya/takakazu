# Inventory of the experiments at 64fbd82

An agent's inventory, made by reading the repository at commit `64fbd82`. The candidate
destinations are proposals, not assessments; nothing here is approved.

## Dependencies

Every experiment with a `lakefile.toml` except `contract-vacuity` requires `evidentc`.
`gpu-conformance` has no `lakefile.toml`: it is a Cargo package that depends on
`crates/evident-kernels`, the crate generated from six of the models. Besides that:

| Experiment | Requires | Required by |
|---|---|---|
| `binary32-real` | mathlib | `derive-rayleigh`, `exp-f32`, `vector-length` |
| `derive-rayleigh` | mathlib, `binary32-real` | |
| `exp-f32` | mathlib, `binary32-real` | |
| `vector-length` | mathlib, `binary32-real` | |
| `wave-grid` | mathlib | |
| `prefix-xor` | | `block-scan` |
| `block-scan` | `prefix-xor` | |
| `integer-prng` | evident-std | `chip-word`, `evident-kernels` |
| `chip-word` | `integer-prng` | `evident-kernels` |
| `bounded-u32`, `crc16`, `xoshiro128-output`, `xoshiro128-state` | | `evident-kernels` |
| `evident-kernels` | the six above | |
| `contract-vacuity` | evident-std (not evidentc) | |
| `gpu-conformance` | `crates/evident-kernels` (Cargo; no Lake package) | |

Every experiment has a `check.sh` except `gpu-conformance`, which runs in its own workflow.
`bounded-u32`, `crc16`, `heat-grid`, `xoshiro128-output` and `xoshiro128-state` have no
`ci.json` and run with the defaults.

## Experiments

| Experiment | Kind | Results it appears to hold | Candidate destination |
|---|---|---|---|
| `binary32-real` | shared library | the standard model of rounding over ℝ and its composition over expressions; the error bound of the IR's `exp`; two examples with a control | shared-math (the rounding model); see the assessment |
| `derive-rayleigh` | model with refuted claims | a derived formula with a proven error bound; two refuted claims (finite on every positive input; release build equal to the `powi` reference) | model-kernel; the refutations retain |
| `exp-f32` | model | `e^x` on f32 as an IR program, with generated code | model-kernel |
| `vector-length` | model | `√(x² + y²)` on f32 with its error bound | model-kernel |
| `wave-grid` | model | one step of the damped 2-D wave equation; stability unknown for `C² ≥ 1/2` | model-kernel; the open bound retains |
| `heat-grid` | model with a refuted claim | one step of the 1-D heat equation; stability refuted when `2p > 2^s` | model-kernel; the refutation retains |
| `prefix-xor` | model and shared lemmas | the generated scan; the reference `prefixXor` on `BitVec n` with its composition law (`prefixXor_append`) | model-kernel (the scan); see the assessment for the reference |
| `block-scan` | model | one block step of a scanner for quoted text | model-kernel |
| `integer-prng`, `chip-word`, `bounded-u32`, `crc16`, `xoshiro128-output`, `xoshiro128-state`, `splitmix64`, `swar-byte-eq`, `tile-pattern` | models | one kernel each, with generated Rust and WESL | model-kernel |
| `evident-kernels` | aggregation | the crate `crates/evident-kernels` from six models | model-kernel (already shipping in `crates/`) |
| `overflow-policy` | semantics | the meaning of a 32-bit sum under four overflow policies | evidentc-core (candidate) |
| `contract-vacuity` | semantics | non-vacuity certificates for contracts and a strict profile | evident-std-core (stated intent) |
| `gpu-conformance` | harness | running the WESL package on a GPU and comparing with Rust | test-infrastructure |
| `ir-fuzz` | harness | a fuzz of the checked lowerings | test-infrastructure |

## Observations

- `crates/evident-kernels` already ships generated code from six experiments. Under the
  policy, that is a model-kernel placement made before the policy existed; it has no
  admission record.
- The negative results (in `derive-rayleigh`, `heat-grid`, `wave-grid` and the control in
  `binary32-real`) live inside experiments that also hold positive results. A retain
  record for them names a unit of the experiment, not the whole experiment.
