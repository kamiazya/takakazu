# storage-lowering: pre-registration of scalar parameters in a uniform binding

This document was written before any definition, proof or code of the addition it describes. It
fixes the hypotheses, the scope, the acceptance criteria and the falsification controls, so that
the results in `README.md` can be read against it. It is not updated as the work changes; a later
deviation is recorded in `README.md` with its reason. The per-cell lowering of this experiment
(`toKernel?`), its theorems, its outputs and its GPU record are not part of this addition and are
not changed by it.

## 1. Question

`experiments/scalar-params` gives an `f32` indexed program `f32` and `u32` scalar parameters,
bound once per run, and lowers them to function parameters in Rust and WGSL. This experiment
lowers the loop nest of an `f32` indexed program to a WGSL compute entry point over storage
buffers, one cell per invocation, but only for programs without parameters. Can the per-cell
entry point read the parameters from one `var<uniform>` binding, a struct with one member per
parameter, with a theorem that running it once for every id of the grid, in any order, leaves the
arrays that the program with those parameter values leaves?

## 2. Scope

- New modules of this package only; nothing in `Evidentc/` and no existing module of this
  experiment changes. An experiment cannot require another one without leaving the dependency
  closure of `evidentc-core`, so the program with parameters is defined here again, with the same
  meaning as `ScalarParams.ParamProgram.runWith` of scalar-params (the parameters bound once by
  `Evidentc.Ir.bindParams`, then the body), and that sameness is stated, not proven.
- The entry point is the per-cell kernel of this experiment with, in addition, a struct type with
  one `f32` or `u32` member per parameter, in the order of the parameters, a binding
  `@group(0) @binding(m) var<uniform> NAME: TYPE;` after the `m` storage bindings, and one line
  `let p = NAME.p;` per parameter in the entry point, so that the body is printed as before and
  reads each parameter by its name.
- In the model the uniform buffer holds the arguments, one per parameter, bound once for the whole
  dispatch, before any invocation. The host is assumed to write parameter `i` as a 32-bit
  little-endian word at byte offset `4 i`, the offset of the `i`-th member of a struct of `f32` and
  `u32` members under the memory layout of WGSL (to be checked against the specification; the
  section numbers are not checked at the time of writing). Whether the host must pad the buffer
  to a multiple of 16 bytes is not established.
- A parameter may be read by the stored values, and by indices of arrays that the body does not
  store, through the check of the IR as in scalar-params. The own cell of an invocation (the index
  of its stores) must not read a parameter: the cells of the grid are computed by the generator
  without parameter values.
- Two programs: the wave step of this experiment with the three coefficients as `f32` parameters
  `a`, `b`, `d` (`prev[k] = ((a * ((w + e) + (n + s))) + (b * c)) - (d * prev[k])`, the formula of
  scalar-params), and the gather of scalar-params, `dst[i] = (src[min(k, 7) + i] * s) + f32(k)` for
  `i < 8` on 16 cells, with `s: f32` and `k: u32`, one invocation per `i`.
- Out of scope: a run on a GPU (no Vulkan driver in the environment of this work), the Rust side
  (parameters are function parameters there, scalar-params), parameters in the loop form, a
  parameter as a loop count, and moving anything into `Evidentc/`.
- Placement: one unit, `storage-lowering/uniform`, with the new modules of the lowering and its
  theorem, proposed for `evidentc-core`, appended to `governance/units.json`.

## 3. Hypotheses

- **H1 (theorem).** For every program with parameters that the new checked lowering accepts,
  every binary32 interface, every behavior of an access out of range, all parameter values, all
  arrays of the program's shape and every list of ids whose ids in the grid are a permutation of
  the grid, the dispatch of the entry point with those values in the uniform binding leaves the
  arrays that the program leaves with those values (both `none` included). A Lean theorem with no
  axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
- **H2 (no change elsewhere).** Every file that `check.sh` of this experiment generated before the
  addition (the kernels, the loop forms, the vectors, the comparison logs, for every grid side it
  tests) is byte-identical after it, except `out/default/manifest.json`, which changes by the new
  claims only: its existing claims keep their text. No other experiment reads a changed file
  (only this directory and `governance/units.json` change), so their outputs are not regenerated;
  the experiments that require mathlib are neither built nor compared.
- **H3 (naga).** naga-cli validates the entry points with the uniform binding for the wave step
  on grids of 8, 3, 4, 5, 13 and 64 cells a side, and for the gather.
- **H4 (Lean, tested).** The entry points evaluated in Lean by the compiled generator equal the
  programs, bit for bit, on every vector: the wave step on 6 sets of coefficients (3 of them with a
  non-finite coefficient: `a = +∞`, `b` a quiet NaN, `d = -∞`), the gather on 7 values of `k`
  (`0`, `3`, `7`, `8`, `1000`, `2^24 + 1`, `2^32 - 1`). A check of the compiled generator, which
  H1 already covers.
- **H5 (independent reference).** On the same vectors, the results of the programs equal a Python
  implementation of the two formulas written from this document, under bit equality up to NaN.
- **H6 (GPU).** Unknown: not run. The manual procedure is written in `README.md`.

## 4. Falsification controls

- **Fields swapped.** An entry point whose struct lists `b` before `a`, while the host writes the
  arguments in the order of the parameters. naga is expected to accept it. In the Lean model it must
  differ from the program on at least one wave vector of every set.
- **One field read twice.** An entry point with `let b = NAME.a;`. naga is expected to accept it.
  Its Lean model (the correct entry point run with the value of `a` for `b`) must differ from the
  program on at least one wave vector of every set.
- **A `u32` member read as `f32`.** The gather's entry point with `k: f32` in the struct. naga is
  expected to reject it (an `f32` index), and the Lean model gives it no value (the arguments do
  not match the members).
- **Refused by the check** (Lean, by `decide`): a program whose own cell reads a parameter, and a
  program with a parameter named like the uniform binding.

## 5. Acceptance

The addition is accepted when H1 to H5 hold and every control is caught as stated. A refuted
hypothesis is reported as refuted in `README.md`, not weakened. H6 stays unknown until a run on a
GPU is recorded.
