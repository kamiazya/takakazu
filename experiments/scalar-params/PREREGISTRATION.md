# scalar-params: pre-registration of `u32` parameters for `u32` indexed programs

This document was written before any definition, proof or code of the addition it describes. It
fixes the hypotheses, the scope, the acceptance criteria and the falsification controls, so that
the results in `README.md` can be read against it. It is not updated as the work changes; a later
deviation is recorded in `README.md` with its reason. The `f32` programs with parameters of this
experiment (`ScalarParams.ParamProgram`), their theorems, the wave step, the gather, their outputs
and the GPU record `experiments/gpu-conformance/records/scalar-params.json` are not part of this
addition and are not changed by it.

## 1. Question

`ScalarParams.ParamProgram` gives an `f32` indexed program (`Evidentc.Ir.F32IndexedProgram`)
scalar parameters, bound once per run by `Evidentc.Ir.bindParams`, and lowers them to function
parameters in Rust and WGSL with the lowering theorems carried over. The `u32` indexed programs of
the IR (`Evidentc.Ir.IndexedProgram`: one array of `u32` words updated in place) have no
parameters. Can a `u32` indexed program take `u32` parameters in the same way, with the existing
checked lowerings of `IndexedProgram` used for the body, so that the lowered function, called with
the parameter values, provably leaves the words that the program leaves with those values?

## 2. Scope

- New modules of this package only, beside `ParamProgram`; nothing in `Evidentc/` and no existing
  module of this experiment changes. A `U32ParamProgram` is a list of names of `u32` parameters and
  an `Evidentc.Ir.IndexedProgram`. The names and the statements follow `ParamProgram`
  (`runWith`, `run`, `checked`, `checked_nil`, `runWith_nil`, `names`, `paramsRead`,
  `toRust_runWith`, `toWgsl_runWith`), so that they can stay the same if parameters later move into
  the shared IR.
- `U32ParamProgram.runWith` binds the parameters once, before the body, with
  `Evidentc.Ir.bindParams` (every parameter of type `u32`), and runs the body
  (`Evidentc.Ir.execIStmts`) from that environment instead of the empty one. No statement of a
  checked program can assign a parameter (it is bound immutably), so each has one value for the
  whole run.
- The check is `IndexedProgram.checked` with the parameters added: the names of the parameters and
  of the declarations distinct and valid, the parameters in scope and immutable at the start of the
  body, and every parameter read (rustc's `unused_variables` under `-D warnings`). A parameter has
  no interval, so an index may read it only through the clamp that `Evidentc.Ir.Expr.bound` knows.
  The lowerings with the array named `state` also require `state` to be valid and distinct from the
  parameters and the declarations.
- The lowered functions are the library's indexed functions (`Evidentc.Rust.IndexedFnDef`,
  `Evidentc.Wgsl.IndexedFnDef`), whose body is the library's lowering of the body, unchanged, with
  the parameters printed after the array as `NAME: u32`:
  `pub fn NAME(state: &mut [u32; N], p: u32, q: u32, s: u32)` and
  `fn NAME(state: ptr<function, array<u32, N>>, p: u32, q: u32, s: u32)`.
- One instance: an explicit step of the 1-D heat equation in fixed point on 16 `u32` cells, in the
  form of `experiments/heat-grid`'s `heat_advance` (a loop over the interior cells, in place, the
  old left neighbour carried in a variable, the end cells held), with the weights and the shift as
  run-time parameters:
  `u'[i] = ((p * u[i-1] + q * u[i]) + p * u[i+1]) >> (s & 31)` for `0 < i < 15`, `+` and `*`
  modulo `2^32`, a logical shift. The caller computes `q` (for the heat equation `2^s - 2p`); the
  shift amount is masked to `s & 31` by the program, because the check of the IR requires a shift
  by an expression to be below 32.
- Out of scope: a lowering of `u32` indexed programs to a storage-buffer kernel with one cell per
  invocation and the parameters in a uniform binding (`experiments/storage-lowering` lowers `f32`
  programs only); parameters in the shared IR (`Evidentc/`); a parameter as a loop count; `f32`
  parameters of a `u32` program; and `ArrayProgram`.
- Placement: one module unit, `scalar-params/u32`, with the new modules of the definitions, the
  check and the lowerings and their theorems, proposed for the same destination as the existing
  unit `scalar-params/lowering`, appended to `governance/units.json`. The existing units are not
  changed.

## 3. Hypotheses

- **H1 (Rust lowering, theorem).** `U32ParamProgram.toRust_runWith`: for every program that passes
  the check with the array named `state`, all parameter values and all arrays, the Rust function
  in the semantics of the evidentc library, with the parameters bound by `Evidentc.Rust.bindParams`,
  leaves the words that `runWith` leaves with `Oob.trap` (both `none` included). Its proof reuses
  the theorems of the library's indexed lowering (`Evidentc.Ir.execIStmts_iStmtsToRust`,
  `Evidentc.Ir.execILet_words`) from the environment that binds the parameters. A Lean theorem with
  no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
- **H2 (WGSL lowering, theorem).** `U32ParamProgram.toWgsl_runWith`: the same for the WGSL
  function, for every behavior of an access out of range, and no `+` or `*` of it is a
  const-expression. The same axioms.
- **H3 (conservative extension, theorems).** `U32ParamProgram.runWith_nil` and
  `U32ParamProgram.checked_nil`: without parameters, a program and its check are the
  `IndexedProgram`'s; with no parameters the lowered functions print and run as the library's
  (`print_nil`, `run_nil`), so `Evidentc.Ir.IndexedProgram.toRust_run` and `toWgsl_run` are the
  special case without parameters (stated as a corollary).
- **H4 (instance).** The heat step passes the check (`decide`). The emitted Rust compiles with
  rustc `-D warnings` and the emitted WGSL validates with naga. On vectors of 7 sets of parameter
  values (among them `s ≥ 32`, `s = 0` and weights that make the sums wrap; the two weights differ
  in every set) the Lean results equal a Python implementation of the formula above with Python
  integers, written from this document; the compiled Rust equals the Lean results on every vector,
  bit for bit; and the WGSL AST evaluated in Lean equals the program on every vector.
- **H5 (no change elsewhere).** Every file that `check.sh` of this experiment generated before the
  addition is byte-identical after it, except `out/manifest.json` and `out/tested-claims.json`,
  which change by the new claims and their observed values only: the existing claims keep their
  text. Outside this experiment only `experiments/gpu-conformance` (a new binary, feature and
  section of `run.sh`) and `governance/units.json` (one appended unit) change; the existing GPU
  records do not change. The experiments that require mathlib are neither built nor compared.
- **H6 (GPU).** The WGSL function, called from a hand-written compute entry that reads `p`, `q`
  and `s` from a `var<uniform>` struct and passes them as arguments, on Mesa lavapipe, gives the
  words of the compiled Rust function on every state, for every set; the two mutated lowerings
  below give mismatched words. The environment of this work has no Vulkan driver: the run is added
  to `experiments/gpu-conformance/run.sh`, which the CI workflow runs, and H6 stays unknown until a
  record of that run is committed.

## 4. Falsification controls

- **Parameters swapped** (`swap`): a lowering that exchanges the names of the first two parameters
  `p` and `q` in the signature, the body unchanged. Expected to pass the check of the IR (proven by
  `decide`), rustc `-D warnings` and naga; expected to be caught by the value comparison, in Rust
  compiled and run and in the Lean semantics of the WGSL AST, on at least one vector of every set.
- **A parameter read as an array element** (`as_element`): a lowering that renames the parameter
  `p` to `_p` in the signature and binds `p` to the word of the array at the stored index before
  each store whose value reads `p`. Expected to pass rustc `-D warnings` and naga and to be caught
  by the value comparison as above. It is a mutated lowering, not a program; the check of the IR,
  applied to the mutated program, is expected to refuse it, since the renamed parameter is read by
  no statement.
- **Teeth of the comparisons.** A changed parameter in a copy of the vectors must be rejected by
  the Python comparison and by the compiled Rust; the manifest with a wrong count must fail the
  verification of the tested claims.

## 5. Acceptance

The addition is accepted when H1 to H5 hold and every control is caught as stated. A refuted
hypothesis is reported as refuted in `README.md`, not weakened. H6 stays unknown until the record
of a run on lavapipe is committed.
