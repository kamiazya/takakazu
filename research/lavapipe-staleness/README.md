# Lavapipe record staleness: Mesa 25.2.8 / LLVM 20.1.2 records under a Mesa 26.2.4 / LLVM 22.1.2 CI

Research record (not for merging). Base revision: `07e05fe`.

## Pre-registration

Written and committed before any claim was classified and before any run.

### Scope

Nine committed records under `tests/gpu-conformance/records/` were produced by hand on
Mesa 25.2.8 / LLVM 20.1.2 (Ubuntu 24.04): `conversions`, `exp`, `fixed-point`,
`overflow-policy`, `prefix-xor`, `scalar-params`, `splitmix64`, `two-sum`, `wave`. CI now runs
Mesa 26.2.4 / LLVM 22.1.2 (Ubuntu 26.04). The claims in scope are the manifest claims whose
rules (`experiments/<name>/tested-claims.txt`) render a value of one of these nine records
(a `{gpu.*}` key of a `record gpu ...` line). Claims citing only a 26.2.4 record are out of scope.

### Question 1: classification criteria

Each in-scope claim is classified for the 26.2.4 environment by this procedure, applied in
order, from the claim text (rules file and generator `Main.lean`) and the shader/kernel source
it runs. A claim that combines several statements gets the class of its least transferable part
(a before c before b).

- **(a) affected.** The claim states specific observed values or counts of behaviour that WGSL
  leaves implementation-defined or that the experiment itself documents as driver- or
  codegen-dependent (for example the value of an out-of-range float-to-integer conversion, the
  number of pairs on which a float error-free transformation fails, NaN payload bits). A driver
  or LLVM change may change these values without either environment being wrong, so the
  statement does not carry over; it remains a correct historical statement about the 25.2.8 run.
- **(b) reusable for the stated property.** Only when ALL hold, checked in source and cited:
  1. every operation on the path from the inputs to each compared output word is an integer
     operation (u32/i32 add, sub, mul, bitwise, shifts, comparisons, select, bitcast of an
     integer, array indexing) whose result WGSL determines exactly; no f32 arithmetic, no float
     builtin, no conversion between float and integer;
  2. the comparison is bit-exact per output word (not a tolerance and not equality up to NaN);
  3. the property claimed is a property of the emitted WGSL under WGSL semantics (the driver is
     only the witness), so a conforming implementation must produce the same words.
  The argument is then: the 25.2.8 run is evidence about the emitted WGSL that does not depend
  on float code generation. It is NOT evidence that 26.2.4 executes it correctly (a driver
  miscompilation of integer code is not excluded); the status on 26.2.4 is "reused by argument",
  never "tested". The argument rests on the assumption that WGSL specifies these integer
  operations exactly; if that assumption is not checked against the WGSL specification text in
  this study, it is labelled assumed.
- **(c) re-verify.** Every other claim: any compared word that passes through f32 arithmetic,
  a float builtin, or a float/integer conversion, whether compared bit-exactly, up to NaN, or
  within a tolerance. LLVM 20 and LLVM 22 may generate different float code (contraction,
  reassociation, builtin lowering, denormal handling), so agreement must be observed again.
- Without a stated property-specific argument meeting (b), a record is **stale**, not reusable.

### Question 2: same-environment reproducibility

Hypothesis H2: rerunning each of the nine hand-run scripts once in this container (claimed to
be Ubuntu 24.04, mesa-vulkan-drivers 25.2.8-0ubuntu0.24.04.5, libllvm20 20.1.2) gives a fresh
record whose every result field equals the committed record.

- Environment is verified first: `/etc/os-release`, `dpkg-query` for `mesa-vulkan-drivers`,
  `libllvm20`, `libvulkan1`, the ICD file, and the adapter line printed by each run (must be
  `llvmpipe`, device type Cpu). rustc is pinned to the record's 1.97.1 through `RUSTUP_TOOLCHAIN`.
- The scripts are not modified. They run in a disposable copy of the tree at `07e05fe`
  (`git archive`, under `work/`, gitignored), so nothing is written to the tracked tree or to
  `tests/gpu-conformance/records/`. Generated inputs (`experiments/<name>/out/`) are produced in
  that copy by the experiment's own `lake exe generate` subcommands only as far as the run script
  requires; one heavy build at a time.
- Field categories: **identity** = `date`, `host`, `rustc`, `package.*`, `adapter`,
  `driver-info`, `crate.*`, `exit-code` is a result; **result** = every other key.
- Comparison (`compare.py`): per key, equal / differ / only-in-committed / only-in-fresh, split by
  category. H2 holds iff no result key differs or is missing on either side. H2 is refuted for a
  record if any result key differs. `date` is expected to differ and is reported, not counted.
- A run that does not complete is reported as not run, never as reproduced.

### Question 3: negative controls (each must be observed to fail)

On copies of a committed record: (1) the identical copy must compare clean (positive control);
(2) one result value changed (a mismatch count 0 -> 1, and one observed bit flipped) must be
flagged as a result difference; (3) `driver-info` changed to the 26.2.4 string must be flagged as
an identity difference; (4) a deleted result key must be flagged as missing; (5) a staleness
check of each committed record against the CI target identity (Mesa 26.2.4, LLVM 22.1.2) must
flag every one of the nine records as stale.

### Question 4: status table, fail closed

Each claim's 26.2.4 status is `unknown` unless classified (b), in which case it is
`reused by argument (not tested on 26.2.4)`. No claim is labelled tested on 26.2.4. Lavapipe
results say nothing about other drivers or physical GPUs.

### Refutation conditions

- The environment claim is refuted if any of the checked versions differs or the adapter is not
  llvmpipe; runs are then reported as a different environment, not as reproduction.
- A (b) classification is withdrawn if any compared word's path is found to include a float
  operation or the comparison is not bit-exact.
