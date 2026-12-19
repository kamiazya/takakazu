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

---

## Results (after the pre-registration commit)

Everything below was produced after the pre-registration above was committed (`cf59896`).
One command reruns the measurement and the comparison:

```bash
bash research/lavapipe-staleness/run-all.sh   # ~15 min here; the first cargo/lake build dominates
python3 -I research/lavapipe-staleness/compare.py report tests/gpu-conformance/records \
  research/lavapipe-staleness/results/fresh research/lavapipe-staleness/results/comparison.json \
  conversions exp fixed-point overflow-policy prefix-xor scalar-params splitmix64 two-sum wave
```

### Environment (verified, `results/environment.txt`)

| item | observed |
|---|---|
| OS | Ubuntu 24.04.5 LTS, kernel 6.18.44, x86_64 |
| mesa-vulkan-drivers | 25.2.8-0ubuntu0.24.04.5 |
| libllvm20 | 1:20.1.2-0ubuntu1~24.04.3 (`libvulkan_lvp.so` links `libLLVM.so.20.1`; no libllvm22 installed) |
| libvulkan1 | 1.3.275.0-1build1 |
| ICD | `/usr/share/vulkan/icd.d/lvp_icd.json`, sha256 `70d49f7f…2398`, api_version 1.4.318 |
| adapter selected (all 9 runs) | `llvmpipe (LLVM 20.1.2, 256 bits)`, device type Cpu, driver `llvmpipe`, driver info `Mesa 25.2.8-0ubuntu0.24.04.5 (LLVM 20.1.2)`, backend Vulkan, vendor 0x10005 |
| rustc | 1.97.1 (8bab26f4f 2026-07-14), pinned with `RUSTUP_TOOLCHAIN` (the default toolchain here is different) |
| crates (Cargo.lock, `--locked`) | wgpu 30.0.2, wesl 0.6.0 |
| Lean | leanprover/lean4:v4.36.0 (generators only) |

The adapter is selected by the run scripts' `VK_DRIVER_FILES`/`VK_ICD_FILENAMES`, which name the
lavapipe ICD alone; each run printed the adapter line above (`results/logs/*.log`).

### Question 1: classification

In scope: 16 claims in 9 manifests (every claim whose rule in `experiments/<e>/tested-claims.txt`
renders a `{gpu.*}` key of one of the nine records). Line numbers are at `07e05fe`.
"Least transferable part" is the pre-registered rule for claims that combine statements.

| # | experiment / claim | claim source | kernel / comparison | class | deciding part |
|---|---|---|---|---|---|
| 1 | conversions / `gpu_conversions_lavapipe` | `experiments/conversions/Main.lean:246`, `tested-claims.txt:10` | `experiments/conversions/prototype/conversions.wgsl`: f32↔i32/u32 conversions, `bitcast`, `extractBits`; `tests/gpu-conformance/src/bin/conversions.rs` | **a** | states the counts of "allowed" differences (`{…u32_to_f32.allowed}`, `{…f32_bits_roundtrip.allowed}`: where WGSL permits either neighbour or leaves bits open; `experiments/conversions/README.md` lines 64, 69). The remaining "0 mismatched where WGSL determines the value" is float conversion → would be c |
| 2 | conversions / `gpu_out_of_range_lavapipe` | `Main.lean:248`, `tested-claims.txt:16` | same | **a** | observed values of out-of-range, infinite and NaN conversions, which WGSL leaves indeterminate or clamps per implementation (`README.md` lines 66–68) |
| 3 | exp-f32 / `cpu_gpu_agreement_rust` | `experiments/exp-f32/Main.lean:139`, `tested-claims.txt:16` | `exp_f32.wesl` (f32 polynomial), tolerance 17·u; `src/bin/exp.rs` | **a** | states the number of bit-identical results (`{gpu.random.identical}`) and of NaNs with different bits — codegen/NaN-payload counts. The bound part ("0 outside 17u") is float → would be c |
| 4 | exp-f32 / `cpu_gpu_agreement_wesl` | `Main.lean:140`, `tested-claims.txt:20` | same | **a** | same as 3 |
| 5 | fixed-point / `cpu_gpu_agreement_rust` | `experiments/fixed-point/Main.lean:202`, `tested-claims.txt:19` | `fir_floor`, `fir_nearest`: u32 `+`, `*`, `^`, `&`, `>>` by a literal only (`experiments/fixed-point/Main.lean:183`, the emitted WGSL subset); entry calls only these two (`src/bin/fixed_point.rs:90–104`); `fir_f32` is in the module but never called ("compiled in but not run", line 22); comparison bitwise per word | **b** | integer-only, bit-exact |
| 6 | fixed-point / `cpu_gpu_agreement_wesl` | `Main.lean:203`, `tested-claims.txt:23` | same | **b** | same |
| 7 | overflow-policy / `cpu_gpu_agreement` | `experiments/overflow-policy/Main.lean:206`, `tested-claims.txt:13` | 13 functions, all `u32` parameters and results; the emitted WGSL subset is u32 `+`, `*`, `^`, `&`, `>>` by a literal, and `select` on `==`/`<` (`experiments/overflow-policy/Main.lean:191,193`), no float type or literal; bitwise per word (`src/bin/overflow_policy.rs:1–6`). The "native" part is CPU-only (Rust vs std) | **b** | integer-only, bit-exact |
| 8 | prefix-xor / `cpu_gpu_agreement_rust` | `experiments/prefix-xor/Main.lean:162`, `tested-claims.txt:12` | `^`, `<<`/`>>` by constants, `select` on u32 (`experiments/prefix-xor/README.md`, "The program"); bitwise | **b** | integer-only, bit-exact |
| 9 | prefix-xor / `cpu_gpu_agreement_wesl` | `Main.lean:163`, `tested-claims.txt:15` | same | **b** | same |
| 10 | scalar-params / `gpu_values` | `experiments/scalar-params/Main.lean:319`, `tested-claims.txt:17` | f32 damped wave step with run-time coefficients; bit equality up to NaN | **a** | states that the 24675 pairs outside WGSL's f32 semantics (non-finite coefficients) "gave equal results on this platform", NaN-bit counts, and mutant mismatch counts. The in-scope agreement part is float → would be c |
| 11 | splitmix64 / `cpu_gpu_agreement_rust` | `experiments/splitmix64/Main.lean:145`, `tested-claims.txt:11` | u64 as u32 pairs: `* + ^ << >>`, `select` for the carry (`experiments/splitmix64/README.md`, table); no float in the generated WGSL; bitwise | **b** | integer-only, bit-exact |
| 12 | splitmix64 / `cpu_gpu_agreement_wesl` | `Main.lean:146`, `tested-claims.txt:14` | same | **b** | same |
| 13 | two-sum / `gpu_sum_relation_lavapipe` | `experiments/two-sum/Main.lean:187`, `tested-claims.txt:18` | f32 TwoSum / FastTwoSum; `run-two-sum.sh` lines 12–13: "WGSL allows reassociation, which breaks the sum relations" | **a** | the claim IS the observed failure counts (`two_fail` 3043257, `fast_fail` 1521639), a property of this codegen |
| 14 | two-sum / `gpu_dekker_lavapipe` | `Main.lean:189`, `tested-claims.txt:27` | f32 Dekker product, bit equality up to NaN | **a** | states NaN results with different bits (8 and 367 here). The "0 failures, 0 differing words" part is float → would be c |
| 15 | wave-grid / `cpu_gpu_agreement_rust` | `experiments/wave-grid/Main.lean:153`, `tested-claims.txt:11` | f32 stencil (`run-wave.sh` lines 2–4), bit for bit; 0 NaN results | **c** | float arithmetic compared bit-exactly |
| 16 | wave-grid / `cpu_gpu_agreement_wesl` | `Main.lean:154`, `tested-claims.txt:16` | same | **c** | same |

Totals: a = 7, b = 7, c = 2.

**Found out of scope: `experiments/assumed-ops/records/gpu-exp.json`.** This is also a Mesa 25.2.8 /
LLVM 20.1.2 record (`driver-info` "Mesa 25.2.8-0ubuntu0.24.04.5 (LLVM 20.1.2)", run of 2026-12-06),
and three claims cite it: `lavapipe_exp_within_wgsl_bound`, `lavapipe_exp_within_relative_reading`
and `gpu_control` (`experiments/assumed-ops/tested-claims.txt:21-27`). It is not under
`tests/gpu-conformance/records/`, so the pre-registered scope excludes it. These three claims were
not classified and not rerun; their status on 26.2.4 is **unknown**. The in-scope list above is
therefore not every claim in the repository that cites a 25.2.8 record.

**The (b) argument, stated once for claims 5–9, 11, 12.** Every compared word is computed by
`u32` operations only (wrapping `+` and `*`, `^`, `&`, shifts by constants below 32,
comparisons, `select`; the exact subset per experiment is in the table); the comparison is per word and bit-exact; and the property is "the
emitted WGSL computes the same words as the emitted Rust". If WGSL defines these operations
exactly, every conforming implementation produces the same words, so the 25.2.8 run is evidence
about the emitted WGSL that does not depend on float code generation, and the LLVM 20 → 22 change
does not touch it. Two caveats keep this from being more:

- *Assumed, not checked here:* that WGSL specifies these operations exactly. The repository
  itself records this as an assumption (e.g. `experiments/fixed-point/README.md` line 92:
  `wgsl_semantics_faithful`); the WGSL specification text was not reachable from this machine,
  so this study did not re-check it.
- *Not excluded:* a miscompilation of integer code by Mesa 26.2.4 / LLVM 22. The argument assumes
  driver conformance; it does not test it. The status on 26.2.4 is therefore "reused by argument",
  not tested.

**Note on (a).** Seven claims carry, besides an agreement statement, an observed value or count
of behaviour that WGSL leaves open (neighbour choice, out-of-range values, NaN payload bits, the
behaviour outside the finite-math scope, reassociation failure counts). Those values may change
on 26.2.4 without either driver being wrong, so the claim as written cannot be carried over even
if the underlying agreement still holds; a new record would have to restate them.

### Question 2: same-environment reproducibility

All nine scripts ran once, unmodified, in a `git archive` copy of `07e05fe` under `work/`
(gitignored). Each exited 0, which includes the script's own mutant negative controls and its own
`tested-claims.py same` check against the committed record. Fresh records: `results/fresh/`;
run logs (Lean build output removed): `results/logs/`; program output: `results/program-output/`;
generated-artifact digests: `results/artifact-digests.txt`.

| record | committed date | result keys equal / differ / one-sided | identity keys differing | H2 |
|---|---|---|---|---|
| conversions | 2026-12-03 | 138 / 0 / 0 | date | holds |
| exp | 2026-12-05 | 26 / 0 / 0 | date | holds |
| fixed-point | 2026-12-03 | 6 / 0 / 0 | date | holds |
| overflow-policy | 2026-12-03 | 9 / 0 / 0 | date | holds |
| prefix-xor | 2026-12-02 | 9 / 0 / 0 | date | holds |
| scalar-params | 2026-12-05 | 101 / 0 / 0 | date | holds |
| splitmix64 | 2026-12-02 | 9 / 0 / 0 | date | holds |
| two-sum | 2026-12-05 | 87 / 0 / 0 | date | holds |
| wave | 2026-12-05 | 24 / 0 / 0 | date | holds |

Every identity field other than `date` (host, rustc, both package versions, adapter, driver-info,
wgpu, wesl) matched. Every result field matched, including the codegen-dependent counts of the
(a) claims (e.g. two-sum `two_fail` 3043257, exp `total.identical` 16784477). Per-key detail:
`results/comparison.json`.

What this shows: the nine records are reproducible in the same software environment (same
packages, same rustc, same crates) on this machine; the runs are deterministic at the level of
the recorded counts. It shows nothing about Mesa 26.2.4 / LLVM 22.1.2.

Observation for evidence binding: the records bind driver, rustc and crate identity but no
digest of the shader or of the generated Rust, and keep counts rather than output hashes, although
the programs print FNV-1a hashes of inputs and outputs (see `results/logs/fixed-point.log`). A
change of the generated code that leaves every count equal would still pass `check_record`.

### Question 3: negative controls

`compare.py controls` on each of the nine committed records (`results/comparison.txt`,
`results/comparison.json`, field `controls`): 64 controls, all behaved as expected.

| control | expected | observed (9 records) |
|---|---|---|
| identical copy | not flagged | not flagged, 9/9 |
| one bit of a mismatch count flipped (e.g. `0 -> 1`, `770 -> 771`) | flagged as result difference | flagged, 9/9 |
| one bit of an observed output word flipped (`00000001 -> 00000000`; only conversions keeps words) | flagged | flagged, 1/1 |
| one bit of another count flipped (e.g. `4194304 -> 4194305`; added after the pre-registration) | flagged | flagged, 9/9 |
| `driver-info` changed to `Mesa 26.2.4-1ubuntu1~26.04.1 (LLVM 22.1.2)` | flagged as identity difference | flagged, 9/9 |
| a result key deleted | flagged as missing | flagged, 9/9 |
| committed record checked against target Mesa 26.2.4 / LLVM 22.1.2 | identity-mismatch | identity-mismatch, 9/9 (`results/stale.txt`) |
| copy carrying the target identity (added after the pre-registration) | no identity-mismatch | no identity-mismatch, 9/9 |

Terminology: the check above, called `stale` in `compare.py` and `results/stale.txt` (and in
pre-registered control 5), is a **driver-identity check only** — "identity-mismatch": the record's
`driver-info`/`adapter` do not name Mesa 26.2.4 / LLVM 22.1.2. It flags all nine records, including
the ones behind the (b)-reusable claims, and is separate from the (b) argument. The "stale" of
Question 1 means "no (b) argument"; a record can be identity-mismatched and still support a (b)
claim by that argument.

Two controls were added after the pre-registration (marked in the table). No control exercises
the `only_fresh` branch (a key present only in the fresh record); that branch is untested.

Control of the controls (`compare.py broken`, `results/broken-comparator.txt`): with a
deliberately broken comparator that ignores result keys, 3 or 4 controls per record report
`CONTROL FAILED` (every result-perturbation control), so the controls can fail.

### Question 4: fail-closed status for Mesa 26.2.4 / LLVM 22.1.2 (lavapipe only)

| # | claim | class | 26.2.4 status |
|---|---|---|---|
| 1 | conversions / gpu_conversions_lavapipe | a | unknown |
| 2 | conversions / gpu_out_of_range_lavapipe | a | unknown |
| 3 | exp-f32 / cpu_gpu_agreement_rust | a | unknown |
| 4 | exp-f32 / cpu_gpu_agreement_wesl | a | unknown |
| 5 | fixed-point / cpu_gpu_agreement_rust | b | reused by argument (assumed WGSL u32 semantics); not tested on 26.2.4 |
| 6 | fixed-point / cpu_gpu_agreement_wesl | b | reused by argument (assumed WGSL u32 semantics); not tested on 26.2.4 |
| 7 | overflow-policy / cpu_gpu_agreement | b | reused by argument (assumed WGSL u32 semantics); not tested on 26.2.4 |
| 8 | prefix-xor / cpu_gpu_agreement_rust | b | reused by argument (assumed WGSL u32 semantics); not tested on 26.2.4 |
| 9 | prefix-xor / cpu_gpu_agreement_wesl | b | reused by argument (assumed WGSL u32 semantics); not tested on 26.2.4 |
| 10 | scalar-params / gpu_values | a | unknown |
| 11 | splitmix64 / cpu_gpu_agreement_rust | b | reused by argument (assumed WGSL u32 semantics); not tested on 26.2.4 |
| 12 | splitmix64 / cpu_gpu_agreement_wesl | b | reused by argument (assumed WGSL u32 semantics); not tested on 26.2.4 |
| 13 | two-sum / gpu_sum_relation_lavapipe | a | unknown |
| 14 | two-sum / gpu_dekker_lavapipe | a | unknown |
| 15 | wave-grid / cpu_gpu_agreement_rust | c | unknown |
| 16 | wave-grid / cpu_gpu_agreement_wesl | c | unknown |

No claim is tested on 26.2.4 by this study. All results here are for one software adapter,
lavapipe (llvmpipe) on x86_64; they say nothing about other Vulkan drivers, other backends, or
any physical GPU.

### Deviations from the pre-registration

- `exp-f32` and `wave-grid` require mathlib for their proofs. The machine had about 3 GB of free
  disk, too little for a mathlib checkout, so in the disposable copy only, `run-all.sh` removes the
  `mathlib` and `binary32_real` requires from those two lakefiles before building the `generate`
  executable. Their `Main.lean` imports no mathlib module (`ExpF32.Kernel`/`WaveGrid` and
  `Evidentc`). The proofs of these experiments were not built or checked. That the generated code
  is the code that produced the committed records is supported only by the fact that the fresh
  records equal the committed ones on every result key.
- The other seven experiments also built only the `generate` executable (`lake build generate`);
  none of their proofs were built or checked here either.
- Artefacts produced by hand, not by `run-all.sh` (commands as run, from the repository root,
  with the disposable copy still under `work/repo`):
  - `results/environment.txt`: `/etc/os-release`, `dpkg-query -W mesa-vulkan-drivers libllvm20
    libvulkan1 libllvm22`, `cat`/`sha256sum` of `lvp_icd.json`, `uname -m -s -r`,
    `RUSTUP_TOOLCHAIN=1.97.1 rustc --version`, `ldd libvulkan_lvp.so | grep -i llvm`;
  - `results/artifact-digests.txt`: `sha256sum` of the generated `.rs`, `.wesl` and `vectors.txt`
    files in `work/repo/experiments/*/out/` and of `experiments/conversions/prototype/*`;
  - `results/logs/*.log`: `run-all.sh` writes the full log there; the committed copies were then
    trimmed by hand to the first line plus everything from the `ICD:` line on, with cargo
    `Compiling`/`Downloaded` lines removed (the Lean build output was dropped for size);
  - `results/comparison.*`, `results/stale.txt`, `results/broken-comparator.txt`: `compare.py`
    `report`, `stale` and `broken` respectively.
  `results/program-output/` was copied by hand from `out/` at the time; `run-all.sh` now writes it
  there directly (path changed after the runs; not re-run).
- `compare.py`'s bit-flip helper first treated `00000001` as decimal; it was fixed before the
  reported control run.

### Limitations

- One run per script; determinism across repeated runs was not measured beyond this one
  agreement with the committed record.
- Counts, not words: equal counts do not prove equal output words (no output digest is recorded).
- The (b) argument rests on an assumption (exact WGSL u32 semantics; driver conformance) that is
  not checked here; it is property-specific and does not cover the claims' scope sentences, which
  stay statements about the 25.2.8 run.
- The classification was made by reading source; it is a judgement under the pre-registered rule,
  not a proof. A reviewer could reasonably split the (a) claims into their (a) and (c) parts.
- Lavapipe only; no physical GPU; no other driver; x86_64 only.
