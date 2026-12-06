# storage-lowering: pre-registration of the GPU run of the entry points with a uniform binding

This document is an addendum to [PREREGISTRATION.md](PREREGISTRATION.md). That document left H6
(GPU) unknown and the run on a GPU out of scope. This addendum was written before any host code,
script change or record of the run it describes. It fixes what runs, the inputs, the comparison,
the predictions, the negative controls, the record keys and what would refute the claims, so that
the results in `README.md` can be read against it. It is not updated as the work changes; a later
deviation is recorded in `README.md` with its reason.

No theorem, Lean definition or existing `generate` subcommand changes. The subcommands that the
run needs exist: `uniform-kernel`, `uniform-gather`, `uniform-mutant NAME`, `uniform-vectors` and
`uniform-gather-vectors`.

## 1. Question

On Mesa lavapipe, through wgpu, do the generated per-cell entry points with the scalar parameters
in a uniform binding compute, bit for bit, the arrays that the Lean programs (`UProgram.run`)
compute with those parameter values? The claim is `uniform_gpu_values`, now `unknown`.

## 2. What runs

- **Kernels.** The wave kernel of `lake exe generate uniform-kernel` (side 8, coefficients `a`,
  `b`, `d` as `f32` members of `Params`) and the gather kernel of `lake exe generate
  uniform-gather` (`s: f32`, `k: u32`), as printed, unedited. They are generated in
  `experiments/gpu-conformance/run-storage.sh`, as the kernels of the existing run are.
- **Host.** A new binary of `experiments/gpu-conformance`, behind the existing cargo feature
  `storage-lowering` (no new crate). The arrays are storage buffers at `@group(0) @binding(0)`
  (`cur` or `src`, read) and `@binding(1)` (`prev` or `dst`, read and write), each of exactly its
  length (64 or 16 words). The uniform buffer is at `@binding(2)`.
- **Uniform buffer (a choice of the host, not established by the sources read).** Parameter `i`
  is written as the 32-bit little-endian word of its bits (`f32` or `u32`) at byte offset `4 i`,
  the layout of claim `uniform_layout_faithful` (assumed). The buffer is padded with zero words to
  a multiple of 16 bytes: 16 bytes for the wave step (three words and one zero word) and for the
  gather (two words and two zero words). A buffer without padding is not run.
- **Dispatch.** The dispatch of the theorems' applications: one workgroup of `8 × 8` for the wave
  step (36 ids in the grid, 28 past it), one workgroup of 64 for the gather (8 in the grid, 56
  past it). One dispatch per vector; before each, the host writes both arrays and the uniform
  buffer of that vector, and after it reads back the written array (`prev` or `dst`, all of its
  cells, those that the program does not write included).

## 3. Inputs

- The 1248 wave vectors of `generate uniform-vectors`: 6 sets of coefficients, each on the 208
  pairs of `generate vectors` (8 edge cases and 200 pairs of values in `[-1, 1)`). Three sets have
  only finite coefficients (`default`, `undamped`, `negative_b`); three have one non-finite
  coefficient (`a_inf`: `a = +∞`; `b_nan`: `b` the quiet NaN `0x7FC00000`; `d_neg_inf`: `d = -∞`).
- The 35 gather vectors of `generate uniform-gather-vectors`: 7 values of `k` (0, 3, 7, 8, 1000,
  `2^24 + 1`, `2^32 - 1`) with their `s`, 5 sources each, `dst` holding `-1` in every cell before
  the run.
- The expected arrays are the last field of each line, the result of the Lean program.

## 4. Comparison

- A vector is **compared** when every `f32` value it involves is zero or a normal finite value:
  the coefficients (wave) or `s` (gather), every input cell, and every cell of the Lean result.
  `k` is a `u32` and is not classified. WGSL lets an implementation give an indeterminate value
  for a NaN or an infinity and flush subnormal values (§ 15.7.2, the finite math assumption), so
  only these vectors have one allowed result. Every cell of the read-back array of a compared
  vector must have the bits of the Lean result (sign of zero included). Since no value of a
  compared vector is a NaN, this is plain bit equality.
- The other vectors (by the rule above, every vector of the three non-finite sets, and any vector
  of a finite set with a subnormal value) are run and reported: the number of them whose array
  equals the Lean result under bit equality up to NaN (`scripts/f32_results.rs`, as in
  `storage.rs`), and the counts of that equality on their values. They are not part of the pass
  criterion and no equality is claimed for them beyond the counts observed.
- The host exits 1 when a value of a compared vector mismatches, or when a set with finite
  coefficients, or the gather, has no compared vector (so that a run that compares nothing does
  not pass); 2 on a usage or setup error (including wgpu rejecting a module or a binding); 0
  otherwise.

## 5. Predictions

- **G1.** On the three sets with finite coefficients and on the gather, 0 mismatched values among
  the compared vectors.
- **G2.** Every vector of the three finite sets (208 each) and of the gather (35) is compared:
  none is expected to involve a subnormal value. A smaller count is reported as a refuted
  prediction, not a failure, provided that each finite set and the gather have at least one
  compared vector (section 4).
- **G3 (non-finite sets).** No prediction is made that counts as a criterion. Section 4 compares
  none of their vectors. The hand-written entry of `src/bin/scalar_params.rs` on the same driver
  gave arrays identical up to NaN on all pairs of these three sets, which is a weak expectation
  for a different entry point, not a requirement. The counts are recorded as observed.

## 6. Negative controls on the GPU

Each runs the host with one changed kernel and must make it exit 1, with at least one differing
compared vector in each of the three sets with finite coefficients (wave) or among the compared
gather vectors (gather). `run-storage.sh` fails otherwise.

- `swap-fields`, `same-field` and `as-element` of `generate uniform-mutant`, as printed, in place
  of the wave kernel (the gather kernel unchanged). Expected: the number of differing compared
  vectors per finite set equals the count of the Lean model of `generate uniform-compare` for that
  set (`swap-fields` and `same-field` at least 206 of 208, `as-element` 206 of 208 in each). This
  equality is a prediction, reported as held or refuted; the criterion is the one above.
- A gather with its two members exchanged (`k: u32` listed before `s: f32`), made in
  `run-storage.sh` from the generated gather kernel by a text substitution that the script checks
  took effect. It is not a Lean mutant and has no count in the model; it reads the bits of `s` as
  `k` and the bits of `k` as `s`.
- `u32-as-f32` is not run: naga rejects it in `check.sh`, and wgpu would refuse to create the
  module, so it says nothing about the values.

## 7. Record

The keys are added to `experiments/gpu-conformance/records/storage.json` by `run-storage.sh`
(`scripts/tested-claims.py grab-all`), which compares the run with the committed record as it
does now:

- per wave set and for the gather: the numbers of vectors, of compared vectors, of mismatched
  values among them, of other vectors and of those identical up to NaN, under a prefix `uniform.`;
- the counts of the equality of `scripts/f32_results.rs` (compared, both NaN, NaN with different
  bits, mismatched) on the values of the compared vectors and on those of the other vectors, per
  set and for the gather, under `uniform.agree.`;
- per control and per set, the number of compared vectors that differ, under `uniform-control.`.

The existing keys of the record keep their values; only the date and the keys `measured.` may
change with the new run. The claim `uniform_gpu_values` moves to `tested` with the numbers of the
record and rules in `tested-claims.txt` that render them, scoped to what section 4 compares; its
text states the counts of the non-finite sets as observed, not as equality required by anything.

## 8. What would refute

- A mismatched value of a compared vector (G1): `uniform_gpu_values` is not moved to `tested`,
  and the mismatch is reported.
- wgpu rejecting a generated kernel, or the binding of the padded uniform buffer: the host and
  layout described in section 2 do not run as stated; reported.
- A control with no differing compared vector in some set with finite coefficients: the control
  is not caught on the GPU; reported as refuted, and the run fails.
- G2 and the per-set counts of section 6 are predictions; a different count is reported as
  refuted, not as a failure of the run.

A passing run says nothing about other inputs, other drivers or GPU hardware (claim
`gpu_values_other_platforms` stays unknown), and does not establish the layout assumption
(`uniform_layout_faithful` stays assumed): it is evidence that the offsets used were read as the
members on this driver.
