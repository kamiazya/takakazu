# E1 pre-registration: case E (one model, compute sites in different crates)

Research-only, not adoption. No commit is allowed, so this file is frozen by sha256 and UTC time
(`PREREG-SHA256.txt`) and made read-only. Deviation recorded now: the requested directory `e1` already existed as
an unrelated file, so this experiment lives in `e1-case-e`.

Done before this file: reading the X1 record (report, generator, plans, layouts) and the architecture notes.
No E1 generator code, Lean file, crate or build exists yet.

## Inputs

- Model: `Fixtures/PipeE.lean`, a copy of X1's `Fixtures/Pipe.lean` with one minimal extension so that a named
  type exists: `structure Rejected where value : BitVec 32`; `validate` returns `Except Rejected (BitVec 32)`,
  so `normalize : Array (BitVec 32) -> BitVec 32 -> Except Rejected (Array (BitVec 32))`. Everything else
  (`rot13`, `fold16`, `pre`, `kernel`, `post`, unused `legacy`, theorem `pre_zero`) is unchanged. The model names
  no target, crate, buffer or device. One Lean file for every design and plan.
- Export: `export.json` `{"roots": ["Pipe.normalize"]}` (X1 format, unchanged).
- Products: the consumer asks for two products of the same Export: a CPU product (every declaration on the CPU)
  and a GPU product (named stages on the GPU, the rest on the CPU host). Compute sites are named explicitly; there
  is no default strategy and no fallback.
- Design (L), layout extended: the M3 layout format plus an optional 4th element on a `place` entry, a compute
  site `"cpu"` or `"gpu"`. The set of sites used as qualifiers is the set of products. For product `s`, an entry
  qualified `s` beats an unqualified entry; otherwise longest prefix wins as in M3. A qualified entry on a pipeline
  stage of the GPU product puts that stage on the GPU.
- Design (M), separate mapping: the layout file is byte-identical to X1's `layouts/single.json`
  (`Pipe -> pipe`); the declaration -> site mapping is X1's plan format (`{"realize": {decl: "gpu"}}`); a site ->
  crate rule `{"cpu": "pipe_cpu", "gpu": "pipe_gpu"}`. Derivation rule: a Rust realization used by both products
  goes to the layout's crate (the shared crate), keeping the layout's module; one used by one product goes to that
  product's crate; WGSL and host glue go to the GPU crate.
- Plans: `kernel` (`Pipe.kernel` on the GPU) and `prekernel` (`Pipe.pre` and `Pipe.kernel` on the GPU).
- Runs: `M-kernel`, `M-prekernel`, `L-kernel`, `L-prekernel` (L layouts written to give M's assignment),
  plus the L counterexample runs `L-min` (no line for helpers) and `L-dup` (an extra qualified line for `fold16`).
- Generated crates: `pipe` (shared types and shared CPU definitions), `pipe_cpu`, `pipe_gpu` (WGSL always; the
  host glue behind Cargo feature `wgpu` = optional dependency `wgpu`; async API; feature `blocking` adds an
  optional `pollster` wrapper). Hand-written: `app` (uses both, chooses the site explicitly; GPU path behind its own
  feature) and `cpu_only` (depends on `pipe_cpu` only). No runtime crate.

## Hypotheses, criteria, falsifiers

H1 (logical Export identical). A logical export record (Export roots, API Lean names = roots plus named types in
their signatures, sha256 of `export.json`) is computed by the generator per run. It is byte-identical across
M-kernel, M-prekernel, L-kernel, L-prekernel. Falsified by any difference.

H2 (model reused, not copied). All runs read one dump with one sha256 from one Lean file. Lean declarations added
or duplicated per site (for example `kernelGpu`): 0. Rust realizations of one Lean declaration emitted in more than
one crate: 0 in the four main runs. Prediction for the L counterexample `L-dup`: 1 (`fold16`), accepted by the L
rules without an error. Falsified if a main run needs a per-site Lean copy or duplicates a Rust realization.

H3 (type identity). In the four main runs `Rejected` is defined exactly once (in `pipe`) and both `pipe_cpu` and
`pipe_gpu` name `::pipe::Rejected`. `app` (with `--features gpu`, `cargo check`) passes an error value obtained
from `pipe_cpu::normalize` to a function typed by `pipe_gpu`'s result type and compares results of the two crates
with `==`. Negative control T-neg: a generation in which `Rejected` is copied into each site crate must make the same
`app` fail to compile with E0308. Falsified if `app` fails in a main run or T-neg compiles.

H4 (no GPU dependency for CPU-only users). `cargo tree -e normal` for `cpu_only`, and for `app` with default
features, contains none of `wgpu`, `wgpu-core`, `wgpu-hal`, `wgpu-types`, `naga`, `pollster`. Positive control:
`app --features gpu` shows `wgpu`; `--features blocking` adds `pollster`. Negative control D-neg: the generated tree
with a non-optional `wgpu` dependency appended to the shared crate must be reported as a leak for `cpu_only` by the
same check. Falsified if a clean consumer shows a listed package or D-neg is not reported.

H5 (a site change does not reach the model). From M-kernel to M-prekernel: sha256 of `Fixtures/PipeE.lean`,
`export.json`, the dump and the layout file are equal; only the site mapping differs; the logical export record
is equal (H1). Predicted, informational: the Rust signatures of both roots are equal between the two plans; `pre`
moves from `pipe` to `pipe_cpu` (an internal change). For L the layout file must change (prediction).

H6 (only needed definitions). Counted by `// lean:` markers. Predictions:
- M-kernel and L-kernel: `pipe` {Rejected, fold16, post, pre, validate}; `pipe_cpu` {kernel, normalize, rot13};
  `pipe_gpu` Rust {normalize}, WGSL {fold16, kernel, rot13}.
- M-prekernel and L-prekernel: `pipe` {Rejected, fold16, post, validate}; `pipe_cpu` {kernel, normalize, pre,
  rot13}; `pipe_gpu` Rust {normalize}, WGSL {fold16, kernel, pre, rot13}.
- `legacy` and `pre_zero` nowhere. Needed by both sites: `fold16` (Rust in `pipe`, WGSL in `pipe_gpu`).
- L-min: `rot13` lands in `pipe` although only the CPU product uses it (over-extraction).
Falsified if a main-run set differs.

H7 (fewer new concepts). New concept = a new input key, a new value domain or a new derivation rule not present
in M3/X1. Both counts are reported with the concrete list. Prediction: M needs no change to the layout format and
reuses X1's plan format, L needs no new file; neither is free of counterexamples. Counterexamples to look for:
L — over-extraction (L-min), silent duplication (L-dup), a site change edits the layout; M — the consumer cannot
pin an internal declaration to a crate across plans (`pre` moves), and two GPU products with different plans cannot
be named by a site -> crate rule. Not a pass/fail hypothesis; the verdict is the reported comparison.

## Other checks
- CPU meaning (sampled, not proof): `cargo test` compares `pipe_cpu::normalize` of each main run with reference
  values from Lean's interpreter: 7 boundary + 300 xorshift cases (seed 2463534242) + one 70000-element input
  (FNV-1a). 0 mismatches expected. Control: one mutated reference value gives exactly 1 mismatch.
- WGSL: `naga` 30.0.2 validates every generated `kernel.wgsl`. The GPU path is type-checked only; nothing is run on
  a GPU here.
- Determinism: two generator runs per configuration are byte-equal.
- Rejections kept from X1 (r1-r4) must still fire: `validate` on the GPU is refused.

## Limits
- `cargo check` only for anything with `wgpu`; never a `wgpu` rlib. Disk: stop if free space < 150 MB.
- Evidence classes in the report: proof / measured / sample / code reading / inference.
