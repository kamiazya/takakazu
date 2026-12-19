# E1: case E — one Lean model, a shared crate, a CPU crate and a GPU crate (research record, not adoption)

Lean-core-only Lake project (Lean v4.36.0), rustc/cargo 1.97.1, Python 3, naga 30.0.2, wgpu =30.0.2 and
pollster =1.0.3 (type-checked only). The Rust and WGSL come from research printers and a research generator. No
Evidentc guarantee applies to any of it.

Evidence labels: **proof** (none in this record), **measured**, **sample** (finitely many inputs), **code reading**,
**inference**.

## 0. Summary

- **Nothing ran on a GPU.** The GPU crate was only type-checked (`cargo check`, with and without its features) and
  its WGSL was only validated by `naga`. The async runtime and the blocking wrapper were never executed.
- Both input designs could express case E for this fixture:
  - (L): the M3 layout extended with a compute-site qualifier;
  - (M): the unchanged layout, plus X1's declaration → site file and a site → crate rule.
- (L) and (M) produced the same crates, assignment and APIs for both plans [measured]. This holds by construction:
  the L layouts were written to give M's assignment (PREREG, design L).
- The logical Export record was the same in every run. This holds by construction [code reading]; the runs behaved
  as designed [measured].
- Lean source is reused: one model file, one dump, 0 per-site Lean declarations [measured]. Emitted text is
  produced per target: some declarations appear in both Rust and WGSL, and the root in two crates (§3.2).
- Type identity:
  - the model type `Rejected` exists once, in the shared crate;
  - a CPU result and a GPU result fit in one `Vec` and compare with `==` [measured: type check];
  - the copy control (T-neg) fails with E0308 [measured].
- CPU-only consumers have no `wgpu`, `naga` or `pollster` in `cargo tree -e normal`. The leak control was
  reported [measured].
- A site change touched no Lean file, Export, dump or layout file under (M) [measured]. Under (L) the layout has to
  change, because L takes its plan only from the layout [code reading].
- Concepts (§4): the count depends on how finely rules are counted. This record does **not** claim that (M) needs
  fewer concepts. (M) keeps site changes out of the layout. (L) lets the consumer pin internal items to a crate.
  Each design has measured counterexamples.
- One prediction was falsified: L-dup was **rejected** as ambiguous, not silently duplicated (H2). The check that
  rejected it was added after pre-registration (§7).
- After review: the generator now refuses a fallback other than `"none"`; before, it silently ignored it (§5, §7).
- One generator defect was found by a control and fixed (§7).

## 1. Pre-registration

- `PREREG.md` sha256 `faa130d04724219f28e237a90d6d859e10ec8a6075c51390180f5b3497656e8d`, 2026-12-18T01:46:45Z
  (`PREREG-SHA256.txt`). Both files are read-only.
- Done before it: reading the X1 record and the architecture notes. No E1 code existed.
- Deviation: the requested directory name was already taken by an unrelated file, so this experiment lives in
  `e1-case-e` (stated in the pre-registration).

## 2. Method

Model. `lean/Fixtures/PipeE.lean` is X1's `Pipe.lean` plus `structure Rejected where value : BitVec 32`.
`validate` returns `Except Rejected (BitVec 32)`. The file has 10 declarations and names no target, crate or device.
One dump (`out/pipeE.jsonl`, sha256 `83966ee9…`) is read by every run.

Products. The consumer asks for one product per compute site:
- `cpu`: every declaration on the CPU;
- `gpu`: the named stages on the GPU, the rest on the CPU host.

There is no default strategy and no fallback. A GPU stage still has to pass X1 rules r1–r4 (`x1gen.check_plan`,
reused unchanged).

Designs.

| | (L) layout with a site qualifier | (M) separate mapping |
|---|---|---|
| layout | `layouts/L/*.json`: M3 format; a `place` entry may have a 4th element `"cpu"`/`"gpu"` | `layouts/single.json`, byte-identical to X1's |
| sites | implied by the qualifiers: a `gpu`-qualified entry naming a stage puts it on the GPU | `sites/gpu-kernel.json`, `sites/gpu-pre-kernel.json`, byte-identical to X1's plan files |
| crates per site | named in the qualified entries | `rules/site-crates.json` `{"cpu": "pipe_cpu", "gpu": "pipe_gpu"}` |
| shared crate | whatever unqualified entries match | derived: a Rust realisation used by more than one product goes to the layout's crate; one used by a single product goes to that product's crate |

Generator. `tools/e1gen.py` imports `m3gen.py` and `x1gen.py` (copied from X1, unchanged). It uses:
- the closure, the plan check (r1–r4) and the segment builder;
- the WGSL printer;
- the M3 visibility and cycle logic;
- the renderer.

New in it:
- a per-product root template (async on the GPU);
- the per-product assignment;
- a resolution check (a reference from a crate must resolve to one place in every product that crate serves);
- the GPU crate's features;
- a report `e1-report.json` that keeps the logical Export apart from the physical API.

Generated crates:
- `pipe` (shared);
- `pipe_cpu`;
- `pipe_gpu`:
  - without features it only exposes `KERNEL_WGSL` and `STAGES`, so the user can bring their own runtime;
  - feature `wgpu` = optional dependency, an async `normalize(&Gpu, ..)` and `Gpu::new()`;
  - feature `blocking` adds an optional `pollster` wrapper;
  - no runtime crate is required.

The device glue (`tools/gpu_runtime_async.rs`) is X1's fixed runtime text made async. It waits with `poll_fn` and a
non-blocking device poll.

Hand-written downstream:
- `hand/app` exposes `normalize_cpu` and `normalize_gpu` (the consumer names the site; no selection policy). Its
  GPU path is behind its own `gpu` feature. `same_on_both` puts the two crates' results in one `Vec`.
- `hand/cpu_only` depends on `pipe_cpu` only.

Runs:
- main runs: `M-kernel`, `M-prekernel`, `L-kernel`, `L-prekernel`;
- L counterexamples: `L-min` (no line for the helper `rot13`) and `L-dup` (one extra qualified line for `fold16`);
- controls:
  - `M-bad-validate`, `L-bad-validate`;
  - `M-bad-fallback` (added after review);
  - `T-neg` (an M3 `copy` rule for `Rejected` and `validate`);
  - D-neg.

Checks:
- `tools/check-run.sh` runs:
  - `cargo check --workspace` with default features, `--features gpu` and `--features blocking`;
  - `cargo test -p cpu_only -p app`;
  - `cargo tree -e normal` for four consumer configurations; a failing `cargo tree` is reported as a failure, not
    as "none" (changed after review; all six runs were re-run and matched);
  - `naga`.
- `tools/determinism.sh` regenerates everything and compares it with `gen/`.
- `tools/measure.py` writes `out/measure.json`.

Line numbers refer to the final `tools/e1gen.py`; the review cited lines of the earlier version, which are 3 lower
from line 141 on.

Lock. `lock/Cargo.lock` is X1's lock, used as the **starting** lock. The resolved lock actually used is
`out/Cargo.lock.M-kernel` (sha256 `8d0b18cc…`). It differs from the starting lock only in the workspace members
(`app`, `cpu_only`, `pipe_cpu`, `pipe_gpu` added, `harness_b` removed) [measured]. The other runs used the same
workspace path and starting lock; their resolved locks were not saved [inference: the same].

## 3. Results per question

### 3.1 Logical Export identical (H1: holds by construction)

- [code reading] The record is built only from `export.json`, the roots, their Lean closure and the named types in
  the roots' signatures (`e1gen.py:164,184-188`). Products, layout and sites do not enter it, so
  equality across designs and plans follows from the code, not from the experiment.
- [measured] The runs behaved as designed: the record's hash is `44cd0a7b…` in all six generated runs. The record
  holds: roots `Pipe.normalize`; API `Pipe.Rejected`, `Pipe.normalize`; the Lean closure; and the sha256 of
  `export.json`.
- The physical API is recorded separately per crate. It is equal between (L) and (M) for each plan [measured].
  This is by construction, because the L layouts were written to give M's assignment.

| plan | physical API (all crates) | `pipe` | `pipe_cpu` | `pipe_gpu` |
|---|---|---|---|---|
| kernel (M and L) | 7366abf7… | cf976eb6… | 38940157… | d0528be0… |
| prekernel (M and L) | 68ba2bc8… | aa40b428… | 38940157… | a5422c42… |
| L-min | e08ac3d7… | 67549341… | 38940157… | d0528be0… |

### 3.2 Model reused, not copied (H2: holds for Lean source; one prediction falsified)

Lean source [measured]:
- one Lean model file, 10 declarations;
- 0 per-site declarations, checked by name only: no name contains gpu, cpu, wgsl or device;
- one dump sha256 for every run.

Emitted text, M-kernel (L-kernel is the same; in the prekernel plan `pre` moves to `pipe_cpu` in Rust and is also in
WGSL) [measured, `// lean:` markers]:

| Lean declaration | Rust copies (crates) | WGSL copies |
|---|---|---|
| `Rejected`, `validate`, `post`, `pre` | 1 (`pipe`) | 0 |
| `fold16` | 1 (`pipe`) | 1 (`pipe_gpu`) |
| `kernel`, `rot13` | 1 (`pipe_cpu`) | 1 (`pipe_gpu`) |
| `normalize` (root) | 2 (`pipe_cpu`: CPU composition; `pipe_gpu`: host glue that dispatches to the device) | 0 |

- So the Lean source is reused, and the emitted text is produced per target.
- The generator's counter of "duplicated Rust realisations" was 0 in the four main runs and in L-min. **It
  excludes roots** (`e1gen.py:304`); `normalize` is in Rust twice, as the table shows.
- **Falsified prediction:** L-dup was predicted to be accepted with 1 duplicate. It was rejected instead:
  `Pipe.fold16 referenced from crate pipe resolves to [('pipe', ()), ('pipe_cpu', ())]`. The shared `post` would have
  to call a different `fold16` in each product. The resolution check that rejected it was not in the
  pre-registration (§7, deviation 3).
- Argument, not machine-checked: under (M) without `copy` the check cannot fire. A shared item is used by every
  product, so everything it refers to is also used by every product and is shared as well.

### 3.3 Type identity (H3: holds) [measured: type check]

- In all four main runs, and also in L-min:
  - `pub struct Rejected` is defined only in `pipe`;
  - `pipe_cpu` names `::pipe::Rejected` 2 times and `pipe_gpu` 3 times.
- `app::same_on_both` compiled with `--features gpu` and `--features blocking`. Its body is
  `let both = vec![on_cpu, on_gpu]; both[0] == both[1]`. This method differs from the pre-registered one (§7).
- T-neg (`Rejected` and `validate` copied into each site crate) fails at that line:
  `error[E0308]: mismatched types … expected pipe_cpu::Rejected, found pipe_gpu::Rejected`.
- Note: without features, T-neg has 1 warning (`pipe_gpu::validate` never used), because only the feature-gated
  root uses it.

### 3.4 No GPU dependency for CPU-only users (H4: holds) [measured]

| consumer | GPU packages in `cargo tree -e normal` |
|---|---|
| `cpu_only` | none |
| `app` (default; it depends on `pipe_gpu` without features) | none |
| `app --features gpu` | naga, naga-types, wgpu, wgpu-core, wgpu-hal, wgpu-types |
| `app --features blocking` | the same + pollster |

- These are the same in all six runs, including T-neg.
- D-neg: a non-optional `wgpu` dependency appended to the shared crate's `Cargo.toml` is reported for `cpu_only`
  (`tools/gpu-deps.sh` exit 1; `out/control-dneg.log`).

### 3.5 A site change does not reach the model (H5: holds) [measured, except where marked]

| input | M-kernel | M-prekernel | L-kernel | L-prekernel |
|---|---|---|---|---|
| `PipeE.lean` | 6f428e36… | same | same | same |
| `export.json` | 34f75cb6… | same | same | same |
| dump | 83966ee9… | same | same | same |
| layout | 04b3afc6… (X1's) | same | bdcaa743… | c92340e0… (+2 lines) |
| sites | cabd174a… (X1's) | 6e8820fd… (X1's) | – | – |

- Under (L) the layout must change for any site change [code reading]: L takes its plan only from the layout
  (`e1gen.py:128`). The measured hashes show that it did change here.
- The root signatures did not change between the plans; the `pipe_cpu` API hashes are equal.
- `pipe_gpu` differs only in `STAGES` (`["stage_kernel"]` → `["stage_kernel", "stage_pre"]`).
- Internal change: `pre` moves from `pipe` to `pipe_cpu`, so the shared crate loses `pub fn pre`. That item is public
  but is not API (cross-crate use forces `pub`). Anyone who used it would break.

### 3.6 Only the needed definitions (H6: holds) [measured, `// lean:` markers]

| run | `pipe` | `pipe_cpu` | `pipe_gpu` Rust | `pipe_gpu` WGSL |
|---|---|---|---|---|
| M/L-kernel | Rejected, fold16, post, pre, validate | kernel, normalize, rot13 | normalize | fold16, kernel, rot13 |
| M/L-prekernel | Rejected, fold16, post, validate | kernel, normalize, pre, rot13 | normalize | fold16, kernel, pre, rot13 |
| L-min | Rejected, fold16, post, pre, **rot13**, validate | kernel, normalize | normalize | fold16, kernel, rot13 |

- `legacy` and `pre_zero` are emitted nowhere.
- Needed by both sites:
  - `Rejected`, `validate`, `post` and `fold16` (plus `pre` in the kernel plan) live in `pipe`;
  - `fold16` is additionally realised in WGSL inside `pipe_gpu`.
- In L-min, `rot13` lands in the shared crate although only the CPU product uses it (over-extraction, predicted).

### 3.7 Other checks

- CPU meaning [sample]: `pipe_cpu::normalize` of all six runs matched Lean's interpreter on:
  - 307 cases (62 of them expected errors);
  - one 70000-element input (FNV-1a).

  The mutated-reference control gave exactly 1 mismatch.
- `naga` accepted all generated `kernel.wgsl` files (exit 0) [measured]. This says nothing about their meaning.
- r2: `validate` on the GPU is rejected under both designs (r2 and r1) [measured].
- Fallback: `M-bad-fallback` (`"fallback": "cpu"`) is refused:
  `fallback 'cpu': only "none" is supported (no implicit rerouting)` [measured; refusal added after review].
- Determinism: two generations of every run were byte-equal (`tools/determinism.sh`) [measured].
- Warnings: 0 in every check of the main runs.

## 4. (L) vs (M): concepts (H7) [code reading of `e1gen.py`]

Concept list.

- Shared by both: the **product** (one Export realised once per compute site). It is new relative to X1, where one
  generation had one plan.
- (L):
  1. the site qualifier on a `place` entry (a new value in the layout);
  2. products = the set of qualifiers used;
  3. a qualified entry beats an unqualified one of the same prefix;
  4. the qualifier means "compute site" on a pipeline stage and "crate only" elsewhere;
  5. the per-product resolution check (reachable: L-dup).
- (M):
  1. the site → crate rule file (`rules/site-crates.json`), a second input next to the site map (the site map reuses
     X1's plan format);
  2. products = the rule's keys;
  3. used by more than one product → layout crate, else product crate;
  4. the same resolution check, unreachable without `copy` (argument, §3.2).

The difference depends on how finely rules are counted:
- counting as listed gives L 5 and M 4;
- counting L's items 2–4 as one "qualifier semantics" rule gives 3 against 4;
- not counting the shared resolution check gives 4 against 3.

So this record does **not** claim that (M) needs fewer concepts. The difference that does not depend on counting:
a site change edits the layout under (L) and only the site map under (M).

Counterexamples:

- (L)
  - Over-extraction when the consumer omits helper lines (L-min) [measured].
  - Conflicting placements across products need a new check (L-dup) [measured].
  - The layout changes whenever a site changes [code reading; observed here].
  - The qualifier is overloaded. "A GPU product whose stage stays on the CPU but lives in `pipe_gpu`" cannot be
    written [code reading].
- (M)
  - An internal item moves between crates when a site changes (`pre`), and there is no input to pin it
    [measured move; the missing input is code reading].
  - One crate per site, so two GPU products with different plans cannot be named [code reading]. (L) has the same limit.
  - The M3 `copy` rule gets a per-product meaning (used by T-neg) [code reading].
  - A CPU stage used only by the GPU product would go to `pipe_gpu` and be dead code without the `wgpu` feature.
    T-neg shows that warning [measured in T-neg; the general case is inference].

## 5. Relation to the recorded decisions

- Input form (only a declaration → site mapping, no new IR or DSL):
  - (M) uses the site map plus a **second input**, `rules/site-crates.json`;
  - an option not tested: fold the site → crate rule into the layout file (for example a key mapping each site to a
    crate). The layout would then change only when crates change, not when sites change.
- Explicit sites, no implicit behaviour:
  - the X1 plan format has a `fallback` field;
  - as first run, the generator **ignored** it and fixed it to `"none"` (`e1gen.py:144` dropped the field when building the plans; `e1gen.py:168` passes `"none"` to the X1 check), so a
    site map with `"fallback": "cpu"` would have been accepted silently. That is implicit behaviour, which the
    decision against implicit rerouting does not allow;
  - after review, the generator refuses any fallback other than `"none"` (control `M-bad-fallback`). All earlier
    outputs regenerated byte-identical (§7). (L) has no fallback field.
- Interpretation (inference, not a decision): (M) keeps the layout unchanged and site changes in one file. (L) is
  better only when the consumer wants to pin internal items.

## 6. Not checked

- **GPU execution:**
  - the async runtime;
  - the self-waking `poll_fn` loop (it spins the executor while the device works; code reading);
  - error scopes held across `.await`;
  - the pollster wrapper.

  Whether the returned futures are `Send` was not checked either. No physical GPU and no lavapipe run.
- WGSL meaning (naga validates the syntax and types only).
- Release builds, platforms other than Linux x86-64.
- Scale: one model with 10 declarations, one root, two plans.
- Whether `pub`-but-not-API items in the shared crate should be marked or hidden.
- Execution-path evidence is out of scope here.

## 7. Deviations

1. The directory is `e1-case-e`, not `e1` (pre-registered).
2. T-neg copies `Rejected` **and** `validate` (M3 `copy` rule), because the shared `validate` returns `Rejected`.
3. The resolution check (`e1gen.py:206-210`) is not in the pre-registration. It was written after
   pre-registration, in the first version of the generator, **before** the first L-dup run [author's statement; no timestamp evidence]. It is what rejected L-dup.
4. The generator's duplicate counter excludes roots (`e1gen.py:304`). The emitted-text table in §3.2
   counts them.
5. H3 method: the pre-registration said "pass an error from `pipe_cpu` to a function typed by `pipe_gpu`'s result
   type". The check actually run puts both results in one `Vec` (`vec![on_cpu, on_gpu]`) and compares them with `==`.
6. Generator defect found by T-neg `--features blocking`:
   - the blocking wrapper copied the root signature into `mod blocking`, where a crate-local type did not resolve
     (E0425);
   - fixed with `use super::*;` in that module;
   - every run was regenerated and rechecked afterwards. The main runs were probably not affected, because they name
     `::pipe::Rejected` [inference].
7. After review:
   - the refusal of a non-`"none"` fallback and its control `M-bad-fallback` were added. A regeneration left every
     earlier output byte-identical [measured];
   - `check-run.sh` now checks the exit code of `cargo tree`. All six runs were re-run; the check, tree and naga lines
     were unchanged [measured];
   - the resolved lock was saved (`out/Cargo.lock.M-kernel`);
   - `tools/determinism.sh` was added (it produced `out/determinism.log`).
8. The check logs count lines that start with `warning`; T-neg's "warnings 2" is 1 warning plus cargo's summary line.
9. `tools/env.sh` was changed after the runs to take `CARGO_TARGET_DIR` from the caller; this should not change any
   result [inference].

## 8. Environment and disk

- `cargo check` of `wgpu` did **not** reuse the existing cached metadata, although the registry versions in the lock
  were equal to X1's. Cause unknown.
- It added 241 files (56 MB, wgpu chain rmeta and E1's crates) to the shared target directory. Free space stayed
  ≥ 378 MB (limit 150 MB).
- These files were not deleted. They are the files newer than `PREREG.md` in that directory.
- No `wgpu` rlib was built. No `lake exe cache get`, no Mathlib.
- E1's own directory is about 1 MB of sources, inputs, generated text and logs. Lean build outputs and the assembled
  workspace were deleted.

## 9. Files

- `PREREG.md`, `PREREG-SHA256.txt`.
- Inputs:
  - `export.json`, `layouts/single.json`;
  - `layouts/L/*.json`, `layouts/T-neg-copy.json`;
  - `sites/*.json`, `rules/site-crates.json`.
- Lean: `lean/` (model, X1 printer copy, dump and vector scripts).
- Tools:
  - `tools/e1gen.py`, `tools/gpu_runtime_async.rs` (new);
  - `tools/m3gen.py`, `tools/x1gen.py` (copied);
  - shell scripts (including `tools/determinism.sh`), `tools/measure.py`.
- Hand-written crates: `hand/app`, `hand/cpu_only`.
- Locks:
  - `lock/Cargo.lock` (X1's, the starting lock);
  - `out/Cargo.lock.M-kernel` (the resolved lock).
- Generated runs: `gen/<run>/` (including `reject.json` for the rejected runs).
- Outputs: `out/` (dump, reference vectors, check logs, `measure.json`, determinism log).
- Added after the review, for repository governance only: a `Cargo.lock` next to each crate (`gen/<run>/pipe*`, `hand/*`; resolved from `lock/Cargo.lock`), and the Lake library roots `lean/{Fixtures,M1,X1}.lean` with the X1 glob `X1.+`; they do not change the generated sources.
