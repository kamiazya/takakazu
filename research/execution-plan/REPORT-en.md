# X1: library structure vs. where computation executes (research record, not adoption)

Lean-core-only Lake project (Lean v4.36.0), rustc/cargo 1.97.1, Python 3.13.18, naga 30.0.2. The earlier
M3 work was copied, not modified. No Evidentc guarantee applies to any output: Rust and WGSL come from
research printers and a research generator.

## 0. Summary

- **Nothing was executed on a GPU.** wgpu 30.0.2 was not cached as rlibs (metadata only). A debug build
  added 249 MB in 15 s (ash rlib+rmeta 139 MB, naga rebuilt with other features 36 MB) and was stopped at the
  250 MB budget; its artefacts were deleted. The GPU path was checked only by `cargo check` (0 warnings),
  `naga` validation of the WGSL, and a **CPU test double of the device** that runs the generated host code.
- H1 (the plan does not change Export/Layout): holds, with a narrowed scope. A, B, B-fb and F were generated
  from the same `export.json` and `layouts/single.json` (equal sha256). The input files and the derived crate
  structure (crate set, crate dependencies, Export roots) were the same. **The root's public signature
  changes** (`&Gpu` and the `GpuError` layer; H3).
  - The pre-registration asked for the assignment of every Lean declaration to be equal. What was compared is
    the crate/module of the declarations emitted in Rust by both plans (their intersection). In B, `kernel` and
    `rot13` are absent from Rust, consistent with H5.
- H2 (meaning): A and D measured 0 mismatches on 307 cases + one 70000-element input. B, F and B-fb had
  0 mismatches **only with the mock device**. WGSL execution results are unverified.
- H3 (what the plan changes): every predicted constraint appeared in the generated code (code reading and
  type checking). Three unpredicted defects were found (§5).
- H4: **not met as a whole (cannot be judged).** The pre-registration requires each control to be detected.
  (b), (c) and (d) were detected, but **(a), "a wrong WGSL is caught by H2", was NOT RUN.** naga accepted the
  wrong WGSL.
- H5 (tree shaking by plan): as predicted, all sets equal.
- Under a constraint received after pre-registration (§1), the automatic runtime fallback implemented in
  B-fb is a **candidate to drop** (§6).

## 1. Pre-registration

- `PREREG.md` sha256 `69a7726045f38c0cd0739e52a78ff8e0eece6ebb2a6993f9c73d8adcfa9f8bf3`, time
  2026-12-18T00:17:32Z. The fixture is also hashed in `PREREG-SHA256.txt`.
- Done before it: the fixture was written and type-checked, and the elaborated terms of `normalize`, `validate`
  and `kernel` were printed once. No generator code existed.
- Post-registration notes (they do not change any verdict; they are used for interpretation only):
  1. Terminology: the word "placement" is already used elsewhere for result locations, so this record says
     "execution plan" = compute site per computation + residency per buffer + transfers and synchronisation.
     The plan's key is `realize`. The `placements` key in the M3 layout-step report is the M3 layout term for
     declaration → crate/module and is called "layout assignment" here.
  2. Policy: an unavailable capability is rejected, not silently redirected to another target. A CPU fallback
     is allowed only as an alternative realisation declared in the plan. Runtime switching is out of scope;
     the expected form is two named functions.
  3. Downstream observations: the CPU and GPU versions may be different functions (per element vs. packed
     words) related by a theorem; preconditions of GPU inputs are kept by host types; a uniform layout should
     come from one source.

## 2. Method

Inputs. Only existing concepts are used: no DSL, no new IR, no change to Evident/Evidentc.

- Model `Fixtures/Pipe.lean`:
  `normalize xs k = (xs.mapM validate).map (fun ys => ((ys.map pre).map (kernel · k)).map post)`.
  Helpers: `rot13` (used by `kernel` only) and `fold16` (used by `kernel` and `post`). Also an unused `legacy`
  and a theorem `pre_zero`.
- Export `export.json` `{"roots": ["Pipe.normalize"]}` and the layouts `layouts/single.json` and
  `layouts/shared.json` use the M3 formats.
- Execution plan (implemented format):
  `{"name": "gpu-kernel", "realize": {"Pipe.kernel": "gpu"}, "fallback": "none"}`. Unlisted declarations run
  on the CPU.
- Rules checked by the generator (a violation is rejected with exit 3 and a reason):
  - r1: a `gpu` entry must be a `map` stage of a pipeline in the Export closure, with type
    `u32 x u32^n -> u32`, whose closure prints to WGSL.
  - r2: a stage that can fail (`mapM`, result type `Except`) cannot be `gpu`.
  - r3: helpers are not assigned by the plan; they follow their callers and may be realised on both sides.
  - r4: a name outside the Export closure is rejected.
- Design: consecutive `gpu` stages form one device segment, and the generated host code calls `run_segment`
  once per segment. The real runtime (`tools/gpu_runtime.rs`) is written to do one upload, one dispatch per
  stage on ping-pong buffers, and one readback, keeping intermediates on the device. This is code reading; it was
  not executed.

Tools.

- `X1/Print.lean` extends the M3 printer:
  - Rust printing of `Except`/`ite`/`Ok`/`Err`.
  - A WGSL printer (u32 only; `let`, `ite` and structures are refused).
  - A fixed-shape pipeline reader that returns the stage list as JSON.
- `tools/x1gen.py`:
  1. Checks the plan.
  2. Builds the pipeline root's Rust template for the plan and rewrites the root's edges to what that text
     names.
  3. Runs the **unchanged M3 layout step** (closure, layout assignment, visibility).
  4. If there are GPU stages, emits `kernel.wgsl` from the WGSL closure and copies a fixed, hand-written host
     runtime (`tools/gpu_runtime.rs`) as `gpu.rs`.
  5. Adds the external dependencies to the generated `Cargo.toml`.
- Reference values come from Lean's interpreter:
  - 7 boundary arrays (`[]`, `[0]`, `[1]`, `[2^32-1]` (a validation error), mixed valid and invalid elements, …).
  - 300 xorshift samples (seed 2463534242, lengths 0..64; one array in four may fail validation).
  - One array of length 70000, compared by FNV-1a.
  - 62 of the cases expect an error.

## 3. Results

H1 holds within the reinterpreted scope (measured; generator reports compared); the root signature changes (H3).

- For A, B, B-fb and F, the following are equal: layout and export sha256, crate dependencies (`pipe: []`) and
  roots.
- The Rust-emitted declarations of B and F are a subset of A's with the same crate/module. B drops `kernel` and
  `rot13`; F drops `pre`, `kernel` and `rot13`.
- These change, as predicted: the files inside the crate (`gpu.rs`, `kernel.wgsl`), the external dependencies
  (wgpu =30.0.2, pollster =1.0.3), and the root's Rust signature. The byte identity of the input files holds by
  construction. The informative part is that no layout edit was needed and the derived crate structure stayed
  the same.

H2 results (sampled, not exhaustive, not proof):

| fixture | how it ran | result |
|---|---|---|
| A | `-D warnings` | 0 mismatches (measured) |
| D | generated `pipe_core` used by two hand-written consumer crates | 0 mismatches for both (measured) |
| B, F, B-fb | mock device: the generated `lib.rs` with only `pub mod gpu;` swapped for a test double that runs each stage through a copy of the generated CPU realisation | 0 mismatches |
| B-fb | three modes: mock device, failing mock device, no device | 0 mismatches in each |

- The mock checks host sequencing, parameter mapping and the error layers only. It does not check WGSL
  semantics.
- naga validated all generated WGSL.

H3: the constraints appeared in the generated code (code reading and type checking; GPU runtime behaviour was
not measured).

- B's API is `normalize(gpu: &Gpu, xs: &[u32], k: u32) -> Result<Result<Vec<u32>, u32>, GpuError>`.
  A's API is `normalize(xs: &[u32], k: u32) -> Result<Vec<u32>, u32>`.
- Constraints recorded:
  - A device context parameter, and new types `Gpu`, `GpuError` (and `Ran` in B-fb).
  - Two error layers. In the mock run: an injected device error gives `Err(..)`; a validation error that
    occurs before the device is used gives `Ok(Err(4294967295))`.
  - Error kinds: NoAdapter, RequestDevice, TooLarge (dispatch limit × 64, binding size / 4), UnknownStage,
    Device, DeviceLost, Map. None of them was provoked.
  - A blocking facade (pollster) over the async wgpu. This is a choice; an async API would change the user's
    types.
  - A host-side special case for the empty array (zero-size bindings are invalid).
  - A Vulkan driver is required. The dependencies exceed 250 MB in a debug build (measured, stopped); type
    checking alone added 50 MB (measured, removed).
  - The uniform is one `vec4<u32>`. The host's `[u32; 4]` and the WGSL declaration come from one generator,
    which is a minimal case of a single source for the uniform layout.

H4 negative controls: not met as a whole (cannot be judged), because (a) was not run. The mock device calls the
CPU realisation by stage name and never uses the WGSL, so it would also pass the wrong WGSL; it cannot replace (a).

- (a) Swapping operands in the WGSL kernel was NOT RUN, because nothing can execute on a GPU here. The wrong WGSL
  passed `cargo check` and **naga**, so semantic errors need execution and comparison.
- (b) `validate` as `gpu` was rejected (r2, plus r1).
- (c) `fold16` was rejected (r3) and `legacy` was rejected (r4).
- (d) A mutated reference vector was detected (1 mismatch).

H5 holds (`// lean:` markers counted).

| fixture | Rust | WGSL |
|---|---|---|
| A | fold16, kernel, normalize, post, pre, rot13, validate | none |
| B | fold16, normalize, post, pre, validate | fold16, kernel, rot13 |
| B-fb | same as A | same as B |
| F | fold16, normalize, post, validate | fold16, kernel, pre, rot13 |

- `legacy` and `pre_zero` were emitted nowhere.
- `fold16` is realised on both targets.
- A GPU plan keeps the CPU kernel only with `"fallback": "cpu"`.
- Two generator runs per plan were byte-equal.

## 4. C, E, F (expressiveness)

**C (CPU and GPU versions of the same kernel)**

- B-fb (`normalize(gpu: Option<&Gpu>, ..) -> (Result, Ran)`, which recomputes on the CPU after a GPU error)
  conflicts with the no-silent-redirect policy and is a candidate to drop.
- Alternative: `plans/design/C-two-entries.json` generates two named functions, `normalize_gpu` and
  `normalize_cpu`, and the caller chooses. The generator would need per-entry plans and several Rust functions
  from one root.
- [inference] Risk: this is not free of new concepts. `entries` makes the plan name Rust functions (API), so
  Export's responsibility leaks into the plan. This is the same shape that was rejected for E (crate names in the
  plan). The value type of `realize` also changes from a string to a list.
- **Not expressible:** a GPU realisation that is a *different* Lean function (packed words) related by a
  theorem. The plan would have to name the substitute declaration and the theorem. The relation "may be
  substituted by this theorem" is a new concept.

**E (shared model realised on the CPU in one crate and on the GPU in another)**

- The M3 layout maps each Lean prefix to one crate, so it cannot give different realisations of the same
  declaration to different crates.
- Writing crate names in the plan would leak Layout into the plan.
- This needs a layout assignment qualified by compute site, which is a new concept, pending the author's
  decision.
- As in M3, `pub`-but-not-API items are expected in the shared crate (inference).

**F (two GPU kernels without readback in between)**

- Implemented (plan `gpu-pre-kernel`). Measured with the mock device: one call of the generated host code calls
  `run_segment` once with 2 stages. The mock's counts (1 upload, 2 dispatches, 1 readback) follow from how the
  mock counts, so they are not evidence. That the real runtime keeps the intermediate on the device is code
  reading only (`run_segment` in `gpu_runtime.rs`). Not checked on a real device.
- Residency is derived from consecutive GPU stages, not written in the plan.
- **Not expressible:** keeping a buffer on the device across API calls, or sharing a buffer between roots. Both
  need a device-resident handle type in the API, which is a new concept.

## 5. Unpredicted defects and cautions

1. In B-fb, `Ran::Gpu` was reported for 62 validation-error cases that never reached the (failing) device. It
   means "the GPU path was chosen and no device error occurred", not "computed on the GPU".
2. More than 4 extra stage arguments are not checked. The uniform is one `vec4<u32>`; r1 should reject this case (unchecked).
3. With a derived (auto) WGSL layout, binding 2 disappears from stages without parameters. The generator emits
   `_ = params;` to keep it, which is a target-specific quirk.
4. In WGSL, u32 overflow in constant expressions is a shader-creation error. A model with literal-by-literal
   products would behave differently on CPU and GPU (inference, unchecked).
5. The pipeline reader accepts one fixed shape. Its JSON stage list is drifting toward a small IR (risk).

## 6. Candidates (proposals, not decisions)

- Adopt candidates:
  - Keep Export and Layout as in M3 and make the execution plan a separate input that names Lean declarations.
  - Reject by rules r1 to r4.
  - Keep realisation errors in a layer separate from the model's `Except`.
  - Derive segments and residency from consecutive GPU stages.
- Drop candidates:
  - Automatic runtime fallback.
  - Crate names in the plan.
- Pending the author's decision:
  - Layout assignment qualified by compute site (E).
  - Substitute declarations plus theorems (C, packed form).
  - Device-resident handles (F, across calls).

```mermaid
flowchart LR
  M[Lean model] --> D[dump: Rust/WGSL templates + pipeline stages]
  E[Export] --> G
  L[Layout] --> G
  P[Execution plan: compute site per declaration] --> G
  D --> G[generator: plan check r1-r4, root template per plan, then the M3 layout step]
  G --> R[Rust crate + Cargo.toml]
  G --> W[kernel.wgsl]
  RT[fixed host runtime text] --> R
```

## 7. Environment and deviations

Environment:

- Rust 1.97.1 and Lean v4.36.0.
- naga 30.0.2; wgpu =30.0.2 (std, parking_lot, vulkan, wgsl); pollster =1.0.3.
- Vulkan driver: lavapipe (llvmpipe, LLVM 20.1.2, 256 bits; Mesa 25.2.8; API 1.4.318, according to
  `vulkaninfo`). **No wgpu adapter was ever requested.**
- Cargo ran offline with `CARGO_INCREMENTAL=0` and `CARGO_PROFILE_DEV_DEBUG=0`.

Deviations:

1. There was no GPU execution. The mock-device method was added after registration.
2. B, B-fb and F were type-checked without `-D warnings`, so that cached dependency fingerprints stayed valid.
   Their logs show 0 warnings. The mock builds used `-D warnings`.
3. H4(a) was not run.
4. The post-registration notes were used for interpretation only.

Disk: all build artefacts of this experiment were deleted, and the shared target directory is back to its
starting size.

Evidence classes:

- Measured: H1 comparisons, A and D checks, mock checks, H5 sets, determinism, disk.
- All listed controls were run: three plans for rules r2 to r4 (no plan that violates r1 alone was tried).
- Sampled: 307 cases + 1 large input.
- Code reading: most of H3.
- Inference: E's `pub` leak, §5 items 2 and 4.
