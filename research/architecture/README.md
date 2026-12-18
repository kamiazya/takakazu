# Exports, library layouts and execution plans: a research architecture (draft)

Status: **research draft, not an adoption.** Nothing here changes Evident, Evidentc, required CI or the
supported target set. It collects the evidence from the research records M1–M9, X1 and fixtures C/F, and the
requirements read from two downstream projects, and states a structure that the author can accept, change or
reject. It follows the process of #604 (below): research stays on a branch and a draft pull request that is not
merged.

Questions addressed here: #759, building on #754.

## 0. How to read this document

Every claim carries one evidence level:

| label | meaning |
|---|---|
| **[proof]** | checked by the Lean kernel; for M5/M6 an abstract model only, saying nothing about the real generator |
| **[measured]** | observed in a run (one fixture or environment; not a guarantee elsewhere) |
| **[sample]** | measured on sampled inputs or a few root sets, not exhaustive |
| **[code reading]** | read in source, documentation or generated text, not executed |
| **[inference]** | argued, not checked |
| **independently reviewed** | added to claims from fixtures C and F, which were independently reviewed and re-reviewed; public record: [fixtures C/F record](https://github.com/kamiazya/takakazu/issues/759#issuecomment-7826164310) |
| **independently reviewed (X1)** | claims from X1's later run on lavapipe, independently reviewed; public record: [X1 GPU path on lavapipe record](https://github.com/kamiazya/takakazu/issues/759#issuecomment-7826244675) |
| **[observation]** | noted while building a fixture, not a measurement |

Sources: M1/M2 (declaration graph, export-rooted dead-code elimination), M3/M4 (multi-crate layouts,
incremental generation), M5/M6 (meaning preservation and checkers, abstract model), M8 (closure on a large real
Lean environment), M9 (kernel graph vs. the compiler's final IR), X1 (library structure vs. execution site),
fixtures C and F (CPU/GPU alternatives and device-resident intermediates, §11), and downstream requirements
R1–R18 read (read-only, no build) from **downstream A** and **downstream B**.

Two kinds of generated code appear and are kept apart:
- M1–M4 and X1: Rust and WGSL from **research printers**; **no Evidentc guarantee covers them.**
- Fixtures C/F: only the **per-element functions** were generated from **Evidentc `Ir.Program` through checked
  lowerings**; the WGSL entry point of k1, the bindings and the whole k2 kernel of F were hand-written
  (independently reviewed). Scope of the checked lowering: what is proven is that the lowered ASTs return the model's value; the printer's faithfulness to the AST is unchecked; that the host packing code matches the theorem's layout functions, and that rustc and GPUs follow the AST semantics, are tested only; `cpu_gpu_agree` assumes input bytes and A below 256 and i < 2^32.

**GPU execution.** X1's GPU path was first checked only by type checking, `naga` validation and a CPU test double of
the device; it has since run on lavapipe [measured, lavapipe, independently reviewed]. Fixtures C and F ran `wgpu`
on **lavapipe (software Vulkan) only**. All GPU evidence is software Vulkan and integer kernels only; no claim here
is about a physical GPU.

Related issues (titles as on GitHub):

| issue | title |
|---|---|
| [#759](https://github.com/kamiazya/takakazu/issues/759) | Investigate whether generated library exports and layouts stay independent of where each computation executes |
| [#754](https://github.com/kamiazya/takakazu/issues/754) | Investigate how to preserve exports and shared definitions across generated library layouts |
| [#320](https://github.com/kamiazya/takakazu/issues/320) | CPU and GPU realizations are compared without a shared model of transfer and synchronization costs |
| [#508](https://github.com/kamiazya/takakazu/issues/508) | Investigate incremental reactive execution across CPU and GPU with resident resources |
| [#505](https://github.com/kamiazya/takakazu/issues/505) | Investigate static compilation of reactive programs into specialized native and shader execution plans |
| [#81](https://github.com/kamiazya/takakazu/issues/81) | A model has one realization, so users cannot choose between accuracy and speed |
| [#374](https://github.com/kamiazya/takakazu/issues/374) | Target support is implicit in individual lowerings, so capabilities and backend obligations cannot be checked uniformly |
| [#552](https://github.com/kamiazya/takakazu/issues/552) | Investigate runtime resource capability validation and guarded realization selection |
| [#604](https://github.com/kamiazya/takakazu/issues/604) | Adopt a Lean-first Evident / Evidentc architecture and retire permanent experiment and generated distribution directories |
| [#689](https://github.com/kamiazya/takakazu/issues/689) | Investigate a Lean-native semantic frontend and extensible proof-backed realization without duplicating Lean operations |
| [#302](https://github.com/kamiazya/takakazu/issues/302) | Mathematical types lose their abstraction when realized as machine types, so generated APIs cannot preserve their constraints and generality |
| [#546](https://github.com/kamiazya/takakazu/issues/546) | Investigate memory-budgeted placement across file, host and device storage |
| [#245](https://github.com/kamiazya/takakazu/issues/245) | Investigate graph partitioning and distributed realization semantics |

## 1. Vocabulary

"Placement" is not used: it already names the result placement policy, `Evidentc.Report.place`, and data
location in #546 and #245.

| term | meaning |
|---|---|
| **Export** | the logical, consumer-facing request: a set of Lean declaration names plus the claims required of them. Independent of library layout and execution plan. |
| **library layout** | which crate / module / WESL package holds each emitted item. Always qualified, so it is not confused with a buffer layout or a WESL struct layout. |
| **execution plan** | per computation a **compute site** (CPU, GPU), per buffer a **residency** (host, device), and the **transfers** and **synchronization** between them. Reuses the vocabulary of #320, #505 and #508. |
| **realization** | a target implementation of one Lean declaration, as in #81. |
| **layout assignment** | the result of applying a library layout: declaration → crate/module (M3 called this `placements`). |
| **generated API record** | candidate: an Evidentc output describing the API actually emitted, including what the plan forced. Distinct from the Export (the request). A new output, so an author decision (§12). |
| **generated-file list** | candidate: the list of generated files and their hashes. Its relation to the scoped assurance manifests of #604 and the manifest of #81 is not settled (§12). |

## 2. Responsibility layers

```mermaid
flowchart TB
  subgraph EV["Evident (target-independent)"]
    D1["Lean definitions and theorems"]
    D2["requirements as existing requirement profiles / claims"]
    D3["alternative formulations = separate Lean definitions + a theorem relating them"]
  end
  subgraph IN["Consumer inputs"]
    X["Export: Lean names + required claims"]
    L["Library layout: prefix -> crate/module"]
    P["Compute site per declaration (the only plan input)"]
  end
  subgraph EC["Evidentc (candidates: derive and validate)"]
    C1["dependency closure (tree shaking)"]
    C2["visibility from Export + layout"]
    C3["plan validation: refuse, never reroute"]
    C4["residency, transfers, sync (derived; not implemented)"]
    C5["generated API record"]
    C6["generated-file list; shared host/shader struct layouts"]
  end
  subgraph BE["Backend (target-specific)"]
    B1["print Rust / WGSL, name mangling"]
    B2["WESL packaging, public marking"]
    B3["workgroup size, bindings, target visibility rules"]
  end
  subgraph RT["Runtime"]
    R1["device acquisition, buffers, upload / dispatch / readback"]
    R2["synchronization, residency handles, device error mapping"]
    R3["test double: host sequencing only, NOT WGSL correctness"]
  end
  subgraph DS["Downstream (hand-written)"]
    H1["consumer-facing types and wrappers, range checks"]
    H2["host loops (for now), buffer lifetime across calls"]
    H3["run-time CPU/GPU selection and stated fallback policy"]
    H4["test independence"]
  end
  EV --> EC
  IN --> EC
  EC --> BE
  BE --> RT
  RT --> DS
  EC -. "generated API record, generated-file list" .-> DS
```

### 2.1 Evident (target-independent)

- Lean definitions and theorems only. No new Evident core concept. [code reading: M1 §7 found everything the
  closure needs already in the Lean `Environment`]
- Requirements are the existing requirement profiles and claims.
- Alternative formulations (per element vs. packed word) are separate Lean definitions with a Lean theorem
  relating them.
  - Downstream A's documentation describes a per-pixel CPU function and a per-word GPU function linked by a theorem
    (R8) [code reading of documentation].
  - Research fixture C reproduced the same shape from Evidentc IR: a per-pixel and a per-word definition and the
    theorem `cpu_gpu_agree` [proof, depends on `bv_decide` native axioms; independently reviewed].

### 2.2 Export (logical, consumer-facing)

- A set of Lean declaration names plus the required claims. [measured: M1 §7, M3 §3 — an export request was
  expressible as Lean names; layouts B, C, D emitted the same 10 declarations and the same 5-item public API]
- Independent of library layout and execution plan. [measured: X1 H1 — plans A, B, B-fb and F used the same Export
  and layout files; the derived crate set, crate dependencies and roots were equal. Input byte equality holds by
  construction, and the comparison of layout assignments was narrowed to the intersection of the declarations both
  plans emitted]
- The Export stays a requirement. The Rust API *does* change with the plan (X1: the root gains a device parameter
  and an outer error layer [measured: type check]), so those changes are **not** written into the Export.
  Candidate: they go into a separate Evidentc output, the generated API record (§2.3 item 5). #759 asks how such
  changes are "recorded as part of the export"; a separate output is a new Evidentc output, so it is an author
  decision (§12).
- Alternatives (a CPU and a GPU entry point) are **separate Lean declarations**, all listed in the Export; no
  entry-point name exists outside Lean.
  - Fixture C used **two distinct functions related by a theorem**, not an alias [measured, independently
    reviewed].
  - An alias for the *same* function is untested. Because compute sites are per declaration, an alias
    `normalizeGpu := normalize` would share `kernel` with the CPU path; at least `kernelGpu := kernel` (with a trivial
    theorem) and a `normalizeGpu` that calls it would be needed [inference, untested]; see §12 item 4.

### 2.3 Evidentc derives (candidates)

1. **Dependency closure for tree shaking.**
   - Kernel values with the `_unsafe_rec` substitution: without it, closures drop recursion partners
     (M1 H2 [measured]; `Lean.Json.compress` misses 81 of 87 items in M9 [measured]).
   - Plus the primitives the generator's own lowering introduces (M9's generator-introduced-primitive class (X1):
     `n+1` patterns, `/` lowered to a shift, array literals) [measured for Lean's lowering; inference for another
     generator].
   - `extern` / `implemented_by`: resolved by a realization table, or refused [inference; M9 §5 condition 5].
   - Never split constants shared across declarations (M9's shared-closed-term class (X2)) [measured existence,
     4 items; consequence is inference].
   - Meaning preservation of closure-then-rename is proven only for an abstract first-order model
     (`dce_closure_preserves`, `gen_correct`) [proof, model only: M5, M6].
   - **For a non-Lean target this rule is a candidate only if** (a) it comes with a closed classification that
     refuses any unclassified node, and (b) the references in the generated code are checked mechanically to be a
     subset of the closure plus the realization table, with an unresolved reference at target compile time treated
     as a closure failure (M9 §5 item 6) [inference]. Caution for (a): M9's classification closed only after the
     post-hoc X1/X2 subclasses were added; applying "refuse unclassified" with the pre-registered classes would have
     rejected S3–S6, 4 of the 6 root sets [measured, sample]. Scale: research printers emitted closures of up to 27
     declarations (M2/M3/X1), none at real-environment scale; agreement with Evidentc's IR was checked only for 3 leaf
     functions (M1 §9) [measured]. M8 found projections, `ite`/`dite`, matchers and instances that need a structural
     lowering or a refusal [measured existence].
2. **Visibility** from Export + library layout. Rust has no crate-restricted visibility, so a non-API helper used
   across crates becomes `pub` (M3: `applyRate`, `net`) [measured]. Candidate: Evidentc distinguishes **supported
   API** from **technically accessible** items and records the difference. Meaning does not depend on visibility
   [proof, model only: M5]; `layout_preserves_any_vis` is near-trivial there, because the model gives visibility no
   meaning, and all-`pub` always passes the check (`visCheck_allPub`).
3. **Validation of an execution plan.** The only input is the compute site per Lean declaration. Refuse impossible
   plans; never reroute to another target or a weaker relation (#374, `docs/backend-lifecycle-policy.md`). X1 rules:
   - r1: a GPU entry must be a `map` stage of a pipeline in the closure, of type `u32 × u32^n → u32`, whose closure
     prints to WGSL. No standalone control for r1; more than 4 extra arguments was not checked (X1 §5 item 2)
     [code reading].
   - r2: a fallible stage (`mapM`, `Except`) cannot be on the GPU [measured: control].
   - r3: helpers are not assigned; they follow their callers and may be realized on both sides [measured: control].
   - r4: a name outside the Export closure is refused [measured: control].
   - Proposal: map these rules and refusals onto `Evidentc.Backend` capabilities and `Refusal.Kind` (#374), not a new
     capability table (#689 asks to reuse #302 / #374) [inference].
4. **Residency, transfers and synchronization: derived, checked outputs** [inference, not implemented]. X1 neither
   output nor checked them: it measured only that the generated host code calls `run_segment` once per segment, on
   the mock; the mock's transfer counts are not evidence. On lavapipe, X1's plan F later made 1 upload and 1 readback
   per call, counted from a `wgpu` API log added to a copy of the harness [measured, lavapipe, independently reviewed]; that
   counts what the fixed runtime text does, not a derived output. Fixture F kept an intermediate on the device with
   **hand-written** host code and a hand-written k2 kernel (§11).
5. **API effects the plan forces**, candidate: recorded in the generated API record, not hidden — an extra device
   handle parameter; an outer `Result` for execution failures, separate from the model's errors; new types; handle
   types for device-resident values (not expressible yet, §6 F / §10) [code reading + type checking: X1 H3].
6. **Generated-file list** with hashes. Downstream A keeps such a list by hand; downstream B only in comments (R2)
   [code reading]. M3 refused to overwrite a hand-written file [measured].
7. **Shared struct / uniform layouts** for host and shader from one source. X1 did it for one `vec4<u32>`
   [code reading]; downstream A writes the same padded struct twice by hand (R10) [code reading].

### 2.4 Backend (target-specific)

Printing Rust and WGSL; name mangling (the snake_case mapping is not injective: `fooBar` / `foo_bar`
[measured: M3 control; the checker is exact: M6 `noCollision_iff`, proof, model]); WESL packaging and `public`
marking (downstream A adds `public` with a text substitution, R3 [code reading]); workgroup sizes; bindings
(X1: an auto-derived WGSL layout drops an unused binding, so the generator keeps it alive [code reading]);
target visibility rules.

### 2.5 Runtime

Device acquisition, buffer allocation, upload / dispatch / readback, synchronization, residency handles, mapping
device errors to the outer error layer. X1's runtime was a fixed hand-written text copied into the crate
[code reading]. A **test double of the device** checks host sequencing, parameter mapping and error layers only;
it runs the CPU realization by stage name and would pass a wrong WGSL [code reading: X1 H4]. Candidate rule: it is
never cited as evidence of WGSL correctness; execution is. X1's control (a), a wrong WGSL (`Bwrong`), was later run
on lavapipe and caught: 235 mismatches, exit 1 [measured, lavapipe, independently reviewed]. External dependencies the runtime brings (wgpu,
pollster, a possible runtime crate) are an author decision (§12).

### 2.6 Downstream (hand-written)

- Consumer-facing types and wrappers; input range checks at the API (downstream A checks argument ranges and
  converts `usize` → `u32` by hand; the generated functions are total and never panic) [code reading].
- Host loops, for now (both downstreams generate only per-element functions, R7) [code reading].
- Selection of CPU or GPU lives in this layer:
  - downstream A: the library API has no GPU path; the GPU is used only by a separate comparison binary behind a
    Cargo feature, not a product path [code reading];
  - downstream B: the generated crate selects statically, with a test feature; the original hand-written code
    switches at run time and restarts its state when switching. Its GPU side was not read [code reading];
  - fixture C: hand-written run-time selection above the generated per-element functions ran —
    `Engine::new(Preference)`, and a CPU fallback when no adapter exists, tested by hiding the Vulkan ICD
    [measured, lavapipe / no-adapter, independently reviewed]. It is the only run-time selection above
    generated functions observed so far, and it lives in the hand-written layer.
- Buffer lifetime policy across calls (hand-written in both downstreams and in fixtures C/F) [code reading].
- Test independence: in downstream A, both sides of the GPU comparison take the same values precomputed on the
  CPU, so the comparison does not check those values independently [code reading; that moving the computation to
  the CPU caused this is inference].

## 3. Ways to specify the execution plan

| | (1) consumer names target and compute site | (2) consumer states requirements, compiler derives a plan | (3) explicit constraints bound a compiler choice |
|---|---|---|---|
| Evident | definitions, theorems, claims | same + requirements rich enough to choose with | same |
| Consumer input | Export, layout, compute site per declaration | Export, layout, requirements / cost goals | Export, layout, an **allowed set of compute sites** per declaration |
| Evidentc | validate; derive residency, transfers, API effects | search a plan, then the same derivation | choose within the sets, then the same derivation; forbidding a transfer is a **check on the derived outputs**, not an input |
| Backend / runtime | as for (1) | same, plus cost models per target (#320) | same |
| Downstream | chooses compute sites | trusts the derivation | sets the allowed sets |
| Existing evidence or candidate | X1 minimal form [measured, mock; then lavapipe, independently reviewed]; fixtures C/F ran named CPU and GPU realizations on lavapipe [measured, independently reviewed] | #81 proposes build-time automatic selection of a realization from requirement profiles | #81's selection restricted by the consumer |
| Risk | consumer must know the targets | needs an optimizer and a default strategy (both non-goals of #759); API can change without the consumer asking | API effects of the chosen plan must still be stated |

**Position for research now:** (1), with Evidentc validation and derived glue, structured so it can grow into
(3) (a fixed compute site is the tightest allowed set). Automatic derivation (2) and any default execution
strategy are **not decided** (author decision). A CPU alternative exists only as a **declared separate
realization**, never as automatic rerouting by Evidentc: separate Lean declarations (§2.2), consistent with #81
placing run-time switching out of scope. Fixture C ran two such realizations plus a hand-written switch
[measured, lavapipe, independently reviewed].

**R13.** Downstream B's original requirement (run-time switching with device-resident state across calls) is
**not met by the generated layer; it is handled in the hand-written layer with ownership-typed state**. Fixture C
did this with `Image::{Cpu, Gpu}` and a typed switch policy (`Readback` / `Discard`) [measured, lavapipe, independently reviewed]. Downstream B's original restarts its state when switching; its GPU side was not read
[code reading]. Whether Evidentc should ever meet R13 is an **open author decision** (§12).

```mermaid
flowchart LR
  O1["(1) named compute sites"] -->|"widen: an allowed set of sites"| O3["(3) bounded choice"]
  O3 -->|"remove the bounds (not decided)"| O2["(2) derived plan"]
  O1 -. "the same validation r1-r4 and the same derived outputs" .- O3
```

## 4. The execution plan

```mermaid
classDiagram
  class ExecutionPlan {
    name
    validated against Export closure
  }
  class ComputeSite {
    Lean declaration
    site: cpu or gpu
  }
  class Residency {
    buffer between two stages
    host or device
  }
  class Transfer {
    upload or readback
    from residency, to residency
  }
  class Sync {
    wait before host read
  }
  class Segment {
    consecutive device stages
    one upload, n dispatches, one readback
  }
  ExecutionPlan "1" *-- "many" ComputeSite : the only input
  ExecutionPlan "1" *-- "many" Residency : derived output
  ExecutionPlan "1" *-- "many" Transfer : derived output
  ExecutionPlan "1" *-- "many" Sync : derived output
  Segment o-- ComputeSite
  Segment ..> Transfer : implies
```

- Candidate: **the only input is the compute site per declaration.** Residency, transfers and synchronization are
  derived by Evidentc and reported as checked outputs [inference, not implemented]. Keeping the input this small
  lowers the risk of the plan drifting into a new IR [inference].
- In X1 only the compute sites were written (`{"realize": {"Pipe.kernel": "gpu"}}`); unlisted declarations run on
  the CPU. Consecutive GPU stages became one segment: measured first as one `run_segment` call per segment on the
  mock, then on lavapipe as 1 upload and 1 readback per call for plan F, from a `wgpu` API log [measured, lavapipe,
  independently reviewed].
- The segment shape was also measured in fixture F with hand-written host code and a hand-written k2 kernel:
  keeping the intermediate on the device took 1 upload and 1 readback, the round trip 2 and 2 (uniform writes
  2 × 16 B). These are host-side counts of the actual `wgpu` calls
  on a device (software Vulkan) [measured, lavapipe, independently reviewed].
- Candidate: the plan names Lean declarations only, never a crate, file or Rust function (crate names in the plan
  are a drop candidate, §10) [inference from X1 design E].
- Candidate: the plan stays a list of sites over Lean names. X1's pipeline reader already returns a JSON stage
  list and is drifting toward a small IR [code reading: X1 §5 item 5]; the author has forbidden a new IR or DSL.

## 5. Worked example: fixture B

Fixture B was first checked only with the mock; its GPU path has since run on lavapipe [measured, lavapipe, independently
reviewed]. Fixtures C/F (§11) are separate fixtures and do not stand in for B.

Lean model (no target, crate, buffer or device appears in it):

```lean
def normalize (xs : Array (BitVec 32)) (k : BitVec 32) : Except (BitVec 32) (Array (BitVec 32)) :=
  (xs.mapM validate).map fun ys => ((ys.map pre).map fun x => kernel x k).map post
-- kernel uses rot13 and fold16; post uses fold16; legacy is unused; theorem pre_zero : pre 0 = 0
```

Same inputs for both plans: Export `{"roots": ["Pipe.normalize"]}`; library layout "prefix `Pipe` → crate
`pipe`" (byte-identical files).

### 5.1 Logical dependency graph vs. physical execution graph

```mermaid
flowchart LR
  subgraph LOG["Logical: export-rooted closure (same for every plan)"]
    n[normalize] --> v[validate]
    n --> p[pre]
    n --> k[kernel]
    n --> q[post]
    k --> r[rot13]
    k --> f[fold16]
    q --> f
    lg[legacy]:::out
    th[pre_zero theorem]:::out -. proof edge .-> p
  end
  classDef out stroke-dasharray: 4 4
```

```mermaid
flowchart LR
  subgraph CPU1["CPU"]
    a1["validate (may fail: model error)"] --> a2[pre]
  end
  a2 -->|"upload: host -> device"| g1
  subgraph GPU["GPU segment"]
    g1["dispatch kernel (rot13, fold16 inlined in WGSL)"]
  end
  g1 -->|"readback + wait (sync)"| c1
  subgraph CPU2["CPU"]
    c1["post (fold16 realized again in Rust)"]
  end
  g1 -. "device error: outer error layer" .-> E[GpuError]
```

- Logical edges follow Lean references; physical edges follow data movement. `fold16` is one logical node but two
  realizations (WGSL inside the kernel, Rust inside `post`) [measured: X1 H5]. `legacy` and `pre_zero` are emitted
  nowhere [measured].
- Within one library no physical edge crosses a library boundary here. If the GPU stage lived in another library,
  the buffer between `pre` and `kernel` would cross it. Who writes its owner is open: no input for it exists today,
  so the consumer would have to state it in a new form, or Evidentc would derive it by a rule not yet proposed
  (§6 E, §12) [inference].

### 5.2 Plan A (`cpu`) vs. plan B (`gpu-kernel`)

| | Plan A `{"realize": {}}` | Plan B `{"realize": {"Pipe.kernel": "gpu"}}` | evidence |
|---|---|---|---|
| Export, layout files | same | same | [measured; equal by construction] |
| crate set, crate dependencies, roots | `pipe`, none, `normalize` | same | [measured] |
| Rust items | fold16, kernel, normalize, post, pre, rot13, validate | fold16, normalize, post, pre, validate | [measured] |
| WGSL items | none | fold16, kernel, rot13 | [measured] |
| extra files | none | `gpu.rs` (fixed runtime text), `kernel.wgsl` | [measured] |
| external dependencies | none | wgpu, pollster (blocking facade; a new dependency) | [measured] |
| root signature | `normalize(xs: &[u32], k: u32) -> Result<Vec<u32>, u32>` | `normalize(gpu: &Gpu, xs: &[u32], k: u32) -> Result<Result<Vec<u32>, u32>, GpuError>` | [measured: type check] |
| new public types | none | `Gpu`, `GpuError` | [code reading] |
| error layers | model error only | outer: device (NoAdapter, RequestDevice, TooLarge, UnknownStage, Device, DeviceLost, Map); inner: model | [code reading]; injected device error → `Err`, validation error → `Ok(Err(..))` [measured, mock] |
| special cases | none | empty array handled on the host (zero-size bindings are invalid) | [code reading] |
| meaning vs. Lean | 0 mismatches, 307 cases (62 of them expected errors) + one 70,000-element input | 0 mismatches with the mock device; on lavapipe 0 mismatches on the same inputs and no `GpuError` (also B-fb and F); the wrong-WGSL control `Bwrong` gave 235 mismatches | [sample]; lavapipe [measured, independently reviewed]; no physical GPU |
| resource requirement | none | a Vulkan driver [code reading]; the dependency debug build was stopped at 249 MB against a 250 MB budget [measured] | |

The plan changed **the API, not the Export**. That is why, as a candidate, the API effects go into the generated
API record: a consumer who switches plans must see that `normalize` now takes a device and returns two error layers.

Plan F (`{"Pipe.pre": "gpu", "Pipe.kernel": "gpu"}`) makes one segment of two stages: Rust keeps `fold16`,
`normalize`, `post`, `validate`; WGSL holds `fold16`, `kernel`, `pre`, `rot13` [measured]. X1's mock counts
(1 upload, 2 dispatches, 1 readback) follow from how the mock counts and are **not evidence**. On lavapipe, plan F
made, per call, 1 data upload (`mapped_at_creation`) and 2 uniform buffers of 16 B, 2 dispatches, 1 copy and 1 read
map, and **no read of the intermediate**, from wgpu-core's API log added to a copy of the harness. Over the whole check:
237 uploads, 474 dispatches and 237 maps, and the runtime's own counters agree. The generated files were unchanged;
deviation: the logging copy was built with `--offline` instead of `--locked` [measured, lavapipe, independently
reviewed]. From source reading: the staging lines map to 1 data buffer and 2 uniform buffers, and the log order is not
the execution order. Not checked: each harness ran once (the reviewer re-ran two of them); release builds. Fixture F's counts agree: 1 and 1 resident, 2 and 2 round
trip [measured, independently reviewed].

## 6. Use cases A–F

| case | description | status | evidence |
|---|---|---|---|
| A | single all-CPU library | **expressible now** | [measured] 0 mismatches; [proof, model only] DCE + layout |
| B | one library: CPU → GPU → CPU | **expressible now** (compute site per declaration; API effects in generated code) | host glue [measured, mock]; lavapipe: 0 mismatches, wrong-WGSL control caught [measured, lavapipe, independently reviewed]; no physical GPU |
| C | CPU and GPU alternatives for one computation | **expressible with two Lean definitions plus a theorem**, both exported. The correspondence of the two data partitions as views of the same bytes lies **outside the IR** (a candidate gap) [observation]. Selection is hand-written downstream. A plan substituting one definition for the other would need a new concept | fixture C [measured, lavapipe, independently reviewed] |
| D | several libraries use a shared library's computation | **expressible now** | [measured] X1 D (two hand-written consumers), M3 layout B (shared type identity compiled) |
| E | shared model realized on CPU in one library and on GPU in another | **needs a new concept** (layout assignment qualified by compute site; an owner for the crossing buffer) | **not tested** (design only) |
| F | GPU-resident intermediates between kernels | within one call: **device residency across stages achieved with hand-written host code**; Evidentc derivation not implemented. Across calls or shared between roots: **needs a new concept** (device-resident handle types) | fixture F [measured, lavapipe, independently reviewed]; X1 plan F 1 upload / 1 readback per call [measured, lavapipe, independently reviewed] |

## 7. Downstream requirements (anonymised summary of R1–R18)

All [code reading] of the downstream projects; inferences are marked.

| # | requirement | relevance |
|---|---|---|
| R1 | emit the same model as Rust and WESL/WGSL with the same names | target is an attribute of the model; library layout is a separate axis [inference] |
| R2 | machine-readable list of generated vs. hand-written files, with hashes | generated-file list |
| R3 | today a hand-written assembly step concatenates modules, adds WESL `public`, re-attaches hand-written tests | layout and visibility as generator input, not post-processing |
| R4 | ship WESL parts as a package that consumer shaders `import` | backend packaging |
| R5 | generated `pub` is for sharing inside a workspace, not a stable API; downstream A keeps unused generated items `pub` | supported API vs. technically accessible |
| R6 | keep preconditions in host types (a host type that excludes invalid values), annotate them in WGSL | host-side constructor as a third output [inference] |
| R7 | generate per-element pure functions; loops, buffers and dispatch stay hand-written | current generation boundary |
| R8 | CPU per pixel, GPU per packed word, linked by a theorem | §8 item 8; fixture C |
| R9 | compute some values once on the host and pass them as uniforms | the CPU/GPU split of preprocessing is consumer-chosen |
| R10 | uniform struct layout (16-byte padding) must match on host and shader | shared layouts from one source |
| R11 | the WESL package type leaks a pinned external crate version into the API | feature-gate it [inference] |
| R12 | GPU dependencies behind a feature, not in the library | X1 build stopped at 249 MB |
| R13 | keep state on the GPU; choose CPU or GPU at run time (downstream B's original) | not met by the generated layer; handled in the hand-written layer with ownership-typed state (fixture C); open author decision |
| R14 | GPU wants one invocation per cell over a storage buffer; generated code loops over the whole grid in one invocation | per-target data partitioning |
| R15 | run-time coefficients (scalar arguments, uniforms), not only literals | reuse of a library across configurations |
| R16 | multi-value results (vectors, matrices) or a host type assembling them | a hand-written assembly layer is otherwise required |
| R17 | calls across library parts (`import` / `use`), not splicing copies | shared libraries otherwise duplicate code |
| R18 | bit-exact claims for integer results, tolerance claims for float results, stated per target | claims per realization in the record |

Conflicts between the two downstreams: no GPU path in the library vs. run-time switching in original code; no device
state vs. device-resident state; different functions per target vs. one function printed twice; bit-exact vs.
tolerance claims.

## 8. Counterexamples and risks

1. **`pub` leak.** In a multi-crate layout, non-API helpers used across crates must be `pub` in Rust (M3)
   [measured]. Visibility cannot express "supported API"; it has to be recorded separately.
2. **Recursion and `csimp` misses.** Kernel values have no recursion edges; without `_unsafe_rec` the closure
   drops `oddS` (M1) [measured] and 81 of 87 items for one real root (M9) [measured]. `@[csimp]` replacements are
   absent from kernel closures (M8: every root set) [measured]; for another target they matter only if the
   generator realizes the replacement instead of the source [inference].
3. **Generator-introduced primitives and shared constants.** Lowering adds primitives that no Lean term names
   (M9's generator-introduced-primitive class, 5 items, all `extern`) [measured]; closed terms are shared across
   declarations (M9's shared-closed-term class) [measured]. A closure from Lean graphs alone is not the dependency
   set of the emitted code.
4. **Validation is not semantics.** `naga` accepted a WGSL kernel with swapped operands [measured: X1]. A fake
   device runs the CPU realization by stage name and cannot catch it [code reading: X1 H4]. Execution is what
   catches it: X1's control (a), first run on lavapipe, gave 235 mismatches and exit 1 for the wrong WGSL `Bwrong`
   [measured, lavapipe, independently reviewed]. The 2 passing cases are those where every element equals `k`, so the
   operand swap is invisible there (identified from the counts). Fixture C's negative controls were lane reversal and off-by-one, refuted in
   Lean and caught by the Rust exhaustive check; the Rust lane-reversal mutant differs from the Lean mutant, and the
   3 lanes not under test are not varied [measured, independently reviewed]. A wrong WGSL was not run in C.
5. **Automatic fallback: two different things.**
   - X1's B-fb was a declared `"fallback": "cpu"` **in the generated code**, recomputing on the CPU after a device
     error. Measured on the mock: it reported `Ran::Gpu` for 62 inputs that never reached the device. That it conflicts with
     policy is a judgement [inference: #374 "no implicit fallback or weaker profile"; #81 places run-time switching
     out of scope]. On lavapipe (independently reviewed), B-fb with a device reported `Gpu` for all 308 calls,
     although 71 of them (62 validation errors and 9 empty inputs) returned on the host before reaching the device;
     without a device it reported `CpuNoDevice` everywhere, with 0 mismatches. `Gpu` means "GPU path chosen, no device
     error", not "computed on the device" — a reporting-semantics caveat.
   - Fixture C's CPU fallback when no adapter exists is a **stated policy in downstream hand-written code**, with a
     reason reported. Evidentc did not reroute anything, so it does not conflict with #374 [measured, no-adapter run,
     independently reviewed; the policy reading is inference].
   - #759 asks under which stated conditions a CPU substitute is allowed: a requirement both meet, a stated numeric
     relation, or #552 guards (§12 item 5).
6. **Plan JSON drifting into a new IR.** X1's pipeline reader returns a stage list as JSON, accepts one fixed
   shape and grows toward an IR [code reading]. The author forbade a new IR or DSL.
7. **Export leaking into the plan.** X1 design C (`entries` naming `normalize_gpu`, `normalize_cpu`) makes the plan
   name Rust functions, which is Export's job [inference]; design E (crate names in the plan) leaks layout.
8. **Per-target data partitioning differs.** Downstream A's CPU function is per pixel and its GPU function per
   packed word (R8); downstream B's generated grid step is unusable on the GPU in its CPU shape (R14) [code
   reading]. Fixture C reproduced the pattern: two definitions, one theorem, and a byte-view correspondence that the
   IR cannot state [measured, independently reviewed; the last point is an observation]. "The same function printed twice" is false in general.
9. **GPU evidence.** X1 and fixtures C/F ran on lavapipe (software Vulkan) only; timing there says
   nothing about a physical GPU. All runs are integer kernels.
10. **The frontend gap.** The existing model frontend rejects calls of other functions on variables (code reading
    + acceptance run in M1, in the context of #689); library generation with calls between declarations went through
    research printers only, outside Evidentc's lowering theorems.
11. **Incremental artifacts.** A structure's own fingerprint does not change when a field is added; a failed build
    left a stale rlib (M4) [measured].
12. **Floating point.** WGSL constant-expression overflow is a shader-creation error [inference, X1 §5]; float
    re-association differs across targets (downstream B) [code reading].
13. **Proofs outside the kernel.** Fixture C's `cpu_gpu_agree` [proof, depends on `bv_decide` native axioms] does
    not close in the kernel alone.

## 9. Adoption candidates (proposals, not decisions)

| candidate | evidence |
|---|---|
| Export = Lean declaration names + required claims; no new Evident concept | [measured] M1, M3; [code reading] M1 §7 |
| Library layout file states only prefix → crate/module; Evidentc derives crate dependencies, cycles, collisions, file ownership | [measured, exhaustive within one fixture] M3; collision checker exact [proof, model] M6 |
| Closure = kernel values + mandatory `_unsafe_rec` substitution; `extern` / `implemented_by` via a realization table or refusal; shared constants never split | substitution [measured] M1, M8, M9; the rest [inference] |
| Closure-then-layout preserves meaning when the renaming is injective on the closure | [proof, model only] M5, M6 |
| Visibility derived; supported API separated from technically accessible | [measured] M3 |
| Plan input = compute site per Lean declaration only; Evidentc never reroutes | X1 [measured]; policy #374 |
| Refusal rules r2–r4 | [measured: controls] X1 |
| Execution failures in an outer error layer separate from model errors | [code reading + mock] X1; no `GpuError` on lavapipe [measured, independently reviewed] |
| Alternatives as separate Lean definitions plus a theorem, both exported | fixture C [proof with native axioms; measured, lavapipe; independently reviewed] |
| One device segment for consecutive GPU stages (1 upload, 1 readback) | fixture F, hand-written host code [measured, lavapipe, independently reviewed]; derivation by Evidentc [inference] |
| Run-time selection, stated fallback policy and device-buffer lifetime stay in hand-written downstream code above generated functions | fixtures C/F [measured, lavapipe / no-adapter, independently reviewed] (until §12 items 5 and 7 are decided) |
| One source for host and shader struct / uniform layouts (if the author accepts the output, §12) | [code reading] X1, R10 |
| Conservative incremental key including constructor types; remove artifacts of failed builds | [measured] M4 |

## 10. Deferred candidates

| candidate | why deferred | evidence |
|---|---|---|
| automatic plan derivation (2) (including #81's build-time selection from profiles); any default execution strategy | author decision; non-goal of #759 | none |
| automatic fallback in generated code (X1 B-fb) | policy conflict; distinct from a stated downstream policy (§8 item 5) | [inference]; 62 misreports [measured, mock] |
| crate or Rust function names inside the plan | Export / layout leak | [inference] X1 C, E |
| layout assignment qualified by compute site (case E) | new concept | not tested |
| a construct for "the same bytes viewed with different partitions" in the IR | candidate gap; new concept | fixture C [observation, independently reviewed] |
| a plan substituting a different Lean function via a theorem | new concept; exporting both suffices | fixture C |
| alternatives as aliases of the same function | untested; needs per-declaration GPU copies | [inference] |
| derivation of residency, transfers and sync as checked outputs | not implemented | [inference] |
| r1 as specified (type condition, extra-argument bound) | no standalone control; > 4 arguments unchecked | [code reading] X1 |
| closure rule for non-Lean targets (only with a closed classification and the reference subset check) | classification closed only post hoc | [measured, sample] M9 |
| device-resident handle types across calls in generated code; buffers shared between roots | new concept | not tested in Evidentc |
| async API instead of the blocking facade | changes consumer types | [code reading] X1 |
| host loops and storage-buffer per-element lowering (R7, R14) | outside the current generation boundary | [code reading] |
| run-time coefficients, multi-value results, cross-module calls (R15–R17) | frontend and backend work first | [code reading] |
| WESL package output with `public` marking and feature-gated GPU dependencies (R3, R4, R11, R12) | backend work, after the above | [code reading] |
| generated API record, generated-file list, shared layout outputs | new Evidentc outputs; author decision | [code reading] X1, R2, R10 |
| single-import incremental path | incremental was 2x slower than full because of a double import | [measured] M4; fix is [inference] |

## 11. Fixtures C and F: record

Every item below is **independently reviewed** (reviewed and re-reviewed; public record:
[fixtures C/F record](https://github.com/kamiazya/takakazu/issues/759#issuecomment-7826164310)). Both fixtures ran on lavapipe (software Vulkan) only.

**C, CPU and GPU alternatives with different data partitions.**
- The per-element functions of a per-pixel version (CPU) and a `u32`-word version (GPU) were generated from
  Evidentc `Ir.Program` through checked lowerings. The WGSL entry point of k1 and the bindings were hand-written.
  Scope of the checked lowering: what is proven is that the lowered ASTs return the model's value; the printer's faithfulness to the AST is unchecked; that the host packing code matches the theorem's layout functions, and that rustc and GPUs follow the AST semantics, are tested only; `cpu_gpu_agree` assumes input bytes and A below 256 and i < 2^32.
- The correspondence between the two partitions is the Lean theorem `cpu_gpu_agree` [proof, depends on `bv_decide`
  native axioms]; the proof does not close in the kernel alone.
- Rust exhaustive check over the slice A × byte value × lane over 51 word indices: 13,369,344 cases, 0 mismatches,
  against an independent re-implementation of the spec [measured, exhaustive over that slice, one seed].
- On lavapipe, 42 images matched the CPU byte for byte; the CPU paths were also run on 220 random images [measured].
- Negative controls (reversed lanes, off by one) were refuted in Lean and caught by the Rust exhaustive check
  [measured]. The Rust lane-reversal mutant differs from the Lean mutant; the 3 lanes not under test are not varied.
  A wrong WGSL was not executed on the device.
- The byte-view correspondence had to be stated **outside the IR**: Evidentc has no construct for "the same bytes
  viewed with different partitions" [observation].
- Run-time selection was hand-written above the generated per-element functions: `Engine::new(Preference::GpuIfAvailable)`, a build-time feature `gpu`, a CPU fallback with a reason when no adapter is found (tested by
  hiding the Vulkan ICD), ownership-typed `Image::{Cpu, Gpu}`, and a typed switch policy (`Readback` / `Discard`)
  [measured, lavapipe / no-adapter].

**F, GPU-resident intermediates.**
- The whole k2 kernel was hand-written.
- The resident intermediate needed 1 upload and 1 readback; the round trip needed 2 and 2 (host-side counts of the
  actual `wgpu` calls); uniform writes were 2 × 16 B [measured].
- Outputs were equal at 14 sizes [measured].
- Overwriting the intermediate broke equality (control) [measured].
- Timing on lavapipe says nothing about a physical GPU.

**What this does not decide.**
- Whether Evidentc should derive residency, transfers and sync (F's residency is hand-written host code).
- Device-resident values across calls in generated code, case E, and a byte-view construct in the IR.
- A wrong-WGSL control in C/F (X1's control (a) ran on lavapipe, independently reviewed).
- Anything about a physical GPU.

## 12. Open author decisions

1. Which specification method to commit to: (1) now, (3) later, or (2) (including #81's build-time selection from
   requirement profiles); whether any default execution strategy exists.
2. Whether the compute-site list becomes an input file of Evidentc, and the limit that keeps it from becoming an IR.
3. Whether and where to meet downstream B's original requirement R13 (run-time switching with device-resident
   state across calls). The generated layer does not meet it; fixture C handled it in the hand-written layer.
4. Alternatives as Lean declarations: compute sites are per declaration, so a GPU alias needs its own `kernelGpu`
   and a `normalizeGpu` that calls it. Does such a `normalizeGpu` still have the pipeline shape r1 accepts, and is
   restating the pipeline acceptable? (Fixture C avoided this by using two distinct functions.)
5. Whether a **declared, guarded substitution with the same claim** (for example integer bit equality, under #552
   guards) is allowed, as #759 asks, or only separately named alternatives; and whether a stated fallback policy
   belongs only in downstream code (fixture C) or may be declared to Evidentc.
6. Whether to add a layout assignment qualified by compute site, and who writes the owner of a buffer that crosses
   a library boundary (case E).
7. Whether device-resident handles and buffer lifetime across calls belong to Evidentc, the runtime, or stay
   downstream (fixtures C/F keep them downstream).
8. Whether to add the generated API record as a new Evidentc output (#759 asks how API changes are recorded "as
   part of the export").
9. Whether to add the generated-file list and the shared struct layout outputs; whether the list extends the scoped
   assurance manifests of #604 or the manifest of #81, or is separate. (Run-time selection is not on this list: it
   ran in hand-written code in fixture C.)
10. External dependencies of generated code: wgpu, pollster (the blocking facade is a new dependency; #689), a
    runtime crate (#759 forbids a mandatory runtime). Blocking vs. async API. Evidence for these from C/F is
    software-Vulkan-only.
11. Whether r1–r4 and their refusals are expressed as `Evidentc.Backend` capabilities and `Refusal.Kind` (#374;
    #689 asks to reuse #302 / #374).
12. How "supported API" is marked in Rust (record only, naming, `#[doc(hidden)]`); none was tested.
13. Whether a construct for "the same bytes viewed with different partitions" is wanted, or the correspondence stays
    outside the IR (fixture C).
14. Whether GPU claims require execution on a physical GPU, or a software driver suffices for integer kernels.

## 13. Threats to validity

- Fixtures are small; one author wrote the fixtures and the expectations.
- M1–M4 and X1 code came from research printers, which are unproven. In fixtures C/F only the per-element functions
  came from Evidentc IR through checked lowerings (entry points, bindings and F's k2 kernel were hand-written); C's
  correspondence theorem depends on native axioms. Scope of the checked lowering: what is proven is that the lowered ASTs return the model's value; the printer's faithfulness to the AST is unchecked; that the host packing code matches the theorem's layout functions, and that rustc and GPUs follow the AST semantics, are tested only; `cpu_gpu_agree` assumes input bytes and A below 256 and i < 2^32.
- Proofs in M5/M6 cover an abstract first-order model over `Nat`, not the generator or Rust/WGSL semantics (M5 §4).
- One Lean version; non-`module` files only; single runs on a shared machine for timing.
- Downstream requirements come from reading code at fixed commits, without building or running.
- Fixtures C/F and X1's lavapipe run were independently reviewed. All GPU runs used software Vulkan and integer
  kernels only.

## Reviewer notes

The reviewer notes of the earlier draft and the findings of the independent review were incorporated into the body.
