# F4: dependencies and tree shaking under several realizations

Research only; nothing here is adopted. This report covers pre-registration `PREREG.md` §1 F4
(H4.1, H4.2 with T1–T5 and their negative controls), §2 and §4. The pre-registration was checked
at the start of both runs: sha256 `686acdc9…0d50981` matches `PREREG-SHA256.txt`.

- **Base.** evidentc of `kamiazya/takakazu` main `6b164d73e5a49c77f670fe5cf2b77b9c71417a17`,
  required by local path, read-only.
  - `lake-manifest.json` records it as a path dependency, without a revision. This line is the
    record of the revision.
  - An independent reproduction checked the git blob IDs of all 126 copied files against this
    commit.
  Its build-directory snapshot hash `54fb49a8…` was the same before and after each run (the
  same value F2 recorded).
- **Toolchain.** Lean v4.36.0 with Lean core, evidentc and evident only; no Mathlib.
  cargo/rustc 1.97.1 (`cargo +1.97.1 check`), naga 30.0.2.
- **Reused tools.** These were reused unchanged:
  - The M9 tools from takakazu #761 (`b8e04b2`, `research/tree-shaking-ir/tools`), copied
    byte-identically into `vendor/m9/`.
  - The M8 kernel-graph extractor binary of #754 (`m8-extract-dyn`, run in place). Its
    sources are copied into `vendor/m8/` for reference.
  - F2's `Base.lean` and `Registry.lean`, copied byte-identically into `F2/`.

  The sha256 sums are in `out/vendor-sha256.txt`.

Evidence labels:
- **[proof]**: a Lean theorem; axioms are in §7.
- **[kernel-decided]**: closed by `decide` or `rfl`.
- **[pinned]**: an elaborator or registry message fixed by `#guard_msgs`.
- **[measured]**: an output of `tools/run.sh`, saved in `out/`. It covers this fixture and these
  inputs only.
- **[code reading]**.
- **[inference]**.

## 0. The fixture

The fixture is in `F4/`, 430 lines.

| Piece | Declarations |
|---|---|
| Shared types and definitions | `Shared.word` and `Shared.within` (definitions); `Shared.Px` (a one-field structure); `Shared.mulDiv` with the runtime replacement `@[csimp] mulDiv_eq_impl : @mulDiv = @mulDivImpl` (`mulDivImpl` is `@[noinline]`) |
| One model with its proofs | `Model.scale x = 7x/10`; `scale_within`, `scale_mono` |
| Proof-only dependencies | the lemma `Model.le_scale_bound`; the definition `Model.bound`, which occurs only in statements |
| CPU realization | `Cpu.cpuScaleFn : Px → Px` (calls `mulDiv`); `Cpu.cpu : F2.Realization`; `cpu_rel : RealizesR scale cpu 0`; `cpu_sound` |
| GPU realization with a WGSL-only helper | `Gpu.mulHi`: the high word of the product, whose only target entry is WGSL (`mul_hi` with 16-bit limbs); `Gpu.gpuK`; `Gpu.gpuScaleFn`; `gpu_rel : RealizesR scale gpu 1`; `gpu_sound` |
| Needs and compatibility | `needExact` (only `cpu` is compatible) and `needApprox` (only `gpu`); `cpu_compat_exact`, `gpu_compat_approx` |
| Selection (F2 R + E + P) | `Reg.lean`: `@[f2_realizes]` and `@[f2_compat]`; one `@[f2_plan]` per (model, need), each pinned |
| Two Exports | `Exports.exportCpu`: device `rust`. `Exports.exportGpu`: device `wgsl`, plus the target-only items `wgsl:entry` and `rust:host_pack`. An Export names the model, the need and the claims. It never names a realization |
| Controls | `Controls/Defs.lean`: the realizations `cpuGpuLeak` (T2), `cpuProofLeak` (T3) and `cpuProofLeakIr` (T3, post hoc). `Exports.ctlExportLeak` (H4.1) claims `cpu_rel` |
| Target table | `tools/targets.json`: hand-written Rust and WGSL snippets per Lean constant or target-only item, each with the keys it requires |

The fixture modules import no `Lean`; only `Reg.lean` does, through F2's registry. This keeps the
kernel and IR extraction at 680 modules (Init plus the fixture), not about 2,400.

### Pipeline (`tools/run.sh`)

1. A clean build.
2. Selection: `tools/lean/Select.lean` reads `F2.R.planFor` and `F2.R.plans` for each Export.
   The runtime roots of the selected realization are the fixture definitions in its `impl` field
   after `whnf`.
3. The kernel graph, from the M8 extractor, filtered to the `F4.*` modules.
4. The compiler IR, from M9's `IRDump.lean`.
5. M9's `compare.py` and `extra.py`.
6. `tools/f4.py`:
   - the stage classification;
   - artefacts assembled from the closure and the target table;
   - the Rust layout, emitted as a cargo workspace plus `gpu.wgsl`;
   - T1–T5 and their controls.
7. The `mul_hi` formula test, `#print axioms`, and a disk check.

**Two clean runs were byte-identical** [measured]. The files compared are `selection.jsonl`,
`kernel/F4.jsonl`, `olean.sha256`, `ir.jsonl.gz` (sha256 `d3df20dd…`), `m9-compare.json`,
`f4-report.json`, `axioms.txt` and every PASS/FAIL line (`out/run1/`, `out/run1.log`,
`out/run2.log`).

After the review revision there was a third clean run, `out/run3.log`.
- `selection.jsonl`, `kernel/F4.jsonl`, `olean.sha256`, `m9-compare.json` and `axioms.txt` are
  identical to run 1.
- The pre-registered, H4.1 and post-hoc PASS/FAIL lines are unchanged.
- `f4-report.json` changed, as intended: it has new fields and records.

## 1. Verdicts (refuted first)

> **Review revision (after the independent review, verdict "accept after fixes").** Four changes
> were made, each marked REVIEW below:
> - M1: the roots before selection; a new class of need-derived definitions; T3 under both root
>   choices.
> - M2: "by construction" marks.
> - M3: the target table as an oracle, and a `requires` check.
> - Minor: wording, separate counts, a provenance path, M8 verified.
>
> The pre-registered verdicts were re-derived (§1.0). Neither changed. Their basis is narrower
> than first stated.

### 1.0 Re-derivation after the review (REVIEW)

- **H4.2: still refuted as worded.** The reason is the same: one pre-registered control was not
  caught.
  - The counts are now kept apart. The pre-registered H4.2 set: **10 of 10 checks** passed and
    **16 of 17 controls** were caught.
  - H4.1, the post-hoc control and the review additions are counted separately (§1.3).
  - What changed is the basis, not the outcome. Several checks and controls cannot fail on this
    pipeline (§1.1, column "Basis"). "Every T1–T5 property held" is therefore weaker than it
    read:
    - For T1, only the IR part could have failed.
    - For T3, only the proof-only part could have failed.
    - For T4, nothing could: the real case is by construction (re-review). Only its control
      exercises the duplicate counter.
    - For T5, only the target-compiler and IR parts could have failed.
- **T3 under the second root choice (M1).**
  - **Pass** with the proof-only rule as stated in §2 ("reachable only through theorems").
  - **Fail** with the first implementation's rule. That rule was "not in the model's math
    closure". It equals the stated rule only when the model is the only non-theorem root.
  - The pre-registered T3 records use root choice A. Under A the two rules coincide, so those
    records are unchanged. The T3 property is not refuted.
  - The first rule was an implementation error. Under root choice B it would have produced a
    false T3 failure (`word` misclassified as proof-only).
- **H4.1: still not refuted by its falsifier.** Caveat 2 was revised (§1.2): `word` is visible
  before selection once the need is a root.

### 1.1 H4.2 (tree shaking): refuted as worded, by one pre-registered control that was not caught [measured]

The pre-registered falsifier is "any of T1–T5 fails **or its control is not caught**". One
control was not caught:

- **T3 control `ctl-proof-leak`, Lean-IR view: not caught.**
  - The runtime function `proofLeakFn` uses the proof-only definition `Model.bound`
    (`… + (bound - 9)`).
  - The target-view runtime set (kernel graph G_ur, the input to the Rust/WGSL generator)
    contains `bound`. The check caught it there.
  - Lean's compiler folded the constant, so the IR closure (M9 G_ir) of `proofLeakFn` contains
    no `bound` (M9 class E-INLINED). The IR-view check therefore found nothing.
  - [inference] In that view the control is not a leak. Lean-compiled code does not depend on
    `bound`. The control failed as a control, not the property.
  - The result is kept as a FAIL in `out/f4.log`. Read strictly ("caught in every view"),
    H4.2 is refuted. Read as "caught in the view where it is a dependency", it is not.
- **Post hoc** (§4): the control `ctl-proof-leak-ir` uses `Controls.slack`, a recursive
  proof-only definition that the compiler does not inline. It was caught in both views.

**Roots before selection (REVIEW, M1).** The pre-registered records use **root choice A**: the
model plus the claims. **The Export's named `need` is left out.** This was a choice of mine. It
was not stated in the first version of this report.

**Root choice B** is the model, the need and the claims. Under B:
- The need's runtime and type closure brings in `Needs.need`, the need constant, `Shared.within`
  and **`Shared.word`**. These form a separate class: **need-derived definitions**.
- With the proof-only rule as stated (not reachable from any non-theorem root through runtime
  or type edges), the proof-only set is `{Model.bound}`.

T3 under both choices:

| T3 | A, rule as stated (= first implementation) | B, rule as stated | B, first implementation's rule |
|---|---|---|---|
| Proof-only set | `{bound, within}` | `{bound}` (`within` and `word` are need-derived) | `{bound, word, within, need, need constant}` |
| `cpu-only` | pass | pass | **fail** (`word` in the target view) |
| `gpu` | pass | pass | **fail** (`word` in the target view) |
| Control `ctl-proof-leak`, target / IR view | caught / **not caught** | caught / **not caught** | caught / **not caught** |
| Control `ctl-proof-leak-ir` (post hoc), target / IR view | caught / caught | caught / caught | caught / caught |

The reviewer's `t3need.py` result (`word` ∩ runtime) is reproduced in column 3.

Results per check. "Caught" means the check reported the violation. **Basis (REVIEW, M2)**:
"by construction" means that the pipeline cannot produce a violation.

| Check | Real case | Negative control | Basis | How |
|---|---|---|---|---|
| T1: dependencies of unselected realizations removed | Pass, both Exports. The CPU artefact has none of `{gpuScaleFn, mulHi, gpuK}`; the GPU artefact has none of `{cpuScaleFn, mulDiv}` | Caught: the union-of-candidates artefact (no selection) | **Kernel part and target part: by construction.** The artefact's Lean set is the closure of the selected roots, and the target keys come from that closure. **Only the IR part can fail**: the compiler's IR closure is checked against the other realization's exclusive closure | meta (`f4.py`), measured |
| T2: no GPU dependency in a CPU-only artefact | Pass (`cpu-only`) | Caught: `cpuGpuLeak` reaches `Gpu.mulHi`. The generator also refuses it | Can fail, but **"GPU-only" is defined by the target table** (a WGSL entry and no Rust entry, §3) | meta, measured. The registry accepted `cpuGpuLeak` [pinned] |
| T3: proof-only dependencies not runtime | Pass, both Exports, under A, and under B with the stated rule (table above) | `ctl-proof-leak`: target view caught, **IR view not caught** | Proof-only part: can fail. **"No theorem in a runtime set": by construction.** The closure drops erased nodes, and theorems have no IR declaration | meta, measured |
| T4: shared definitions emitted once | Pass. `Px` goes into `f4_shared` | Caught: the per-Export copy layout emits `Px` twice. That layout is also a valid Rust program (cargo rc 0) | **By construction** (re-review). `layout(True)` builds sets, and a key needed by two or more Exports goes only into `f4_shared`, so the real case cannot fail. Only the control, a different layout, exercises the counter. Also, `Px` is shared only because the hand-written target-only item `rust:host_pack` requires it (§3.1) | meta; cargo measured |
| T5: removing a needed dependency detected | Baseline: the manifest is complete, cargo and naga accept, and the Lean runtime set is closed under IR edges. No false alarm when `word` is dropped from the IR view | Manifest check: Rust `Px`, `word` and `mulDiv`; WGSL `mul_hi`, `wgsl:entry`. Target compiler: cargo (E0425) for the three Rust drops, naga for `mul_hi`. IR check: `mulDivImpl` (csimp target) and `Nat.mod` | **The five manifest controls: by construction.** The manifest compares the table's `requires` with emission from the same table. Target-compiler controls and IR controls: can fail | meta + target compiler, measured |

**Reproduction of M9, used as a control (not a T5 check).** Under the kernel graph G_ur, which
has no csimp edge, dropping `mulDivImpl` is **not** seen. The runtime check needs the IR, or
csimp edges, as M9 found.

**Correction (REVIEW, M2).** The first version said that the T1 check "guards the generator".
On this pipeline its kernel and target parts cannot fail. The union control shows only that the
set comparison works when it is given a different artefact. It does not show that the generator
is guarded. Only the IR part tests something the construction does not fix: the compiler's
lowering.

### 1.2 H4.1: the falsifier was not triggered; the positive claim holds only for the model's and need's own classes [measured, inference]

**Falsifier ("a realization dependency is visible before selection").** It was not triggered
under either root choice:
- No registered realization and no realization runtime root is in the pre-selection closure.
- Under A, **0 of the 6** (CPU) and **0 of the 7** (GPU) fixture nodes of the selected
  realization's closure are visible.
- Under B (REVIEW), only `Shared.word` is visible. It is need-derived, not a realization
  constant.
- **The control was caught.** `ctl-export-leak` claims `cpu_rel`, which makes `Cpu.cpu`,
  `cpuScaleFn` and all 6 CPU nodes visible.

**Qualifications:**

1. **The union of every registered candidate's closure (15 fixture nodes) is computable before
   selection.** It is an over-approximation. "Reachable from the Export's own terms" is my
   operational reading.
2. **(REVISED, M1) The positive claim is too coarse at class level.**
   - Before selection, the following are computable:
     - the model's math definitions (`scale`);
     - its proofs;
     - the proof-only definitions;
     - its types and instances (all in Init: `Nat`, `instHDiv`, …; `out/kcl/PRE_*.rtty.txt`);
     - under B, the need-derived definitions (`within`, `word`).
   - **The shared type `Px` and the shared helper `mulDiv` are reached only through a
     realization**, under both root choices.
   - `word` is reached before selection only if the need is a root.
   - So shared definitions are pre-selection only when the model or the need uses them.
3. **The Lean runtime class depends on the selection and on the compiler.**
   - The CPU IR contains `mulDivImpl` (csimp) and the externs `Nat.decEq`, `Nat.div`,
     `Nat.mod`, `Nat.mul`.
   - The GPU IR contains `Nat.shiftRight` (division by 2^32 lowered; M9 X1).
   - The kernel closure contains `Px`, `Px.mk`, `Px.v`, `mulDiv` and `word`, none of which is
     in the IR. The one-field structure `Px` has no constructor in the IR.
4. **The target class depends on the selection and the target.** The target-only items
   `wgsl:entry` and `rust:host_pack` exist only in the table. `word` has no WGSL code.

### 1.3 Counts [measured] (REVIEW: groups kept apart)

**Exit code.** `tools/f4.py` exits with status 4 when the list `not_ok` is non-empty, and
`run.sh` passes that status on. Here `not_ok` holds 5 records:
- the 2 review records for T3 under root choice B that use the first implementation's rule
  (`cpu-only`, `gpu`);
- the 3 records for `ctl-proof-leak` in the Lean-IR view: the pre-registered one, and the two
  review records under root choice B.

The exit status 4 is therefore expected. An independent reproduction on another machine got
the same status.

| Group | Checks passed | Controls caught | By construction |
|---|---|---|---|
| Pre-registered H4.2 (T1–T5) | **10 of 10** | **16 of 17** (not caught: T3 `ctl-proof-leak`, IR view) | Checks: 1 wholly (T4) and 4 partly (T1 ×2: kernel and target parts; T3 ×2: the theorem part). Controls: 5 of 17 (T5 manifest) |
| H4.1, pre-registered Exports only (root choice A) | 4 of 4 | 1 of 1 | — |
| Post hoc: every record about `ctl-proof-leak-ir` (H4.1 under A and under B; T3 controls under A and under B) | 2 of 2 | 6 of 6 | — |
| Review additions (without `ctl-proof-leak-ir`) | 15 of 17 | 4 of 6 | — |

These counts come from `summary` in `out/f4-report.json` (run 4). The grouping was fixed after
the re-review: records about `ctl-proof-leak-ir` were counted under H4.1 and the review
additions before.

The review additions comprise:
- H4.1 under B: 4 checks and 1 control, all as expected.
- T3 under B: 4 checks. The 2 under the first implementation's rule fail, as reported above.
- T3 controls under B for `ctl-proof-leak`: 4. The 2 IR-view controls are not caught.
- `requires` against the kernel: 9 checks pass, and 1 control is caught.

The other results:
- `mul_hi` limb formula: 200,100 pairs, 0 mismatches (a Python mirror; WGSL was not executed).
- Every check and control name gave the same PASS or FAIL in run 1, run 3 and run 4 (the
  run after the re-review).

## 2. Dependency classes: what is known, when, and from what

| Class | Example (fixture) | Known before selection? | Source |
|---|---|---|---|
| Mathematical definitions of the model | `scale` | yes | kernel graph (M8), all positions |
| Proofs | `scale_within`, `scale_mono`, `le_scale_bound` (+ `_proof_N`) | yes | kernel graph |
| Need-derived definitions (REVIEW) | `Needs.need`, `needExact` / `needApprox`, `within`, `word` | yes, **if the need is a root** (B) | runtime and type closure of the need, minus the model's |
| Proof-only definitions | A: `bound`, `within`; B: `bound` | yes. Rule: not reachable from any non-theorem root through runtime or type edges. The first implementation used "not in the model's math closure", which equals this rule only under A | kernel graph with positions |
| Types and instances of the model | `Nat`, `instHDiv`, `instHMul`, `instLTNat` | yes | M8 closure |
| Shared types and definitions used only by realizations | `Px`, `mulDiv` (and `word` under A) | **no** | kernel closure of the runtime roots, after selection |
| Selected realization | `cpuScaleFn` or `gpuScaleFn`, `mulHi`, `gpuK` | **no**; a superset (the union of candidates) is | registry (`planFor`) + `impl` field + kernel graph |
| Lean compiler runtime | `mulDivImpl` (csimp), `Nat.mod`, `Nat.shiftRight`, `Nat.decEq` | **no** | compiler IR (M9 IRDump) |
| Target | `mul_hi` (WGSL), `wgsl:entry`, `rust:host_pack`, `WORD` | **no**; also depends on the target choice | target table (hand-written) |

## 3. What is a proof, what is meta code, what is a measurement

| Item | Kind |
|---|---|
| `cpu_rel`, `gpu_rel`, `cpu_sound`, `gpu_sound`, the compat theorems, `mulDiv_eq_impl` (csimp), the control realizations' relation theorems | [proof] |
| The `status` fields of the compat theorems | [kernel-decided] |
| The selected plans and the candidate list (`Reg.lean`, 8 `#guard_msgs`) | [pinned]. The binding checks are F2's meta code; they are not kernel-checked |
| Runtime roots of a realization (`Select.lean`) | meta code (new) |
| Kernel graph and closures | M8 meta code (reused) |
| IR closure, G_ur and G_cs comparisons | M9 meta code (reused). Lean and Python closures agree in 6 of 6 sets, and M9's own negative controls are detected in 6 of 6 |
| Stage classes and T1–T5 | meta code (`f4.py`, new), [measured] on this fixture. Some parts are by construction (§1.1) |
| That artefacts compile, and that drops fail | cargo/naga, [measured] |
| That snippets correspond to the Lean definitions | **not checked**; only the `mul_hi` formula was tested, on finitely many inputs |

**Nothing in T1–T5 is a Lean theorem.**

### 3.1 The target table is an oracle (REVIEW, M3)

`tools/targets.json` is hand-written, and several results rest on it:

- **T2's notion of "GPU-only"** is "a WGSL entry and no Rust entry". It is not derived from Lean.
  If someone added a Rust entry for `mulHi`, the T2 control would no longer be caught by T2. The
  closure would still contain `mulHi`, but it would not count as GPU-only.
- **`requires` is a second, hand-written dependency graph.**
  - T5's manifest controls compare the table's `requires` with emission from the same table.
    They are by construction.
  - The target compilers, cargo and naga, are the independent check there.
- **`Px` is shared between the two Exports' Rust only because of `rust:host_pack`.** That is a
  hand-written target-only item that requires `Px`. Without it, the GPU Export would have no
  Rust part, and T4 would have nothing to share.
- **New check (REVIEW; direct edges since the re-review).** For every table entry keyed by a
  Lean constant, the Lean-constant part of its direct `requires` was compared with the
  constant's **direct** kernel successors (G_ur, rtty). The first version used the transitive
  closure. The successors are mapped to table keys of the same target; proof nodes are dropped,
  and so are keys whose snippet is `null` (`word` on WGSL).
  - 9 of 9 entries agree, and no kernel successor lacks an entry.
  - **Only 2 of the 9 comparisons have content:** `rust cpuScaleFn` and `wgsl gpuScaleFn`.
    The other 7 compare two empty sets.
  - The control is a **synthetic in-memory perturbation**: `Px` is removed from
    `cpuScaleFn`'s `requires` inside `f4.py`, and the result is caught. It is not a second
    table.
  - The `requires` of the target-only items (`wgsl:entry` → `gpuScaleFn`, `Px`;
    `rust:host_pack` → `Px`) have no Lean counterpart, so they cannot be checked this way.

## 4. Deviations and post-hoc changes

1. **Post hoc: the control `ctl-proof-leak-ir`.**
   - It was added after the first run showed the IR-view miss.
   - The added code is `slack`, `slack_eq_zero`, `proofLeakIrFn`, `cpuProofLeakIr`,
     `needProofLeakIr`, its plan, and the Export `ctlProofLeakIr`.
   - The first control and its FAIL are kept.
   - `f4.py` was changed to treat Export names that start with `ctl-proof-leak` as T3
     controls.
2. **Build environment (as in F2).** `LEAN_NUM_THREADS=1`, `--tstack=65536`, `ulimit -v 8 GiB`,
   one lake job. The manifest was written by hand. Evidentc needed no vendoring: only the
   prebuilt `Outcomes`, `Transform.Refusal`/`Pass` and `Evident.Verification.Assurance` are
   imported (through F2's `Base`).
3. **The kernel graph comes from the M8 binary.**
   - The M8 and M1 files are local #754 records; they are not committed.
   - The binary was run as is. **Verified by the reviewer (REVIEW):** a binary rebuilt from
     `vendor/m8/` matched it (sha256 `6c064ac6…`). I did not repeat that rebuild.
   - **Build configuration (added after the reproduction).** `vendor/m8/` now also holds the
     `lakefile.toml`, `lake-manifest.json` (no dependencies) and `lean-toolchain` (v4.36.0) of
     the M8 project. To build:
     1. Put `Extract.lean` and `Whole.lean` under `M8/`, and `Main.lean` at the root.
     2. Run `lake build m8-extract` (a `lean_lib` `M8`, globs `M8.+`, and a `lean_exe`
        `m8-extract` with root `Main` and `supportInterpreter = true`).
     3. The binary used here is that executable under the name `m8-extract-dyn`.
   - **An independent reproduction on another machine** built the extractor from a hand-written
     minimal lakefile (library `M8`, executable `m8-extract-dyn`, root `Main`,
     `supportInterpreter = true`).
     - Its binary had sha256 `d26b0c3f…`, not `6c064ac6…`.
     - Its outputs on this input were identical.
     - The binary hash therefore depends on the build setup [measured by the reproduction]. The
       identity of the outputs holds for this input only.
   - A first manual run wrote the whole-environment output (143 MB) before filtering. It was
     deleted. `run.sh` filters through a pipe.
4. **Fixture choices.**
   - `mulDivImpl` is `@[noinline]`, so that the csimp target is a separate IR declaration.
   - The realizations work on `Nat`, the F2 model.
   - The Rust and WGSL types (`u32`) are the target table's lowering. They are not derived.
5. **The target table is hand-written.**
   - No printer from Lean to Rust or WGSL was written. M1's research printer supports only
     `BitVec 32` and was not used.
   - Artefacts are assembled from the snippets. This tests dependency structure, not code
     generation.
6. **Scope of the checks.** T1–T5 run on fixture constants (`F4.*`), as in M9's `--fixtures`
   mode. Lean-core dependencies are reported (externs, M8 closures) but not checked.
7. **Interpretations that are mine, not the pre-registration's.**
   - **(REVIEW, M1) The roots before selection: the model plus the claims, without the
     Export's need (root choice A).** This was not disclosed in the first version. Root choice
     B (with the need) is now reported beside it (§1.1, §1.2).
   - The proof-only rule as implemented first: "not in the model's math closure". It matches
     the §2 wording only under A. Under B it is now computed by the stated rule, with the old
     rule reported for disclosure.
   - H4.1's "visible": reachable from the Export's own terms.
   - The two runtime views of T3: the target view and the Lean IR view.
   - "GPU-only": WGSL entry and no Rust entry.
   - The "unselected realization's dependencies" of T1: the closure exclusive to the other
     main candidate.
8. **New representations.** `Export` is a new Lean structure; it is not the takakazu Export
   API. `targets.json` is a new table.
9. **Runs.** Four sequential clean builds on one machine: two before the review, one after the review revision, one after the re-review.
10. **Review revision (post hoc relative to every result).**
    - `f4.py` gained the following:
      - record groups and a basis mark;
      - root choice B and the need-derived class;
      - T3 under B with both rules;
      - H4.1 under B;
      - the `requires` check and its control;
      - per-group counts.
    - `tools/env.sh` now stops below 180 MB free. PREREG §4 says 150 MB, so this is a
      deviation in the stricter direction: it can only stop a run earlier. 180 MB was the
      condition set for re-running after the review.
    - The lean-toolchain origin in `out/vendor-sha256.txt` was corrected to
      `research/tree-shaking-ir/lean-toolchain`.
    - No Lean file was changed.
    - After the re-review, `f4.py` was changed again:
      - T4's real case is marked by construction;
      - T1 and T3 are marked "partly by construction", with a count field for that;
      - `requires` is compared on direct edges;
      - every `ctl-proof-leak-ir` record is grouped as post hoc.

      Then `run.sh` was run once more (`out/run4.log`).
11. **Review status.** The independent review gave "accept after fixes", with no blocker. This
    revision addresses it. The re-review has not been done.

## 5. Criteria of §2 [code reading unless marked]

| Criterion | F4 |
|---|---|
| Reuse of Lean assets | F2 registry (`planFor`) unchanged; `whnf` on the realization to find `impl`; M8 position classes (`isProof`/`isType`); compiler IR (`declMapExt`) through M9 |
| Reuse of research tools | **Enough as is:** <ul><li>M9 `IRDump.lean`, `compare.py` and `extra.py`, for the Lean runtime class and its comparison with the kernel graph (`load_kernel_lines`, `kedges`, `bfs`, `ir_succ` and `map_ir` are imported by `f4.py`);</li><li>the M8 extractor, for kernel edges with positions and the csimp, `implemented_by` and `ir` tags.</li></ul> **Not used:** `why.py`; Evidentc's IR and lowering (no Evidentc component computes dependencies or emits targets for a plan) |
| New pieces, and why | <ul><li>`Select.lean`: runtime roots of the selected realization;</li><li>the stage classification with the proof-only rule;</li><li>the target table (the target class is not in any Lean graph);</li><li>the artefact assembly;</li><li>the layout;</li><li>T1–T5 (`f4.py`).</li></ul> |
| Trusted computing base | <ul><li>the M8 extractor;</li><li>IRDump;</li><li>`Select.lean`;</li><li>`f4.py`;</li><li>F2's registry;</li><li>the target table, whose snippets are unchecked against Lean;</li><li>cargo and naga, as final checks.</li></ul> |
| Proofs: amount and reuse | 29 theorems; the controls reuse `mk_sound`, `mk_rel` and `mk_compat`; 96 declarations with axioms listed (§7) |
| Edit sites per extension | <ul><li>A new realization: a Lean file, one attribute line, one plan, and target-table entries.</li><li>A new target: a table section.</li><li>No edit to the analysis.</li></ul> |
| Risk of accepting a wrong model | Unchanged from F2 (binding by registry). F4 adds the risk that a snippet does not implement its Lean constant. This is not checked |
| Compile time and memory | <ul><li>Clean build of the package: 4–5 s, with the dependencies prebuilt [measured].</li><li>M8 extraction: 11 s.</li><li>IR dump: 1.5 s.</li><li>Peak memory was not recorded.</li></ul> |
| Migration from the current API | None attempted; `Export` and the target table are separate research structures |
| Lines (auxiliary) | Fixture 430 lines; `f4.py` 541 (after the revision); `Select.lean` 43; `run.sh` 67 |

## 6. Files (under `lnf/f4/`)

- `F2/Base.lean` and `F2/Registry.lean` (copies).
- `F4/{Shared,Model,Cpu,Gpu,Needs,Exports,Reg}.lean` and `F4/Controls/Defs.lean`.
- `tools/run.sh`, `tools/env.sh`, `tools/f4.py`, `tools/targets.json`, `tools/mulhi_check.py`.
- `tools/lean/Select.lean`; `tools/lean/ListDecls.lean` (adapted from F2).
- `vendor/m9/` and `vendor/m8/` (copies).
- `out/`:
  - `selection.jsonl`, `roots*.txt`;
  - `kernel/F4.jsonl`, `kcl/` (M8 closures);
  - `ir.jsonl.gz`, `icl/` (IR closures);
  - `m9-compare.{json,txt}`, `m9-extra.txt`;
  - `f4-report.json` (every set per Export and stage), `f4.log`;
  - `art/` (the emitted workspaces and WGSL: `shared-layout`, `copy-layout`, `variants/drop-*`);
  - `axioms.txt`, `mulhi.txt`, `run1.log`, `run2.log`, `run3.log`, `run4.log`, `run1/`,
    `vendor-sha256.txt`.

## 7. Axioms (`#print axioms`, 96 declarations of the F4 modules, `out/axioms.txt`) [measured]

| Axioms | Declarations |
|---|---|
| none | 57 |
| `propext, Classical.choice, Quot.sound` | 27, including `cpu_rel`, `gpu_rel`, `scale_within`, `le_scale_bound`, every plan |
| `propext, Quot.sound` | 6, including `mulDiv_eq_impl` (the csimp theorem) |
| `propext` | 6, including `slack_eq_zero` |
| `sorryAx` or a user axiom | **0** |

## 8. Implications for F5 (inference)

- **The dependency analysis has two inputs: the Export's terms and the plan.** The Export's
  `Lean.Expr` answers which proofs, proof-only definitions, model-level types and (if the need
  is a root) need-derived definitions are needed. It does not answer which shared definitions
  or types reach the artefact.
  - `Px` and `mulDiv` appear only through the selected realization.
  - `word` appears before selection only through the need. (REVISED after the review: the first
    version said `word` appears only through the realization. That was an artefact of leaving
    the need out of the roots.) The kept `Expr` therefore has to stay available
  until after selection. A representation fixed before selection (such as an extended
  `Frontend.Exp` of the model) would not contain these dependencies.
- **Three graphs, not one.**
  - Each target generator needs the kernel graph with `_unsafe_rec` (G_ur), followed from the
    selected realization.
  - Lean-compiled code needs the compiler IR (csimp targets, externs, lowered primitives).
  - Each target needs its own table (target-only items, erased constants).
  - They disagree in both directions on a tiny fixture: `Px` is needed by the targets, not by
    Lean; `mulDivImpl` the reverse. F5 should not expect one dependency set per Export.
  - Per Export, the sets are `selected realization × target`.
- **Proof-only is a relation, not a property of a declaration.**
  - `bound` is proof-only until a realization uses it.
  - Whether `word` and `within` count as proof-only depends on whether the need is a root. The
    choice of roots has to be part of the specification. A check has to compare the pre-selection classification with each
  post-selection runtime set, as `f4.py` does, rather than tag declarations once.
- **Some properties are invisible to target compilers.** A shared type copied into two crates
  is a valid Rust program, and a WGSL module without an entry point is a valid module. Cargo
  and naga therefore cannot see the duplication or the missing entry. A manifest check is
  needed for these properties. On this fixture it compared the table with itself; an
  independent oracle for target-only items is still missing.
- **The cost of reusing M8/M9 was low**; the new parts are the selection reader and the
  target-side bookkeeping. Whether F5 should keep a target table of hand-written snippets, or
  derive target code (and its dependencies) from a printer, is open. The table was the only
  place where target-only dependencies could be stated at all.
  - It is also an oracle for T2's "GPU-only" and for T4's sharing (§3.1).
  - Its Lean-keyed `requires` can be checked against the direct kernel edges. All 9 agreed here,
    but only 2 of the comparisons had content.
  - Its target-only `requires` cannot be.

## 9. Not done or not checked

- The re-review (the first independent review was done; §4.11).
- The semantic correspondence between snippets and Lean definitions. WGSL was not executed on
  a GPU. Test vectors between the Lean `#eval` and the Rust output were not run.
- A realization with `_unsafe_rec` or `implemented_by`. Only `csimp` was tested.
- Several candidates for one need. Each main need here has exactly one compatible realization,
  so T1's "unselected" is the other Export's realization.
- Lean-core dependencies under T1–T5.
- Peak memory, and runs on another machine.
- An oracle for target-only items independent of the table (§3.1).
