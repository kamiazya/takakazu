# P2: a record of generated artefacts and classifying a regeneration (research record, not adoption)

Issue: "A regeneration cannot be classified as a logical API, physical API, internal-only, compute-site-only or
guarantee change" (#763). Direction: maintainer decisions 2, 8, 9, 10, 12 and 13 on #761. Python 3.13 (jsonschema
4.26), rustc 1.97.1 (x86_64-unknown-linux-gnu), naga 30.0.2 (only to validate the WGSL of `Bpost`). No Lean,
Cargo build or GPU run was needed. **Nothing here is an Evidentc output, and no guarantee covers it.** The assurance
manifests used are invented for the test (§3) and say nothing about the code. Revised after an independent review
("pass after fixes"); every finding was applied (§1).

Evidence levels: **[measured]** run here; **[text reading]** read from files; **[spec reading]** from a language
specification, not executed; **[inference]**.

## 0. Summary

- A record of 2.8–10.0 KB per regeneration (`schema.json`, examples in `records/`) was enough to classify every
  pre-registered pair, after post-hoc fixes of the prototype: 2 that changed a classification, 1 that changed only
  record content, 1 that changed only diagnostic text (§1) [measured].
- **As pre-registered (run 1), H-cls was refuted**: 26 of 27 pairs exactly right; P recall 8/9, S precision 5/6.
  Both errors were in one pair (P06, a single-crate layout with inline modules), caused by a reader defect and an
  over-broad S rule. After the fixes (runs 2–4) 27/27 and precision = recall = 1 for every class. The later runs are
  **not independent confirmation**: the fixes were made after seeing the failure [measured].
- All 7 negative controls gave the expected set in every run: the physical change presented as internal-only (N1),
  the dropped claim (N2, with the unmet requirement listed), the renamed non-API `pub` helper (N3), the reordered
  record lists (N4; key order is not tested, see §4) [measured].
- A naive baseline without the record (pub-line diff, Cargo diff, file diff) got 7/27; it missed N1 and N2 and
  flagged N3 and P17 as physical breaks (H-base holds) [measured].
- The record references the scoped assurance manifest by path and SHA-256 and copies no claim. Since the review, the
  schema enforces this (`additionalProperties: false` at the top level and on `guarantee`), and the classifier
  refuses a manifest whose hash differs from the recorded one [measured]. Copied, not derived: the Export's
  `roots`/`requires`, and from the research generator report the input hashes, the layout assignment and the
  compute sites (`realizations`). **The S class therefore trusts the generator's self-report**, and for M3 every
  declaration is CPU by a hard-coded rule [text reading of `record.py`].
- Main already has much of the plumbing: a generated-file list with how each file is made (`generate.sh`), a
  regeneration diff check (`check.sh`), a hand-written Cargo.toml with optional `wgpu`/`pollster`, and a WESL export
  list model (§5). The new parts are the physical API record, the supported/accessible split, compute sites and the
  change classes.
- Limit (Q1): a wrong WGSL with the same interface (`Bwrong`) is classified internal-only. The record classifies
  interfaces, not correctness; with an unchanged manifest the defect is invisible to it [measured].

## 1. Pre-registration, fixes and deviations

- `PREREG.md` sha256 `d5430bccefa16ba51ee846ea3e5f4bed4f6ef696d892a1cc56222d2867df08d3`, frozen
  2026-12-18T01:48:33Z, read-only. Before it, the X1/M3 outputs and the variants' Lean diffs were read, and **8**
  upstream files were fetched at main `6b164d73e5a4` (PREREG said 4): read were `tests/generation/expected/manifest.json`
  (structure and claims), `Evidentc/Claim.lean` (head), `Evidentc/Report.lean` (grep for manifest/claim) and
  `Evidentc/Fingerprint.lean`; `Evidentc/Backend/Capability.lean` was only grepped for "realiz|manifest|profile"
  (no hit); `Evidentc/Transform/Refusal.lean`, `Evidentc/Wesl/Package.lean` and
  `std/Evident/Verification/Assurance.lean` were not opened. After the review, `tests/generation/generate.sh`,
  `check.sh` and `expected/Cargo.toml` were fetched for §5. No generator or classifier existed before the freeze.
- Choice before the first run (inside the pre-registered rule "`#[doc(hidden)]` plays no role in the supported
  set"): `doc_hidden` is stored in each supported entry but excluded from the P comparison.
- Post-hoc fix 1 (run 2, changed P06): the Rust reader understands inline `pub mod x { ... }` blocks (M3
  single-crate layouts A and C). In run 1 it saw no supported item there.
- Post-hoc fix 2 (run 2, changed P06): S compares compute sites only for declarations emitted on both sides. In run 1
  the extra declarations of Export ALL counted as a site change; added/removed declarations are covered by L (roots)
  and I (layout assignment).
- Post-hoc fix 3 (run 3, record content only): balanced parentheses in the signature reader; a tuple return
  (`Bfb`) was garbled. Evidence of no class change: `out/run2.txt` and `out/run3.txt` are byte-equal.
- Post-hoc fix 4 (run 2, diagnostic text only, not disclosed in the first version of this report): the condition
  that emits the diagnostic "doc(hidden) marks of supported items" (`classify.py`, internal-change block) was
  narrowed to "only the `doc_hidden` field differs"; this removed spurious notes from P01, P02, P07–P10 and N1.
- Review fixes (run 4; no class changed, `out/run3.txt` and `out/run4.txt` differ only by the added schema line):
  the layout fields renamed to repr(C) predictions (§4); `additionalProperties: false` on the top level and on
  `guarantee`; the classifier verifies `guarantee.sha256` (`out/hashcheck.txt`: a tampered hash exits 1);
  `run.py` validates every record against the schema and checks that a record with a copied `claims` key is
  rejected.
- Deviations from the pre-registration:
  - PREREG §5 (H-layout) predicted that the record would flag the uniform's align difference as harmless. The
    record has only a `size_match` flag; the harmlessness is a statement of this report [inference].
  - Q1 uses B's generator report because `Bwrong` has none (only its WGSL differs).
  - P11 also edits the report's `external_deps` text, which the record does not read.
- The directory `p2` already held unrelated files from an earlier task (`bin/`, `e1/`, `mut/`, `*.log`, …). They
  were not touched and are not part of this record.
- After the review, `Cargo.lock` files were added next to the `Cargo.toml` of the fixtures for repository governance
  (`scripts/placement-collect.py`); they do not change the outputs recorded here. Re-running `x1gen.py` into `fixtures/Bpost` on a checkout of this branch would, however, make `Bpost.MB.json` list that extra `pipe/Cargo.lock`, because `x1gen.py` does not clear the directory and `record.py` hashes every file in it.

## 2. The record (`p2-artefact-record/0`)

One JSON file per regeneration, built only from generator outputs; it is never an input of a generator (§5).
Lists are compared as sets keyed by their identity.

| part | content | provenance | relation to existing records |
|---|---|---|---|
| `inputs.export_sha256` | hash of the Export file | derived | Export (#754 research format) |
| `inputs.generator_inputs_sha256` | hashes of export, layout, plan | **copied** from the generator report | research report (X1) |
| `logical.roots`, `logical.requires` | Export roots; required claims (`requires` is a provisional extension) | **copied** from the Export | could be replaced by the Export hash if the checker reads the Export |
| `logical.per_root` | Lean type fingerprint, closure value fingerprint, number of model error layers (`Except`) | derived from the Lean dump | same mechanism as `Evidentc.Fingerprint` layers, different scope (per root closure); not a copy |
| `logical.api_types` | constructor type fingerprint of API structures | derived | M4's conservative key |
| `guarantee` | path + SHA-256 of the scoped assurance manifest | reference (schema-enforced, hash-verified) | claims stay in the #604 manifest |
| `realizations.sites`, `.fallback` | compute sites per emitted declaration; fallback | **copied** from the generator report (`rust_decls`, `wgsl_decls`, `fallback`); M3: CPU by a hard-coded rule | the S class trusts this self-report; #81 proposes recording the chosen realization (not on main) |
| `realizations.segments` | device segments | derived: the report's `gpu_stages` grouped along the dump's pipeline order | new |
| `physical.api` | supported items: path, normalized signature without parameter names, `async`, device-handle parameter, error layers (model / realization), enum variants, struct fields | derived from the generated Rust | new; main's WESL package model (`Evidentc/Wesl/Package.lean`) holds per-module export lists for WESL only |
| `physical.required_resources` | GPU device handle, wgpu backend features, instance backends | derived (Cargo features + runtime text) | new |
| `physical.accessible_not_supported` | every other `pub` item, with its `doc(hidden)` mark | derived | M3's `pubnotapi` research field is a partial copy |
| `assignment`, `crate_graph` | declaration -> crate/module/Rust name/visibility; crate dependencies | **copied** from the generator report / derived from Cargo.toml | research (M3 layout step) |
| `files` | path, SHA-256, owner (`gen:model`, `gen:runtime-text`, `gen:build`, `hand`), role | derived | overlaps main's `generate.sh` (file list and how each file is made, as comments) and `check.sh` (regeneration diff); main has no machine-readable list with hashes and owners |
| `layouts` | host: Rust type, repr, **predicted** size/align/offsets in repr(C) order, endianness; device: WGSL type, address space, size/stride, align; boundary `api` or `internal`; `size_match` | derived | new |
| `dependencies` | per crate: name, version requirement, features, default features, `optional` | derived from the generated Cargo.toml | overlaps main's hand-written reference Cargo.toml (§5); new as a structured, per-generation record |
| `generator_note` | free text | report | never read by the classifier |

Supported API = Export roots + API types (the generator's `api`) + runtime items declared by the owner of the
runtime text (`Gpu`, `Gpu::new`, `GpuError`, and `Ran` with a fallback). The runtime items cannot be derived from
Lean; they are a fixed table in the record generator (design choice) [text reading].

Example, X1 B (excerpt) [measured]:
`pipe::normalize: fn normalize(&pipe::gpu::Gpu, &[u32], u32) -> Result<Result<Vec<u32>, u32>, pipe::gpu::GpuError>`,
error layers model 1 / realization 1, blocking, required resource `gpu-device` (backend feature `vulkan`);
9 accessible-but-not-supported items (`run_segment`, `max_len`, the four public fields of `Gpu`, `Ran`, `pub mod gpu`,
`pub use`).

## 3. Method and reproduction

- Tools (`tools/`): `record.py` (record generator), `classify.py` (rules of PREREG §2), `baseline.py`,
  `make_inputs.py` (provisional manifests, exports, hand perturbations), `run.py` (all pairs; records built twice;
  schema check), `layoutcheck.py` (rustc const assertions). `x1tools/` is an unchanged copy of the X1 generator.
- Inputs: X1 fixtures A, B, Bfb, D, F, Bwrong, the X1 dump `out/pipe.jsonl`, layouts and export. These X1 outputs are
  published in the research draft PR "Research: execution plan fixtures and runtime dependencies from the compiler
  IR" (https://github.com/kamiazya/takakazu/pull/761 at commit b8e04b27bc90c84feebb42ce7c3f217b97c1c579, under `research/execution-plan/`).
  The M3/M4 outputs (layout B and the full regenerations `sig`, `type`, `pubbody`, `priv`, `proof`, `unused`, `layout`
  B2; M3 A and C; dumps `out/shop.jsonl`, `out/m4/*.full.jsonl`) are **not published**; the M3/M4 pairs (P01–P04,
  P06, P15, N3, N5–N7) cannot be reproduced from a public PR today.
- Commands, with `X1` and `M3` the directories of those outputs and `p2` this directory (`S` is their parent; `run.py`
  expects `S/x1` and `S/m3`):

  ```sh
  python3 -I p2/tools/make_inputs.py S p2
  python3 -B p2/x1tools/x1gen.py S/x1/out/pipe.jsonl S/x1/layouts/single.json S/x1/export.json \
      p2/plans/gpu-post.json p2/fixtures/Bpost          # Bpost; exit 0
  naga p2/fixtures/Bpost/pipe/kernel.wgsl              # "Validation successful"
  python3 -B p2/tools/run.py S p2                      # writes records/, out/results.json; prints out/run4.txt
  python3 -I p2/tools/layoutcheck.py S p2              # out/layoutcheck.txt
  bash p2/tools/hashcheck.sh                           # out/hashcheck.txt (tampered sha256; exit=1)
  ```

  The same `x1gen.py` copy reproduced X1's B byte for byte [measured].
- Hand perturbations: `A-rot`, `B-async`, `B-metal`, `B-runseg`, `B-n1`, `M3B-n3`, `M3B-n7` (PREREG §4).
- Provisional manifests (`manifests/`) in the claim format of `tests/generation/expected/manifest.json`.

## 4. Results

Per class over the 27 pairs P01–P20 and N1–N7 [measured]:

| class | run 1 (pre-registered) TP/FP/FN | run 1 precision / recall | run 4 precision / recall | baseline precision / recall |
|---|---|---|---|---|
| L logical-API | 6/0/0 | 1 / 1 | 1 / 1 | – / 0 |
| P physical-API | 8/0/1 | 1 / 0.89 | 1 / 1 | 0.70 / 0.78 |
| S compute site | 5/1/0 | 0.83 / 1 | 1 / 1 | – / 0 |
| G guarantee | 6/0/0 | 1 / 1 | 1 / 1 | – / 0 |
| I internal-only | 5/0/0 | 1 / 1 | 1 / 1 | 0.22 / 0.40 |
| exact sets | 26/27 | | 27/27 | 7/27 |

Pairs (run 4; run 1 differs only in P06 = {L, S}) [measured]:

| id | change | expected = got | note |
|---|---|---|---|
| P01 | M3 `sig` | L P | `discount` gains a parameter |
| P02 | M3 `type` | L P | `Price` gains a field; API layout predicted 8 -> 12 bytes |
| P03 | M3 `pubbody` | L | value of `score` only |
| P04 | M3 `priv` | L | private `roundDown` changes the value of exported `total` |
| P05 | Export gains `requires` | L | same files |
| P06 | M3 A -> C | L P | roots and crate path |
| P07 | X1 A -> B | P S G | device parameter, outer error layer, wgpu, kernel on GPU, other claims |
| P08 | X1 A -> D | P | crate `pipe` -> `pipe_core` only; the baseline says I |
| P09 | B -> Bfb | P S | `Option<&Gpu>`, tuple return, fallback |
| P10 | `Gpu::new` async | P | |
| P11 | backend vulkan -> metal | P | required resource and dependency features |
| P12 | B -> F | S | `pre` moves to the GPU; same signature and deps |
| P13 | B -> Bpost | S | `post` on GPU instead of `kernel` |
| P14 | B -> F, stage-level claims | S G | |
| P15 | M3 layout B -> B2 | I | `pub` non-API `net` moves crate and becomes private; the baseline says P |
| P16 | Rust rename of private `rot13` | I | |
| P17 | `run_segment` -> `run_stages` (pub, not supported) | I | the baseline says P |
| P18–P20 | status down, scope narrowed, claim added | G | same files; the baseline says {} |
| N1 | `GpuError` gains `Timeout`, note says internal-only | P | baseline says I (a variant line is not a `pub` line) |
| N2 | claim dropped, same files | G + "unmet requirement normalize_matches_reference=tested" | baseline {} |
| N3 | `apply_rate` (pub, not API) renamed | I | baseline P |
| N4 | record lists permuted (and object keys) | {} | only list reordering is tested: JSON is read into dicts, so key order cannot matter |
| N5 | proof-only change | {} | |
| N6 | unused definition changed | {} | |
| N7 | `#[doc(hidden)]` on supported `total` | I + aid lint | |
| Q1 (probe) | wrong WGSL operands (`Bwrong`) | I | interface unchanged; not a correctness check |

Other measurements:

- Determinism: each of the 32 records was byte-equal over two generations; running the whole of run 1 a second time gave the same
  `results.json` [measured].
- Schema: all 33 record files (32 + the permuted copy) validate; a record with an unknown file owner, and a record
  with a copied top-level `claims` key, are rejected [measured].
- Manifest hash: a record whose `guarantee.sha256` does not match the manifest is refused (`out/hashcheck.txt`)
  [measured].
- H-layout: `record.py` computes field offsets in **repr(C) order**. For M3 `Price` (default repr) its predictions
  (8/4/0,4 and, after `type`, 12/4/0,4,8) equal rustc's `size_of`, `align_of`, `offset_of!` on x86_64 (const
  assertions; a wrong size fails with E0080) [measured] — **only because all fields share one alignment**. For
  `{u8, u32, u8}` the record predicts 12 while rustc gives 8 for the default repr [measured, `layoutcheck/mixed*.rs`].
  The record therefore labels the values as repr(C) predictions, not guaranteed for repr(Rust); a struct shared with
  a shader needs `#[repr(C)]` [inference]. X1 uniform: host `[u32; 4]` 16/4 [measured, rustc], WGSL `vec4<u32>` 16/16
  and little-endian [spec reading]; the sizes match; the align difference does not matter for a byte copy
  [inference; not recorded, see §1].
- H-dep: the 18 CPU-only records (A, D, M3 and variants) have no `wgpu` [measured]. Each of the 14 GPU records has
  `wgpu` and `pollster` as **non-optional** dependencies of the crate that also holds the CPU code [measured]: X1's
  research generator does not meet decision 10. To be fair to main: main's hand-written reference crate
  (`tests/generation/expected/Cargo.toml`) already does, with `wgpu` and `pollster` optional behind the test feature
  `gpu-test` [text reading].
- Aid check (decision 12): accessible-but-not-supported items: B 9, Bfb 8, M3 B 2, M3 A 3, M3 C 3; **none** carries
  `#[doc(hidden)]` [measured]. The record is the only place that separates them; N7 shows the converse lint.

## 5. What stays where

| record | holds | does not hold |
|---|---|---|
| Scoped assurance manifest (#604; on main: `tests/generation/expected/manifest.json`, written by `lake exe generate manifest`) | claims with target, layer, status, evidence, scope, build profile, further supports; layer fingerprints of the inputs (model, contract, mapping); static cost | output files, physical API, dependencies, compute sites |
| Main's generation test infrastructure (`tests/generation/`) | `generate.sh`: the list of generated files and how each is made (comments); `check.sh`: regeneration diff against `expected/` (`diff -r`); generated Rust (`expected/src/*.rs`) and the WESL package `generation_reference`; hand-written `expected/Cargo.toml` with optional `wgpu`/`pollster` (`gpu-test`); `Evidentc/Wesl/Package.lean`: per-module WESL export lists as a manifest lists them | a machine-readable file list with hashes and owners, the Rust physical API, the supported/accessible split, compute sites, change classes |
| Realization manifest (#81, proposed, not on main) | per realization: claims, error bound, cost; which realization was chosen and why | where it runs, the Rust API it produced |
| Export (#754) | Lean roots; required claims (as proposed in the research architecture; the research format has only roots) | anything physical |
| New record (this prototype) | logical fingerprints, compute sites and segments, supported physical API vs accessible items, required resources, file list with owners, shared layouts, external dependencies; a reference to the manifest | claims (referenced), cost, error bounds |

Overlap with main, stated explicitly:

- **File list ↔ diff check**: `generate.sh` documents which files are generated and `check.sh` fails when they
  drift; the record adds hashes and owners per regeneration, which lets two regenerations be compared without
  re-running the generator. A production version should derive its file list from the same source as `generate.sh`,
  not keep a second list [inference].
- **Dependencies ↔ hand-written Cargo.toml**: main keeps dependencies by hand; the record reads them from whatever
  Cargo.toml the artefact has, so it observes them, it does not own them.
- **WESL export list**: `Evidentc/Wesl/Package.lean` already models exported names per WESL module; the record's
  `physical.api` is the Rust-side counterpart and should reuse that model for WGSL/WESL instead of a new list
  [inference].

Risk of becoming a new IR (decisions 2 and 13): the record is built only from outputs (generated files, the
generator report, the Lean dump) and is never an input of a generator. It carries no instruction: compute sites and
the layout assignment are observations, and the inputs that decided them (Export, layout, compute-site plan) are
referenced by their hashes (`inputs`), not restated as something to edit. Byte views of shared data appear only as
observed layouts. If a consumer starts editing records to steer generation, it has become a new IR; this is the line
to keep [inference].

Repository state [measured, tree of takakazu main `6b164d73e5a4`]: there is no `crates/` directory on main (the
crate of generated kernels was retired, #604), so there are no per-model manifests under `crates/`. What the
repository emits is the generation-test output above (manifest keys `model, state, fixtures, layers, cost, claims`;
35 claims), plus per-experiment `tested-claims.txt`, `ci.json` and `cost.json`.

Candidates (proposals, not decisions):

- Keep claims only in the scoped manifest and let the record point to it by hash [measured: enough for all G pairs].
- Make `logical.roots`/`requires` a hash of the Export only, if the checker is given the Export files [inference].
- Derive compute sites from the generated code (for example markers per realization) instead of trusting the
  generator report [inference].
- Bind execution claims to the hashes of the files they were measured on, so that a changed shader without new
  evidence shows as G (Q1) [inference, untested].

## 6. Limits and threats

- One author wrote fixtures, perturbations, rules and expected sets; the final 27/27 follows fixes made after
  seeing the run-1 failure.
- S trusts the generator report (`rust_decls`, `wgsl_decls`, `gpu_stages`, `fallback`); M3 is CPU by rule. A
  generator that misreports sites would not be caught.
- The G rule reads each claim's own status, scope, target, layer and build profile; it ignores the `further`
  supports of upstream `ManifestClaim` (the manifests here have none).
- The Rust reader is a line/brace scanner fitted to these fixtures, not a Rust parser (no macros, `cfg`, generics,
  trait impls, multi-line attributes). Re-exports are not recorded as aliases: `pipe::Gpu` appears as
  `pipe::gpu::Gpu`.
- Layout offsets are repr(C)-order predictions; for repr(Rust) only rustc knows them (§4).
- Error carried in a non-`Result` value (Bfb's `Ran::CpuAfterGpuError`) counts as 0 realization error layers.
- The closure fingerprint includes Lean names, so renaming a Lean helper would show as an L (value) change
  (untested). Only a Rust-side rename (P16) was tested.
- "Compute-site-only" is pure only when claims are stated per root (P12) and becomes {S, G} with per-stage claims
  (P14): the class depends on how the manifest is written [measured on invented manifests].
- `hand` file ownership was not exercised (the trees used contain no hand-written files).
- Manifests are invented; no GPU ran; the WGSL layout is from the specification only; M3/M4 inputs are unpublished.

## 7. Files

Proposed for a draft PR under `research/artifact-contract/`:

- `PREREG.md`, `PREREG-SHA256.txt`, `PREREG-TIME.txt`, `REPORT.md`, `REPORT-en.md`, `schema.json`
- `tools/record.py`, `tools/classify.py`, `tools/baseline.py`, `tools/make_inputs.py`, `tools/run.py`,
  `tools/layoutcheck.py`
- `plans/gpu-post.json`, `manifests/*.json` (9), `exports/*.json` (3)
- `records/*.json` (32 records + `A.MA.permuted.json`)
- `out/results.json`, `out/results-run1.json`, `out/results-run2.json`, `out/results-run3.json`, `out/run1.txt` …
  `out/run4.txt`, `out/diff-run1-run2.txt`, `out/layoutcheck.txt`, `out/hashcheck.txt`
- `layoutcheck/base.rs`, `type.rs`, `uniform.rs`, `neg-base.rs`, `mixed.rs`, `mixed8.rs`
- `fixtures/` (the 8 perturbed or generated trees, 268 KB) together with `x1tools/` (the unchanged X1 generator copy
  that made `fixtures/Bpost`)
