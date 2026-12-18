# P2 pre-registration: a record of generated artefacts, and classifying a regeneration

Research only. Issue: "A regeneration cannot be classified as a logical API, physical API, internal-only,
compute-site-only or guarantee change" (#763). Direction: maintainer decisions 8, 9, 10 and 12 on #761.
Nothing here is an Evidentc output or a production format.

Written before any generator, classifier, perturbation or comparison of this experiment was run. Done before
this file: reading the X1 and M3 outputs (`x1/gen/*`, `x1/out/pipe.jsonl`, `m3/work/m4/*`, `m3/out/m4/*`),
the variants' Lean diffs, and four upstream files at takakazu main `6b164d73e5a4`
(`tests/generation/expected/manifest.json`, `Evidentc/Claim.lean`, `Evidentc/Report.lean`,
`Evidentc/Fingerprint.lean`). No record was produced, no pair compared.

## 1. Record schema hypothesis (H-min)

A record `p2-artefact-record/0` (one JSON file per regeneration) with five parts is enough to classify the
pairs below, and none of its parts copies a claim of the scoped assurance manifest (#604):

1. `logical`: Export roots and required claims (from the Export file, #754 format plus a provisional
   `requires` map, see §3); per root the Lean type fingerprint; per root the closure value fingerprint (SHA-256
   over the sorted `name, fp_type, fp_value` of the runtime closure from the dump, following edges whose follow
   flag is true); per API structure the constructor type fingerprint.
2. `guarantee`: a reference (path, SHA-256) to the scoped assurance manifest. Claims are read from there, not
   copied.
3. `realizations`: per Lean declaration emitted, the set of compute sites (`cpu`, `gpu`), and the device
   segments (runs of consecutive GPU stages), from the plan and the generator report.
4. `physical`: the supported API as Rust items (path, kind, normalized signature without parameter names,
   `async` or blocking, device-handle parameter, error layers split into model layers and realization layers,
   enum variants, struct fields), the required resources (device kind, backend features), and, separately,
   `accessible_not_supported`: every other `pub` item. Supported = Export roots + API types (the generator's
   `api`) + the runtime items that the runtime text declares as supported (`Gpu`, `Gpu::new`, `GpuError`, and
   `Ran` when a fallback is planned). `#[doc(hidden)]` and names play no role in this set.
5. `files`: path, SHA-256, owner (`gen:model` = printed from Lean, `gen:runtime-text` = fixed text copied by
   the generator, `gen:build` = generated Cargo.toml, `hand`), role. `layouts`: shared data layouts (host: Rust
   type, repr, size, align, field offsets, endianness; device: WGSL type, size, align by the WGSL rules), each with
   its boundary (`api` = a consumer sees it, `internal` = both sides in the same generated crate). `dependencies`:
   external crates per generated crate with version requirement, features and `optional`.

A free-text `generator_note` may be present; the classifier must never read it.

## 2. Classes and decision rules (fixed now)

A pair (old record, new record) gets a set of classes. Lists are compared as sets (order-free).

- **L, logical-API break**: Export roots differ, or required claims differ, or a root's Lean type fingerprint
  differs, or a root's closure value fingerprint differs (subreason `value`), or an API structure's constructor
  fingerprint differs (subreason `type`).
- **P, physical-API break**: the supported items differ (added, removed, path, normalized signature, async,
  device parameter, error layers, enum variants, struct fields), or required resources differ, or external
  dependencies of a crate holding supported items differ (added, removed, version, features, optional), or a
  shared layout with boundary `api` differs.
- **S, compute-site change**: the realization map (declaration -> site set) or the segments differ.
  The issue's "compute-site-only" is the pair whose set is exactly {S}.
- **G, guarantee change**: in the referenced manifests, the claim id set differs, or for an id the status,
  scope, target, layer or build profile differ. Evidence text alone is not G (it is reported as a note).
  If the Export has `requires`, unmet requirements are listed as a diagnostic.
- **I, internal-only**: none of L, P, S, G, but some file hash, the file list, `accessible_not_supported`, an
  `internal` layout, the crate graph or the layout assignment differs.
- **{} (no change)**: none of the above.

## 3. Provisional inputs (made for this test; not evidence)

Assurance manifests in the claim format of `tests/generation/expected/manifest.json` (`claim, target, layer,
status, evidence, scope`). Their content is invented for classification and is **not** a claim about the code.

- `MA` (X1 A, D): `pre_zero` (shared/model/proven, `Pipe.pre_zero`); `cpu_matches_reference` (rust/execution/
  tested, scope "Pipe.normalize on 307 sampled cases and one 70000-element input, rustc host").
- `MB` (X1 B, Bfb, F, Bpost, Bwrong; root style): `pre_zero`; `normalize_matches_reference` (wesl/execution/
  tested, scope "Pipe.normalize on 307 sampled cases and one 70000-element input, software Vulkan, integers
  only").
- `MBs-B` / `MBs-F` (stage style): `MB` plus one claim per GPU stage, `wgsl_<stage>_matches_model`
  (wesl/execution/tested): B has `kernel`; F has `pre` and `kernel`.
- `MS` (M3 shop): `apply_rate_zero` (shared/model/proven); `shop_vectors` (rust/execution/tested, 5 tests).
- Export with requirement: `{"roots": [...], "requires": {"<claim>": "tested"}}`. `requires` is a provisional
  extension (the #754 research format has only `roots`).

## 4. Pre-registered pairs (expected sets)

Sources: X1 fixtures A, B, Bfb, D, F, Bwrong (`x1/gen`), M3 layout B base and M4 full regenerations
(`m3/work/m4/<change>/fullB`, dumps `m3/out/m4/<change>.full.jsonl`, base dump `m3/out/shop.jsonl`), M3 A and C
(`m3/gen`). Hand perturbations are made by a script on copies, exactly as described.

| id | old -> new | manifests | expected |
|---|---|---|---|
| P01 | M3 B base -> M4 `sig` B | MS, MS | {L, P} |
| P02 | M3 B base -> M4 `type` B | MS, MS | {L, P} |
| P03 | M3 B base -> M4 `pubbody` B | MS, MS | {L} |
| P04 | M3 B base -> M4 `priv` B (private `roundDown` body; changes `total`'s value) | MS, MS | {L} |
| P05 | X1 A, Export `roots` only -> same files, Export with `requires: {cpu_matches_reference: tested}` | MA, MA | {L} |
| P06 | M3 A (Export ALL, crate `shop`) -> M3 C (Export E, crate `shop_min`) | MS, MS | {L, P} |
| P07 | X1 A -> X1 B | MA, MB | {P, S, G} |
| P08 | X1 A (layout single, crate `pipe`) -> X1 D (layout shared, crate `pipe_core`) | MA, MA | {P} |
| P09 | X1 B -> X1 Bfb | MB, MB | {P, S} |
| P10 | X1 B -> hand: `pub fn new()` of `Gpu` becomes `pub async fn new()` (blocking calls left as text) | MB, MB | {P} |
| P11 | X1 B -> hand: wgpu feature `"vulkan"` replaced by `"metal"` in Cargo.toml and `Backends::VULKAN` by `Backends::METAL` in gpu.rs | MB, MB | {P} |
| P12 | X1 B -> X1 F | MB, MB | {S} |
| P13 | X1 B -> Bpost, generated now by a copy of `x1gen.py` with plan `{"name":"gpu-post","realize":{"Pipe.post":"gpu"},"fallback":"none"}`. If x1gen rejects the plan, P13 becomes F -> B (reverse of P12). | MB, MB | {S} |
| P14 | X1 B -> X1 F | MBs-B, MBs-F | {S, G} |
| P15 | M3 B base -> M4 `layout` B2 (`net`, pub-but-not-API, moves to `shop_billing` and becomes private) | MS, MS | {I} |
| P16 | X1 A -> hand: Rust name `rot13` -> `rotl13` in lib.rs (definition and use) and in the report's placement; Lean unchanged | MA, MA | {I} |
| P17 | X1 B -> hand: `run_segment` -> `run_stages` in gpu.rs and its call in lib.rs | MB, MB | {I} |
| P18 | X1 A -> same files | MA -> MA with `cpu_matches_reference` status `tested` -> `assumed` | {G} |
| P19 | X1 B -> same files | MB -> MB with `normalize_matches_reference` scope + ", input lengths 0..64 only" | {G} |
| P20 | X1 A -> same files | MA -> MA plus `validate_rejects_f` (shared/model/proven) | {G} |

Negative controls (each must give exactly the expected set):

| id | what | expected | fails if |
|---|---|---|---|
| N1 | physical change presented as internal-only: X1 B -> hand: `GpuError` gains a variant `Timeout` (gpu.rs only); the new report carries `generator_note: "internal-only: runtime text refactor"` | {P} | P missing |
| N2 | dropped claim: X1 B, same files; Export with `requires: {normalize_matches_reference: tested}` on both sides; MB -> MB without `normalize_matches_reference` | {G}, and the unmet requirement listed | G missing or no unmet diagnostic |
| N3 | renamed non-API helper: M3 B base -> hand: `apply_rate` (pub in `shop_common`, not API) -> `apply_rate_q10`, definition and every use | {I} | P or L reported |
| N4 | reordered lists: the record of X1 A vs the same record with `files`, `placements`-derived lists, dependency lists and object keys permuted by a script (seed 7); files identical | {} | anything reported |
| N5 | proof-only change: M3 B base -> M4 `proof` B | {} | anything reported |
| N6 | unused definition changed (`legacyFee`, outside Export E): M3 B base -> M4 `unused` B | {} | anything reported |
| N7 | `#[doc(hidden)]` added to supported `total` (M3 B, hand) | {I}, plus an aid lint "supported item hidden" | P reported, or no lint |

Limit probe (reported apart, not in precision): Q1, X1 B -> X1 Bwrong (operands swapped in the WGSL only).
Predicted classifier output {I}: the record classifies interfaces, not correctness; with an unchanged
manifest the defect is invisible to it.

## 5. Measures and criteria

- H-cls: on P01-P20 and N1-N7 (27 pairs), precision and recall per class = 1, and every control passes.
  Refuted if any class has precision or recall below 1 or a control fails. Reported per class with counts.
- H-base: a naive baseline without the record (pub-surface diff over all `.rs` files, Cargo.toml diff, file
  diff; outputs only P, I or {}) is predicted to misclassify at least N2 (gives {}), N3 and P17 (gives P).
  If it classifies all controls correctly, the controls have no discriminating power (reported as such).
- H-layout: for M3 `Price`, the record's host size/align/offsets (computed from field types) equal rustc's
  (`size_of`, `align_of`, `offset_of!` checked by const assertions with `rustc +1.97.1 --emit=metadata`):
  base 8/4/(0,4), `type` 12/4/(0,4,8). X1 uniform: host `[u32; 4]` 16/4, WGSL `vec4<u32>` 16/16 (WGSL rule,
  not executed); the record flags the align difference as harmless for a byte copy (code reading).
- H-dep: CPU-only artefacts (no `gpu` site) have no `wgpu` in any dependency list (checked on every record).
- Determinism: generating each record twice gives byte-equal JSON.
- Aid check (decision 12): count `accessible_not_supported` items with and without `#[doc(hidden)]` per fixture.

Evidence levels used in the report: measured (run here), code/text reading, spec reading, inference.
Threat noted now: one author wrote fixtures, rules and expected sets; the Rust signature reader is a
fixture-specific text reader, not a Rust parser.
