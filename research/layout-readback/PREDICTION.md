# Pre-registration: reading placement back from files a real generator wrote

Recorded at 2026-12-21T07:50Z (UTC, self-reported), before any file of this directory other
than this one existed, before any fixture was generated and before any check was run. Base:
`main` at `e810e5f`. Nothing here changes product code.

## Hypothesis under test

H: item names read back from the files a real generator wrote can be checked against the
approved request and the expected placement independently of the generator and of the
derivation of the placement.

Expected outcome (what this study predicts it will find): H holds only in part.

- H-out (predicted to hold): read-back from the files (m2, m3) and a compile plus consumer build
  (m4) are independent of the generator's self-report (m1), so they detect output faults that
  the manifest cannot see.
- H-in (predicted to fail): when wrong information feeds both the derivation of the expected
  placement B and the generator that writes C, then B and C agree, every method that compares
  C with B is silent, and an error is seen only where A (the hand-written logical request) or a
  hand-written file states the same fact a second time.

## Artefacts kept apart

- A: the logical Exports written by hand (name, source, targets; per target role, visibility,
  `enforcedBy`; for public emissions the public module path and the signature). A second
  variant, A-min, drops the public module paths and signatures (the information that
  `Evidentc.GenerationRequest.Export` carries has no placement).
- B: the expected placement derived from A by a minimal Layout (longest Lean-name prefix rule
  per unit, path templates per target, item overrides keyed by (name, target)), as a
  `GenerationRequest`.
- C: the placement observed in the files written, per method.

## Fixture (planned)

One Rust crate `layout_fixture` with WESL modules under `src/shaders`. Hand-written:
`Cargo.toml`, `src/lib.rs` (declares `pub mod prng; pub mod state; mod div; pub mod api;`),
`src/api.rs` (calls the internal items). Generated: `src/prng.rs`, `src/prng/host.rs`,
`src/state.rs`, `src/div.rs`, `src/shaders/prng.wesl`, `src/shaders/state.wesl`,
`src/shaders/div.wesl`, `manifest.json`. Exports: `xorshift32_step` (Rust and WESL, one
logical export, same name), `xorshift32_next`, `gpu_seed_buffer` and `seed_words` (two contract
glues of `Reference.stepContract`, both moved to `src/prng/host.rs` by two item overrides),
`array_state_next` (Rust and WESL), `array_state_advance` (Rust internal, WESL public),
`guarded_div_rem` (Rust internal in a private module, WESL internal). Function bodies come from
the real lowerings and printers (`Reference`, `Constructs`, `Evidentc.Target.*`), imported by a
research Lake package. Expected limits: the real generator has no placement step (its paths
are fixed text of `generate.sh`), no visibility control (the Rust printers print `pub fn`;
`generate.sh` adds WESL `public` with sed), and its manifest lists no file placement; those
parts are research code here, labelled as such.

## Methods

- m1: the generator's own manifest (per file, the items it wrote), compared with B and A; reads
  no source.
- m2: text read-back by regular expression over every non-hand-written file of the tree
  (`fn NAME` with `pub`/`pub(crate)`/`public`), module path from the file path, target from the
  extension; compared with B and A, and the file list with B plus the hand-written list.
- m3: target parsing: syn 2.0.119 over the Rust module tree reachable from `src/lib.rs`
  (following `mod` declarations), wgsl-parse (through wesl 0.6.0) over every `.wesl` file
  under `src/shaders`; compared with B and A. m3+P: the product `GenerationRequest.check`
  applied to the request built from m3's observations (sources, roles and `enforcedBy` looked up
  in A) with the tree from the directory listing.
- m4: rustc compiles the crate (with its hand-written files) and a consumer generated from A
  (each public Rust emission referenced at A's path and coerced to A's signature; each internal
  Rust emission probed at every public module path of A and the root, each probe required to
  fail); a WESL link entry generated from A (each public WESL emission imported from the
  package and called per A's signature) linked with wesl 0.6.0 (visibility on) and validated
  with naga 30.0.2, and one negative import probe per internal WESL emission.
- m5: combinations: m1 x m3 (manifest equals parsed output), m3 + m4.

"Detected" means the method reports at least one discrepancy (or a failed build or probe).

## Predictions, A with public paths (A-full)

| mutant | what | m1 | m2 | m3 | m3+P | m4 | m1 x m3 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| U0 | unmutated control | pass | pass | pass | pass | pass | pass |
| O1 | `src/state.rs` deleted | M | D | D | M | D | D |
| O2a | extra `src/state/extra.rs` with a `pub fn`, declared by no `mod` | M | D | M | D (unowned) | M | M |
| O2b | extra `src/shaders/extra.wesl` with a `public fn` | M | D | D | D | M | D |
| O3 | `array_state_next` removed from `src/state.rs` | M | D | D | M | D | D |
| O4 | `xorshift32_step` copied into `src/state.rs` | M | D | D | M | M | D |
| O5a | Rust internal `guarded_div_rem` printed as `guarded_div_rem2` | M | D | D | D | D (hand-written caller) | D |
| O5b | WESL `xorshift32_step` printed as `xorshift32_stp` | M | D | D | D | D (link) | D |
| O6 | `seed_words` moved from `src/prng/host.rs` to `src/prng.rs`, same file list | M | D | D | M | D (consumer path) | D |
| O7 | `src/shaders/state.wesl` renamed `state.wgsl` (wrong target) | M | D | D | D (unowned) | M (wesl falls back to `.wgsl`) | D |
| O8 | `pub(crate) fn array_state_advance` widened to `pub fn` | M | D | D | M | D (negative probe) | D |
| O9 | required glue `gpu_seed_buffer` removed | M | D | D | D (missingEnforcer) | D | D |
| O10 | manifest moves `seed_words` to `src/prng.rs`, files unchanged | D | M | M | M | M | D |
| I1 | override of `seed_words` dropped (one of two overrides to `host.rs`), fed to derivation and generator | D (vs A path only) | D (vs A only) | D (vs A only) | M | D (consumer path) | M |
| I2 | prefix rule of `Constructs.ArrayState` given stem `div`, fed to both | D (vs A only) | D (vs A only) | D | M | D | M |
| I3 | visibility dropped by the derivation and the generator (all public) | D (vs A only) | D (vs A only) | D (vs A only) | M | D (negative probes) | M |

M = missed, D = detected. Against B alone, every method is predicted to miss I1, I2 and I3,
except that m3 and m4 detect I2 through the hand-written `mod state;` of `src/lib.rs`.

## Predictions, A-min (no public paths)

I1: m1, m2, m3 miss; m4 cannot be built from A-min (a consumer needs paths); built from B it
passes. I2: m1, m2 miss; m3 and m4 detect only through the hand-written `mod state;`. I3:
detected by m1 to m3 (A-min keeps visibility).

## Text read-back probes (m2 vs m3 vs m4)

| probe | m2 regex | m3 parse | m4 compile |
| --- | --- | --- | --- |
| P1 `pub fn` in a line comment | reports (false) | no | no |
| P2 `pub fn` inside a block comment on its own line | reports (false) | no | no |
| P3 a line `pub fn ...` inside a multi-line string literal | reports (false) | no | no |
| P4 `pub fn` in an inline `pub mod inner { }` | reports at the file's path (wrong path) | at `::inner` | at `::inner` |
| P5 `#[cfg(feature = "never")] pub fn` | reports | reports, with the cfg not evaluated | absent |
| P6 `pub fn` produced by `macro_rules!` | not reported | not reported | present |
| P7 `pub use` re-export | not reported | not reported as a fn | present at the re-export path |
| P8 WESL `public fn` in a comment | reports (false) | no | no |
| P9 WESL `@if(false) public fn` | reports | reports, condition not evaluated | absent after link |

## Refutation

H-out is refuted if m2 or m3 misses an output mutant O1 to O9 predicted D, or detects U0. H-in
is refuted (and H supported for input errors) if a method that compares C with B detects I1 or
I3, or if any method detects I1 under A-min. Any cell that differs from the tables is recorded
as a deviation, with the observed value, not silently corrected.
