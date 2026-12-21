# Reading placement back from the files a generator wrote

This directory is research. Nothing here is placed, nothing on `main` builds on it, and no Layout
DSL, public API or product dependency is proposed. It tests one hypothesis left open by the study
of derived file placement: that the item names read back from files a real generator wrote can be
checked against the approved request and the expected placement *independently*. Base: `main` at
`e810e5f`. Product code is not changed.

Labels: [proof] Lean theorem, [exh] exhaustive over the stated finite set, [meas] measured on this
fixture, [code] code reading, [hyp] hypothesis. "Structure checked" = files read and compared;
"compiled" = rustc, wesl link and naga validation; "executed" = nothing here is executed (no test
runs, no GPU).

| File | What it is |
| --- | --- |
| `Fixture.lean` | A (`intent`), the Layout and its variants (`layoutOf`), the derivation of B (`place`, `requestOf`, a product `GenerationRequest`), the item texts, and the product `checkEnv` of B as a build-time check |
| `Gen.lean` | the research generator (`gen generate`), and `gen check-c`: the product `check` of a request built from an observed placement |
| `hand/` | the hand-written files of the fixture crate: `Cargo.toml`, `src/lib.rs`, `src/api.rs` |
| `readback/` | the target parsers (syn 2.0.119; wgsl-parse through wesl 0.6.0) and the WESL link (wesl 0.6.0, naga 30.0.2); every package and version in its `Cargo.lock` (83 registry packages) also occurs in `tests/generation/expected/Cargo.lock` |
| `run.py` | generation, mutants, read-back, comparisons, table |
| `PREDICTION.md` | the pre-registration (hash and time below) |
| `DESIGN.md` | design analysis (P1, P3, P2; code reading), which quotes this study's result |
| `lakefile.toml`, `lean-toolchain` | the Lake package; it requires `tests/generation` and evidentc by path |

## What comes from the real generator, and what is research

- **Real** [meas]: of the 11 items, 8 are printed by the real lowerings and printers, imported
  from the libraries `Reference` and `Constructs` of `tests/generation` and from
  `Evidentc.Target.Rust`/`Wgsl` (`xorshift32Rust`, `xorshift32Wgsl`, `ArrayState.nextRust`,
  `advanceRust`, `nextWgsl`, `advanceWgsl`, `GuardedDiv.rust`, `GuardedDiv.wgsl`); 2, the
  functions `xorshift32_next` and `gpu_seed_buffer`, are copies of templates in
  `tests/generation/Main.lean` (an exe root, which cannot be imported), as is the doc line of the
  step; 1, `seed_words`, is research text (simulated, a second contract glue of
  `Reference.stepContract`). Doc comments of the real generator other than the step's (for
  example the theorem line above `guarded_div_rem`) are not reproduced. `run.py` checks that
  every generated item, with the visibility step undone, occurs byte for byte as a substring of
  the concatenated output of seven real generator commands (`generate rust-api`, `rust-host`,
  `wesl`, `rust-fixture NAME`, `wesl-fixture NAME` for the two fixtures): **10 of 11 items do**
  (the 8 printed and the 2 template copies); `seed_words` does not.
- **Research, because the real generator has none** [code]: placement (the paths of
  `tests/generation` are fixed text of `generate.sh`), Rust module declarations (fixed text
  there too), and visibility (the Rust printers always print `pub fn`; `generate.sh` makes WESL
  functions `public` with sed). Here the generator applies visibility as a text step after
  printing, as `generate.sh` does for WESL.
- **The real manifest has no placement** [meas]: `tests/generation/expected/manifest.json` has the
  keys `claims, cost, fixtures, layers, model, state`; the only item names in it are the cost
  entries, `xorshift32_step` for `rust` and for `wgsl`, with no file. So method m1 on the real
  generator could compare only per-target name sets, and only of costed functions. The m1 here
  uses a research manifest (per file, the items written) to give m1 its best case.

## Artefacts and fixture

- **A** (hand-written, `intent`): 7 logical exports, 11 emissions. `xorshift32_step` (Rust and
  WESL, one logical export, same name and source; the WESL emission `enforcedBy` both glues),
  `xorshift32_next`, `gpu_seed_buffer` and `seed_words` (two contract glues of
  `Reference.stepContract`), `array_state_next` (Rust and WESL), `array_state_advance` (Rust
  internal, WESL public), `guarded_div_rem` (Rust internal in a private module, WESL internal).
  Per emission: role, visibility, `enforcedBy`, and for public emissions the public module path
  and the signature (Rust function type; WESL call shape). **A-min** is A without paths and
  signatures, which is what `Evidentc.GenerationRequest.Export` carries.
- **B** (derived): 3 prefix rules (`Reference` -> `prng`, `Constructs.ArrayState` -> `state`,
  `Constructs.GuardedDiv` -> `div`), 2 path templates, 2 item overrides that both send glue to
  `src/prng/host.rs`. Result: 7 source files plus `manifest.json`; the product `checkEnv` of B
  reports `[]` (a build-time check) [exh: this request].
- **C** (observed): per method, below. The generator writes C from B.

Hand-written and generated files are mixed: `src/lib.rs` declares the modules, `src/api.rs` is a
public API over the two internal Rust items.

## Methods

- **m1** the generator's manifest, compared with B and with A. Reads no source.
- **m2** regular expression `^\s*(pub(\(..\))?\s+)?fn NAME` (Rust) and `^\s*(public\s+)?fn NAME`
  (WESL) over every non-hand-written file; module path from the file path; target from the
  extension; the file list compared with B.
- **m3** syn over the Rust module tree reachable from `src/lib.rs`; wgsl-parse over every
  `.wesl` file under `src/shaders`; compared with B and A. **m3+P**: the product
  `GenerationRequest.check` of the request built from m3's names (sources, roles and
  `enforcedBy` looked up in A by name and target), against the directory listing.
- **m4** compiled: rustc compiles the crate with its hand-written files; a consumer written from
  A only coerces each public Rust emission at A's path to A's signature; each internal Rust
  emission is probed at every module path (the observed tree plus A's) and must be private there;
  a WESL entry written from A imports each public emission from the package `layout_fixture` and
  calls it per A's call shape, linked by wesl (visibility on) and validated by naga; each internal
  WESL emission is probed by an import (and a zero-argument call) from every WESL module path, and
  counts as hidden only if wesl fails to link with an error whose enum variant is a usage
  visibility or not-found error or a resolve file- or module-not-found error (the tool reports
  the variant, `readback/src/main.rs` `wesl_kind`). Any other outcome counts as reachable: a link,
  a naga error (wesl linked, so the import resolved), or another wesl error. Observed: U0 gives
  `usage-visibility` at `div` and `usage-not-found` elsewhere; the reachable case (I3, O11 at
  `div`) gives `naga-validate` (the zero-argument call has the wrong arity).
- **m5** combinations: m1 x m3 (manifest equals parsed files), m3 | m4.

## Results [meas]

D = detected, M = missed. One run (`python3 -I run.py out`, the last; see Limits), x86_64 Linux,
rustc 1.97.1.

| mutant | what | m1 | m2 | m3 | m3+P | m4 | m1xm3 | m3\|m4 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| U0 | unmutated control | pass | pass | pass | pass | pass | pass | pass |
| O1 | missing generated file `src/state.rs` | M | D | D | M | D | D | D |
| O2a | extra generated `src/state/extra.rs`, no `mod` names it | M | D | M | D | M | M | M |
| O2b | extra generated `src/shaders/extra.wesl` | M | D | D | D | M | D | D |
| O3 | missing export `array_state_next` (Rust) | M | D | D | M | D | D | D |
| O4 | duplicate export: `xorshift32_step` also in `src/state.rs` | M | D | D | M | M | D | D |
| O5a | changed output name, Rust internal `guarded_div_rem2` | M | D | D | D | D | D | D |
| O5b | changed output name, WESL `xorshift32_stp` | M | D | D | D | D | D | D |
| O6 | same file list, `seed_words` moved `host.rs` -> `prng.rs` | M | D | D | M | D | D | D |
| O7 | wrong target: `state.wesl` written as `state.wgsl` | M | D | D | D | M | D | D |
| O8 | visibility widened: `pub(crate)` -> `pub` `array_state_advance` | M | D | D | M | D | D | D |
| O9 | missing required glue `gpu_seed_buffer` | M | D | D | D | D | D | D |
| O10 | manifest vs output mismatch (manifest moves `seed_words`) | D | M | M | M | M | D | M |
| I1 | one of two overrides to `host.rs` missing, fed to derivation and generator | D | D | D | M | D | M | D |
| I2 | wrong prefix rule (`ArrayState` -> stem `div`), fed to both | D | D | D | M | D | M | D |
| I3 | visibility dropped by derivation and generator | D | D | D | M | D | M | D |
| O11 | post-hoc: visibility widened: WESL internal `guarded_div_rem` -> `public` | M | D | D | M | D | D | D |
| I4 | post-hoc: wrong override of internal Rust `guarded_div_rem` | M | M | D | M | D | M | D |
| I5 | post-hoc: wrong override of internal WESL `guarded_div_rem` | M | M | M | M | M | M | M |

Every pre-registered cell of this table (U0 to I3) came out as predicted. Two pre-registered
statements outside it did not (see Deviations).

Against B alone (item and file comparisons only; m3's "missing module file" errors, which come
from the hand-written `src/lib.rs`, are counted in the A-min columns instead), and with A-min
[meas]:

| mutant | m1/m2/m3 vs B alone | m1 A-min | m2 A-min | m3 A-min |
| --- | --- | --- | --- | --- |
| I1 | M / M / M | M | M | M |
| I2 | M / M / M | M | M | D (hand-written `mod state;` has no file) |
| I3 | M / M / M | D | D | D (A-min keeps visibility) |
| I4 | M / M / M | M | M | D (hand-written `mod div;` has no file) |
| I5 | M / M / M | M | M | M |

With A-min no consumer can be written (it needs paths), so m4 is not available. A consumer
written from B would agree with C by construction [hyp; not run].

### Why each miss

- **m1** misses O1 to O9 and O11: the manifest is written from B by the generator, not read
  from the files, so a change after writing (or a printer fault) is invisible to it. It sees I1 to I3 only
  through A's paths and visibility.
- **m2, m3** miss O10 correctly: the files are right, only the manifest is wrong.
- **m3** misses O2a: the extra file is not reachable from `src/lib.rs`, so it is not part of the
  crate for rustc either; only a directory listing (m2, m3+P's `unowned`) sees it.
- **m3+P** (product check) misses O1, O3, O4, O6, O8, O10, O11 and I1 to I5: it checks the
  request's own consistency and tree ownership, not agreement with B or A. A missing file or item is not a
  violation of a request that does not claim it; a name in two files of one target is allowed
  (`duplicateName` is per file); the product model has no visibility. It detects O2a and O7 as
  `unowned`, O2b, O5a, O5b as `notExportable` (a name not in A), and O9 as `missingEnforcer
  "src/shaders/prng.wesl" "xorshift32_step" "gpu_seed_buffer"`: the only method that names the
  missing glue as a broken enforcement link rather than a missing item.
- **m4** misses O2a (not compiled), O2b (wesl never loads a module nothing imports), O4 (a second
  copy in another module compiles; the consumer uses A's path), O7 (wesl's `FileResolver`
  falls back from `.wesl` to `.wgsl`, so the wrong extension links), O10, and I5 (an internal WESL
  item has no consumer path, and package visibility keeps it hidden wherever it is placed).
- **m1 x m3** misses O2a and every I: a generator that follows B writes files that agree with its
  manifest whatever B says.

## Can B and C be built from the same wrong information?

**Yes, and then the error is invisible to every comparison of C with B** [meas: I1 to I5, every
method vs B alone]. The generator consumes B, so C equals B up to generator faults (U0 and every I
pass m1 x m3). Comparing C with B checks *realization* (O1 to O9 and O11 are realization faults,
and m2/m3 catch all of them except O2a for m3), never the information B was derived from.

An input error is detected only where a fact is stated a second time, independently of the
Layout [meas]:

- A's public path and signature: I1, I2 under A-full, by m1 to m4. These are the user's statement
  of the public API; the override and the path say the same thing twice.
- A's visibility: I3, under A-full and A-min.
- Hand-written files: `src/lib.rs`'s `mod` declarations (I2, I4) and `src/api.rs`'s calls
  (O5a).
- Nothing, for a fact stated once: **I5** (the internal WESL `guarded_div_rem` sent to another
  file by a wrong override) is missed by every method, because A says nothing about where an
  internal item lives and nothing names its path. **I1 under A-min** is the same for a public
  item when A carries no path.

If B took public placement from A's paths (to remove the double statement), A's path would be the
only statement, and a wrong path in A would reach B, C and the consumer alike [hyp, by the same
argument; not run]. A itself is never checked: it is the reference.

So H holds for output faults and fails for input faults: read-back is independent of the
generator's self-report, not of the derivation.

## Limits of text read-back (m2) [meas, probes P1 to P11]

Probes appended to the generated `src/state.rs` and `src/shaders/state.wesl` (P10, P11 and the
unanchored regex were added after the pre-registration):

| probe | m2 line-anchored | m2 anywhere | m3 parse | m4 compile/link |
| --- | --- | --- | --- | --- |
| P1 `// pub fn` line comment | no | false report | no | absent |
| P2 `pub fn` inside `/* */` | false report | false report | no | absent |
| P3 `pub fn` line inside a string literal | false report | false report | no | absent |
| P4 `pub fn` in inline `pub mod inner {}` | at `state` (wrong path) | reported | at `state::inner` | present at `state::inner` |
| P5 `#[cfg(feature = "never")] pub fn` | reported | reported | reported, cfg not evaluated | absent |
| P6 `pub fn` from `macro_rules!` | missed | missed | missed | present |
| P7 `pub use ... as reexported_step` | missed | missed | missed (not an fn) | present |
| P10 `#[inline] pub fn` on one line | missed | reported | reported | present |
| P11 trailing `// pub fn` after code | no | false report | no | absent |
| P8 WESL `// public fn` | no | false report | no | absent after link |
| P9 WESL `@if(false) public fn` | missed | reported | reported, condition not evaluated | absent after link |

A regular expression is right on this generator's output only because the printers put every
item at the start of its own line, with no attribute before it, no nested module, no macro, no
cfg and no re-export [meas]. Any of those makes it report items that do not exist or miss items
that do, and the two regex variants trade one error for the other. The claim for m2 is therefore
limited to: output of these printers, as they print today. syn and wgsl-parse remove the
comment, string and nesting errors, but do not evaluate `cfg`/`@if` or expand macros, and see a
re-export as a `use`, not as an item at its public path; only the compile and link (m4) answer
"is this name reachable at this path".

The path comparison with A in m2/m3 assumes public path = file module path. A re-export (P7) or an
inline module (P4) breaks that; m4 does not depend on it.

## What the user must specify (on this fixture)

For these checks to have teeth, A must state, per logical export: emitted name, source, targets;
per emission: role, visibility, `enforcedBy`; for each public emission the public path and the
signature (without them there is no consumer, and I1 is invisible). The hand-written file list.
Placement of internal items needs no statement for the API to be right, and any statement of it
is checked only through hand-written callers or module declarations (I4) or not at all (I5). Not
shown to be minimal [hyp]: no field was removed one at a time.

## Deviations and changes after the record

- P1 and P8 were predicted "reports (false)" and P9 "reports" for m2; the line-anchored regex
  does not match a line that starts with `//` or with an attribute, so they are not reported. The
  unanchored variant (added afterwards) reports all three. Every other probe cell held.
- Against B alone, PREDICTION.md says every method misses I1 to I3 "except that m3 and m4 detect
  I2 through the hand-written `mod state;`". Observed: m1, m2 and m3 all miss I2 against B alone
  (`M / M / M`), and m4 was not run against B alone. The reason is accounting, not detection:
  the "vs B alone" column keeps only the item and file comparisons with B, and books m3's
  "missing module file for state" (which comes from the hand-written `src/lib.rs`) in the A-min
  column, where m3 detects I2. That accounting was defined after the record.
- Under A-min, PREDICTION.md says "m3 and m4 detect [I2] only through the hand-written
  `mod state;`". Observed: m3 does; m4 is "n/a" under A-min, because no consumer can be written
  without paths (PREDICTION.md itself says so for I1). PREDICTION.md also says a consumer "built
  from B ... passes"; that was not run (see above, [hyp]).
- Added after the record, without predictions: I4, I5, O11 (WESL visibility widening, an output
  mutant for the WESL probe, added after review), P10, P11, the unanchored regex column, and the
  `m3|m4` column (PREDICTION.md lists m5 "m3 + m4" with no predicted cells). The Rust probe set of
  m4 is wider than pre-registered: PREDICTION.md says "every public module path of A and the
  root"; run.py probes the module paths of the observed tree together with A's.
- The m3 tool's `@if` note was fixed (it matched no attribute) after the first run; it changes
  no detection (the first and second runs' details are identical).
- After review, the WESL probe of m4 classifies a probe by the wesl error variant instead of by
  a regular expression over the error text (which counted any text without the words
  `visib`, `not found`, `does not`, ... as reachable, and would have misread a reachable item
  whose call error contained one of them). The rerun changes no cell of any table; it adds the
  row O11.
- After review, five transitive crates of `readback/Cargo.lock` were pinned to the versions
  `tests/generation/expected/Cargo.lock` pins: `autocfg` 1.5.2 -> 1.5.1 and `indexmap` 2.15.0 ->
  2.14.2 with `cargo update --offline -p NAME --precise VERSION`; `serde`, `serde_core` and
  `serde_derive` 1.0.230 -> 1.0.229 by copying their version and checksum entries from that lock,
  because cargo refuses to select 1.0.229 (yanked) for `serde_core` through `--precise`. cargo
  then built with `--locked --offline`, verifying the checksums, and left the lock unchanged. The
  tool was rebuilt and every result above is from the rebuilt tool.

## Limits

- One fixture, one crate, two targets, 11 emissions; the tables are one run (the last; earlier
  runs gave the same cells for every mutant they had). Every D/M is a test [meas], not a
  guarantee. No theorem is added here.
- The placement step, module files, visibility step and manifest are research code; whether a
  product generator would print the same shapes is [hyp].
- m4 uses rustc directly (no cargo), warnings allowed; it does not run the code. The Rust probe
  reads only rustc's exit code. The WESL probe reads the wesl error variant; that these variants
  mean "not visible at that path" is read from wesl 0.6.0's `error.rs` [code], and the reachable
  case is seen only as `naga-validate` (I3, O11).
- The product check is applied to C with names looked up in A (`has` = A's sources), not to the
  Lean environment.

## Reproduce

```bash
export PATH=$HOME/.elan/bin:$PATH
(cd tests/generation && lake build Reference Constructs generate)
cd research/layout-readback && lake build
(cd readback && RUSTUP_TOOLCHAIN=1.97.1 cargo build --release --locked)
python3 -I run.py out
```

Run from the repository root. Needs the rustup toolchain 1.97.1 and, for the first cargo build,
access to crates.io (or the crates in the local cargo cache). From a clean worktree the four
steps took about 10 minutes in one independent reproduction on x86_64 Linux [meas]. `out/` is
not committed; the tables above are the record.

## Pre-registration

| file | sha256 | recorded at (UTC) |
| --- | --- | --- |
| `PREDICTION.md` | `fd30d4a18396ecc10ff2c2edd1a9a9a323f07c2861a232632891e29db299ad10` | 2026-12-21T07:50:30Z |

`PREDICTION.md` was written before any other file of this directory and before anything was
generated or checked; it was not changed afterwards. The time is self-reported.
