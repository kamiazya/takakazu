# The profile applied to Rust, WGSL and the deferred Go candidate

Fragment for all three: the `u32` families `Ir.Program` and `Ir.ArrayProgram`, claiming `u32`
only. Rust and WGSL at `72b0559`; Go from the third-target probe
([#378](https://github.com/kamiazya/takakazu/issues/378), branch `research/third-target-probe` at
`ca47f44`, based on `05e2bd9`; `Evidentc/` and `std/` are unchanged between `05e2bd9` and
`72b0559`, so its shared-IR evidence is not stale) and the readiness record on
[#677](https://github.com/kamiazya/takakazu/issues/677). Evidence details and labels are in
`INVENTORY.md`. The same rows are encoded as `rustU32`, `wgslU32`, `goU32` in `Lifecycle.lean`,
whose `rust_gaps`, `wgsl_gaps`, `go_gaps` compute the gap lists below (the transcription is
assumed; the arithmetic is checked).

| Condition | Rust | WGSL | Go (deferred) |
| --- | --- | --- | --- |
| capability | met: `Backend` capability table (`Backend/Capability.lean`) | met: same | **unmet**: `Backend.Target` is closed; only `goOpenAdapter`, without a capability table (#677 row 3, #374) |
| shared contract | met (proven): `rustChecked`, `Checked` | met (proven): `wgslChecked` | met (proven): `goCheckedE`, `goChecked` with unchanged `Checked`/`CheckedE` |
| refusal | met (proven): `Diagnostic.kind_*`, `rustChecked_rejects` | met (proven): `wgslChecked_rejects`, `wgslNativeRotation_flagged` | met (proven): `rotProg_capability`, `loopProg_capability`, `xorshift40_refused` |
| lowering proof | met (proven, relative to assumed AST semantics): `Ir.Program.toRust_eval`, `Ir.ArrayProgram.toRust_eval`, `toRustInPlace_run` | met (same caveat): `toWgsl_eval`, `toWgslInPlace_run` | met (same caveat): `Probe.Go.toGo_eval`, `toGoArray_eval` |
| non-vacuity | met (proven): `rustChecked_acceptsSome` | met (proven): `wgslChecked_acceptsSome` | met (proven): models 1 and 2 accepted (`Probe/Go/Models.lean`) |
| toolchain validation | met (tested): `tests/ir-fuzz`, rustc 1.97.1 `-D warnings`, 8000 rounds per pull request | met (tested): `tests/ir-fuzz`, naga-cli 30.0.2 | **unknown**: three programs through `go build`/`go vet`, no printer fuzz (a sample; #677 row 5) |
| independent oracle, executed | met (tested): `tests/conformance-harness`, splitmix64 `check_vectors.py` from the reference C code, required job | **unknown**: the CI run (`records/lavapipe.json`, Mesa 26.2.4) compares with the Rust output and Lean vectors only (target agreement, #377); the run against a native `u64` implementation (`records/splitmix64.json`) was by hand on Mesa 25.2.8, not the current environment | **unknown**: 1088 Rust oracle rows and 10^6 random inputs agree (tested once, go1.24.7, linux/amd64), but no shared conformance adapter runs them and no check binds the run to an identity (#677 rows 5 and 7) |
| negative controls | met (tested/proven): `mutants.py`, `check-generated.sh` modes, `Backend/Negative.lean` | met: `wesl-mutants.py` (lavapipe), `wgsl-shift32`, `wgsl-rem0` | **unknown**: the seven controls of #378 ran once (Lean ones proven); the Go runs are unbound as above |
| consumer benefit | **unknown** (assumed met): project scope in `README.md` and the maintainer's decision on #604, a project-level statement, not a per-fragment attestation | **unknown** (assumed met): same | **unknown**: no consumer identified (#677 row 9); an agent's reading only |
| dependencies, licensing, security, maintenance | **unknown** (assumed met): pinned rustc, `Cargo.lock`, `tests/library/boundary.py`, `OUTPUT-EXCEPTION.md`, `SECURITY.md`; no per-fragment maintainer attestation | **unknown** (assumed met): wgpu/wesl/naga pinned; same | **unknown**: costs not measured beyond adapter size (655 lines) |
| float semantics, contraction | not applicable (`u32` only) | not applicable | not applicable; `f32` must be refused (#677 row 8) |
| refinement boundary | not applicable (no refined parameter claimed) | not applicable | not applicable unless refined parameters are exposed (#677 row 2) |
| declared failure | not applicable (not claimed) | not applicable | not applicable to this fragment; needed only to decide H1 model 2 of #378 (#677 row 1) |
| coverage record (support) | **unknown**: no feature matrix (#627 open) | **unknown**: same | — |
| compatibility (support) | **unknown**: none before 0.1; #519 open | **unknown**: same | — |
| execution on stated environments (production) | met for x86_64 Linux CPU (tested, CI); other architectures unknown | **unknown**: lavapipe only; physical GPUs never run (#674) | — |

## Outcomes

| | Admission | Support | Production |
| --- | --- | --- | --- |
| Rust `u32` | 2 gaps: consumer benefit, maintenance (no per-fragment attestation) | + coverage record, compatibility | the same 4 gaps (execution met for x86_64 Linux only) |
| WGSL `u32` | 3 gaps: independent oracle (current), consumer benefit, maintenance | + coverage record, compatibility | + execution on a physical GPU |
| Go `u32` | 6 gaps: capability, toolchain validation, independent oracle, negative controls (the last three: shared conformance and evidence binding), consumer benefit, maintenance | — | — |

## H2

Rust and WGSL cannot be reported *supported* from recorded evidence at `72b0559`: the judged
conditions (consumer benefit, maintenance) rest on project-level statements, not on a recorded
per-fragment attestation, so they are unknown (assumed met); the criteria for public support
ask for a coverage record and a compatibility statement that do not exist; and WGSL's only
executed comparison with an independent oracle is not current. The technical admission
conditions of Rust are all met. These are
recorded as gaps. No criterion was relaxed, and no condition was given a backend-specific
exception. The existing support commitments are not changed by this result; they rest on the
project scope and #604, not on this draft profile.

## Go: next review trigger and blockers

Consistent with #677: **continue deferral**.

- Blockers: an open backend interface with a capability table for a third target (#374; the
  capability row); shared conformance (#377): toolchain validation beyond three programs, a
  printer fuzz, and the oracle and controls run through the shared adapters; evidence binding
  with fail-closed revalidation (#674); then a stated consumer and a maintainer's cost and
  maintenance attestation (#677 row 9).
- Not blockers for this fragment: declared failure (#360) and refined inputs (#302), unless the
  fragment claims them; float contraction (only if `f32` is proposed).
- Next review trigger: an admitted declared-failure fragment from #360 (to re-test H1 model 2 of
  #378 as registered) or an open backend interface from #374, whichever comes first. A Go
  toolchain change alone does not trigger a review.
- Agreement with #677 on declared failure: #360 is not applicable to admission of a `u32`
  fragment that claims no failure; it blocks the re-decision of #378's H1 model 2.
- Difference from #677 (granularity): #677 has one row for shared conformance and one for
  evidence binding, each "partly met". This profile splits them over toolchain validation,
  independent oracle and negative controls, with binding expressed as freshness. The stricter
  reading is used: the Go runs, recorded in the probe's README and logs but bound by no check
  that fails on drift, count as not fresh, so oracle and controls are unknown rather than met
  (`unbound` in `Lifecycle.lean`). The Lean proofs (lowering, refusals) stay fresh: `Evidentc/`
  and `std/` are unchanged since the probe's base.
