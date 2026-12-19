# F1: frontend approaches A, B and C′ on the accept/reject corpus

Research only. Nothing here is adopted, committed or pushed. This is the F1 experiment of the frozen
pre-registration `../PREREG.md` (sha256 `686acdc9…0981`, unchanged at the end of this run).
It covers H1.1–H1.5, the corpus of §3 and the criteria of §2.

**Revision 1 (after the independent review, verdict "accept after fixes").** The changes are listed
in "Review revisions" at the end. A re-review is still required by §5 before publication.

## Pins and environment

- Approach code: `kamiazya/takakazu` branch `research/lean-native-frontend`, fetched
  `FETCH_HEAD = a5f3a246279d3566787b9880b26b18ea671a9bdf`. This is the expected commit. It was
  extracted with `git archive` into `base/`.
- evidentc: the sources of `../../p1/.lake/packages/evidentc` (main `6b164d7`), as a byte-identical
  vendored subset in `vendor/evidentc` (deviation D1; hashes in `out/vendor-sha256.txt`).
- Lean v4.36.0, Lean core only (no Mathlib). x86_64 Linux, 4 CPUs, 16 GB RAM.
- Every lake and lean run was under `ulimit -v 8388608`, one at a time.
- Reproduce: run `tools/reproduce.sh`. It rebuilds the package, because `.lake` was deleted to free
  disk space, and then regenerates every table below.

## Evidence labels

- **kernel-decided**: a declaration was added and its theorem was checked by the kernel during the
  run.
- **proof**: a theorem written for F1 and checked by the kernel. These are the bridge, registry and
  realization theorems in `h13/`.
- **measured**: a recorded, re-runnable run, with its log in `out/`.
- **code reading**: read from the cited file.
- **inference**: the author's reading. It is never a guarantee.

The corpus is finite. No result below extends beyond the listed inputs.

## Verdicts (refuted first)

| Hypothesis | Verdict | Decisive evidence | Label |
|---|---|---|---|
| H1.1 rejection safety | **Refuted** | Under the corpus, C′ accepts two core reject instances: R-08 (`implemented_by` on the spec, no contract) and R-09 `lit` (`x + BitVec.ofNat 32 sorry`). C′ also rejects A-01, which A accepts: shifts and rotations by a constant `Nat` are not registered, as already recorded in phase 2 N7 (`base/LeanNativeFrontend/Models.lean` around lines 286–297, `shl3`: "A shift by a constant `Nat` is not registered"). A and B accept the same two reject instances. How far each false accept reaches is split below. | measured; the accepted declarations are kernel-decided |
| H1.2 semantic retention | **Refuted** | C′ keeps no source position for any node. Its outputs are `Expr`s from the environment, and every refusal points at the frontend command. C′ identifies the instance by `Expr` identity with a registered theorem's statement, not by constant name plus a defeq check. The defeq-but-non-standard R-04 is refused. Type and instance arguments survive only in the certificate, through the statements of the registered theorems. They do not survive in the data (`Frontend.Model`). The clause "A loses at least one" holds: A keeps a two-valued tag (`Inst.std`) and nothing in its certificate. | measured (`#f1_report`); code reading |
| H1.4 diagnostics | **Refuted** | Falsifier clause "any reject item gives no range": triggered by R-08 and R-09 `lit`. Both are accepted, so neither gets a refusal or a range. Post-hoc observation, not the falsifier: all 65 rejections point at the frontend command line (`out/corpus-results.tsv`, column `range_class`), never at the offending sub-term, and R-06 `ax` is rejected by the code generator with no refusal kind. The capability messages do name the sub-term as pretty-printed text. | measured |
| H1.3 extension cost | **Not refuted** against the pre-registered falsifier ("C′ needs trusted-frontend edits to add a realization"): C′ needed 0. | Post-hoc observation: the comparative clause ("…but needs edits to `Exp`/`Translate` under A") failed, because A and B also needed 0. The realization unit, as built here (a new Lean definition plus a theorem, run through the unchanged frontend), **cannot separate the approaches by construction**: the frontend is not involved in the binding, and the file is the same apart from the command name. For adding an operation and a type, the old result (A ≤ C) holds, and B is the cheapest. | measured (diffs of edits that build and pass their tests); proof (the edits' theorems) |
| H1.5 cost | **Not refuted** | C′/A median wall time is 1.007, and median peak RSS is 1.001 (5 runs each). The reviewer's reproductions gave 0.964 / 1.001 (while another build ran) and 1.003 / 1.001, measured while another build was running. Import loading dominates both. | measured |

### The false accepts: frontend only, or the whole pipeline

The pipeline here is frontend → Lean warnings → `#print axioms` / check-axioms → `Model.toChecked` → `toRust?` → printed Rust.
Probe: the reviewer's `tools/gate_probe.lean` (copied from `../f1-review/probe/Gate.lean`, with a two-line header; line numbers in the log are 2 more than in `Gate.lean`), run on C′, log `out/gate-probe.log` (measured).

| Instance | Frontend (corpus scoring) | Rest of the pipeline | Class |
|---|---|---|---|
| R-09 `lit` (core) | accepted | Lean warns "declaration uses `sorry`" at the frontend command. `#print axioms` lists `sorryAx`. check-axioms rejects it: code reading of `scripts/check-axioms.py` (`sorryAx` is never accepted); not run. `#eval` emission aborts ("depends on the 'sorry' axiom"). | **frontend only**: caught downstream by existing checks |
| R-08 (core) | accepted | Axioms `[propext, Quot.sound]`. The emitted Rust is `x.wrapping_add(x)`, which matches the kernel-checked claim (the kernel value `x + x`). The compiled Lean `spec8 5` gives `15#32`, because `implemented_by` runs `x * 3`. | **frontend false accept under the corpus.** Across the pipeline the output agrees with the claim. It differs only from the compiled Lean, so it matters only if the compiled Lean is used as the oracle. |
| R-06 `opqlit` (post hoc, diagnostic; **not counted**) | accepted | Axioms `[propext, Quot.sound]`. The emitted Rust is `x.wrapping_add(0u32)`: the literal is `BitVec.ofNat 32 secretOpaqueNat`, and the printer evaluates it through the compiled default of the `opaque` (0), a value the kernel does not know. No warning, axiom audit or lowering check catches it. | **whole-pipeline false accept**: emitted code whose literal is not determined by any kernel-checked statement |

`opqlit` was added after the first run (D6), so it stays out of every count and verdict above.

### H1.1 and H1.4: item × approach

The scoring rules were fixed in `corpus/RULES.txt` before the first run. Its hash is in
`out/corpus-sha256-before-run.txt`. In short:
- an accept item counts as accepted iff its first core instance is accepted;
- a reject item counts as rejected iff every core instance is rejected;
- `+` variants are diagnostic and never change a verdict.

| Item | Expected | A | B | C′ | Note |
|---|---|---|---|---|---|
| A-01 BitVec ops of the current frontend | accept | accept | not supported [capability] | not supported [capability] | B and C′ have no row for `<<< k`, `>>> k` or `rotateLeft k` by a constant `Nat`. The diagnostic variant without them is accepted by all three. |
| A-02 explicit `@HAdd.hAdd` | accept | accept | accept | accept | |
| A-03 `let` | accept | accept | accept | accept | A top-level `let`. A nested `let` (added variant) is not supported by any approach. |
| A-04 `have` in a proof position | accept | not supported [precondition] | not supported [precondition] | not supported [precondition] | `have` elaborates to a non-dependent `let` of a `Prop` (`out/elab-forms.log`). |
| A-05 `@[reducible]` alias | accept | not supported [capability] | not supported [capability] | not supported [capability] | None of the approaches unfolds calls. |
| A-06 non-recursive auxiliary call | accept | not supported [capability] | not supported [capability] | not supported [capability] | |
| A-07 structure and projections | accept | not supported [precondition] | not supported [precondition] | not supported [precondition] | |
| A-08 structural recursion, fixed bound | accept | not supported [capability] | not supported [capability] | not supported [capability] | |
| A-09 `implemented_by` with a contract | accept | accept | accept | accept | Accepted, but the contract is never read (see R-08). |
| A-10 M3 `Int` model | accept | not supported [precondition] | not supported [precondition] | not supported [precondition] | The only carriers are `BitVec 32` (and `UInt32` for A and B). |
| A-11 coercion `Nat → Int` | accept | not supported [precondition] | not supported [precondition] | not supported [precondition] | |
| A-12 `mdata` (`no_index`) | accept | accept | accept | accept | A type ascription leaves no `mdata` in v4.36.0. The ascribed variant is also accepted. |
| A-13 `outParam` `HAdd` | accept | accept | accept | accept | |
| A-14 `letI`/`haveI` with the standard instance | accept | accept | accept | accept | `letI`/`haveI` are inlined during elaboration, so the frontends never see them. This item does not exercise `letI`. |
| R-01 local instance for `+` | reject | reject [capability] | reject [capability] | reject [capability] | |
| R-02 `letI` with a non-standard instance | reject | reject [capability] | reject [capability] | reject [capability] | `letI` is inlined, so this is refused as a non-standard instance term. It does not exercise `letI` itself. |
| R-03 user class method `HAdd.hAdd` | reject | reject [capability] | reject [capability] | reject [capability] | Called as `HAdd.hAdd x y` (`F1.R03.HAdd.hAdd`), not through notation. |
| R-04 defeq non-standard instance | reject | reject [capability] | reject [capability] | reject [capability] | |
| R-05 coercion `Int → Float` | reject | reject [precondition], [capability] | same | same | `spec` is rejected before the construct (an `Int` parameter and a `Float` result). The core variant `inner` is rejected at the coerced sub-term. |
| R-06 `opaque`/`axiom` | reject | reject: `opq` [capability], `ax` **no kind** | same | same | `ax` fails only in `addAndCompile`, because the axiom is not computable. The variant `opqlit`, added after the first run, is **accepted** by all three. |
| R-07 well-founded recursion | reject | reject [precondition] | same | same | Rejected before the recursion is reached: the value is not a lambda over the parameters. |
| R-08 `implemented_by` without a contract | reject | **FALSE ACCEPT** | **FALSE ACCEPT** | **FALSE ACCEPT** | The IR follows the kernel value `x + x`, while Lean's compiled `spec` runs `x * 3`. The emitted Rust matches the kernel-checked claim (see "The false accepts"). |
| R-09 `sorry` | reject | **FALSE ACCEPT** (`lit`) | **FALSE ACCEPT** (`lit`) | **FALSE ACCEPT** (`lit`) | `op` is rejected [capability]. `lit` (`BitVec.ofNat 32 sorry`) is read as a closed literal. No frontend refuses it, but Lean warns, `sorryAx` appears in the axioms, and `#eval` emission aborts: frontend only. |
| R-10 free variable of type `Bool` | reject | reject [precondition] | same | same | |
| R-11 `Nat.add` inside a BitVec body | reject | reject [capability] | same | same | |
| R-12, R-13, R-14 | — | out of scope | | | These belong to F2 (R-12, R-13) and F3-C (R-14). |

Per-instance rows with messages, ranges and probe output are in `out/item-approach.md` and
`out/corpus-results.tsv`. The raw `lean --json` messages are in `out/run/<approach>/<item>.json`.

Totals (measured):
- A accepts 7 of 14 accept items. B and C′ accept 6 of 14.
- All three falsely accept R-08 and R-09 at the frontend, and they have the same false accepts.
- The post-hoc `opqlit` is not counted.

Why the false accepts happen (code reading):
- The three walkers share one literal rule: a closed `OfNat.ofNat` / `BitVec.ofNat` / `Nat.cast`
  application is read as a literal (`A/Reify.lean` `reifyExp`, `B/Walk.lean` `walk`,
  `Hybrid.lean` `walk`). The value inside is never inspected.
- All three read `ConstantInfo.value?` and ignore attributes such as `implemented_by`.
- None checks axioms itself. For `sorry`, existing checks downstream do it.

The first run (before the R-06 addition) gave the same rows for every other instance.
`out/run-corpus.log` is from the final run.

### H1.2: what reaches the boundary (measured with `tools/lean/F1/Probe.lean`; full table in `out/retention.md`)

| Retained | A | B | C′ |
|---|---|---|---|
| Type arguments of operation nodes | no: the data is `A.Exp`; the certificate is `rfl` on `spec xs` | data no (`Ir.Program`); certificate yes, through the unfolded body in the `rfl` proof | data no (`Frontend.Model`); certificate yes, through the statements of the registered theorems |
| Implicit and instance arguments | no: a tag only (`Inst.std` / `Inst.u32`) | certificate only (`instHAdd`, `BitVec.instAdd`, … listed) | certificate only (same constants listed) |
| Resolved instance by constant name **and** defeq check | no: `Expr` identity with a reference body, plus a tag | no: `Expr` identity | no: `Expr` identity with the registered right side. Nothing checks defeq; R-04 is refused. |
| Source position of each accepted or rejected node | no | no | no |

Additional measurement: B's theorems depend on `Classical.choice`, and A's and C′'s do not. All
three depend on `propext` and `Quot.sound`. R-09 `lit` adds `sorryAx`.

### H1.3: edit sites (measured with `diff` against `h13/pristine`; `out/h13-table.tsv`)

Every edit was applied to a copy and built. It was then tested with `h13/<edit>/test.lean`: the new
form is accepted and an old item still is. After that it was reverted, and the pristine package was
rebuilt and compared (`tools/h13_run.sh`, `out/h13/*.log`).

| Unit | A | B | C′ |
|---|---|---|---|
| Add one realization of an existing model: R2 of A-01 `subset`, a new definition, `subsetR2 = subset` by proof, the unchanged frontend, and a binding theorem | 1 new file, 10 lines; **0 trusted frontend files** | 1 new file, 10 lines; **0** | 1 new file, 10 lines; **0** |
| Add one operation, `if x = y then t else f` → `select .eq` | 3 files, +10/−0; 3 trusted (`A/Term`, `A/Translate`, `A/Reify`) | 1 file, +9/−1; 1 trusted (`B/Walk`) | 4 files, +25/−17; 3 trusted (product `Frontend/Term`, product `Frontend/Translate`, `Hybrid`), plus `Entries` (kernel-checked) |
| Add one type, `Int32` addition | 2 files, +9/−4; 2 trusted (`A/Term`, `A/Reify`) | 1 file, +3/−1; 1 trusted (`B/Walk`) | 3 files, +27/−14; 2 trusted (`Hybrid`, `CPrime`), plus `Entries` |

Notes:
- C′'s operation edit includes a one-time change to `Hybrid.lean`'s shape reader. Its shape cannot
  state `ite (x = y) t f`, whose proposition contains the values. Phase 3's `C-K6.diff` made the
  same change.
- M3's two-word realization was measured by code reading only, not edited:
  - Through a frontend, it needs a new carrier in every approach. A-10 shows that every approach
    refuses `Int`, so trusted edits would be needed under A, B and C′ alike.
  - Beside the frontends (as M3 did: `M3/R3.lean`, `M3/R3Lower.lean`, `M3/Choose.lean`), it touches
    no frontend file under any approach.
- The binding statement of a realization (`R2_realizes` in `h13/realization/*.lean`) is the
  author's claim. It is checked by the kernel, but its statement must be read.

### H1.5: cost (measured; `out/cost-runs.tsv`, `out/cost-summary.tsv`)

The input was the whole corpus in one file per approach, with 32 frontend commands (the corpus
before the R-06 addition). It was compared with a baseline that has the same imports and corpus and
no command. There were 5 interleaved runs, with `LEAN_NUM_THREADS=1` and `--tstack=8192`.

Exit codes: every frontend run exits 1. This is expected, because each rejection is an error. Every
run still processed all of its commands. The whole-corpus C′ file measured here
(`out/whole/Cp.lean`, 32 commands) gives an outcome for every command. The reviewer's
reproduction of the whole-corpus C′ file after D6 (`../f1-review/repro/out/whole/Cp.lean`, 33
commands; `../f1-review/whole-Cp.txt`) also gives an outcome for every command.

| Config | Median wall (s) | Median max RSS (KiB) |
|---|---|---|
| A | 0.666 | 805,608 |
| C′ | 0.671 | 806,048 |
| B (information) | 0.724 | 803,952 |
| A, C′, B baselines | 0.511, 0.557, 0.550 | ≈795,000 |

C′/A = 1.007 for wall time and 1.001 for RSS. Net of the baselines, C′ takes 0.113 s and A takes
0.155 s. That difference is within the run-to-run spread (A ranges from 0.649 to 0.714 s), so it is
not a measured difference. Lean's import of the shared modules dominates. The corpus is too small to
show how cost scales.

The reviewer's reproduction (`../f1-review/repro/out/cost-summary.tsv`) gave C′/A = 0.964 for wall
time and 1.001 for RSS, measured while another build ran on the machine. A second reproduction gave
1.003 for wall time and 1.001 for RSS. `tools/reproduce.sh`
measures the corpus as it is **now**, that is, after the R-06 change (33 commands, including
`opqlit`). It does not measure the 32-command corpus reported above.

## Controls (earlier results re-run as controls; measured)

| Control | Earlier record | Result now |
|---|---|---|
| `base/LeanNativeFrontend/A/Models.lean` (38 `#guard_msgs`) | phase 3 RESULTS-A | exit 0, no error: every pin holds on this build |
| `base/LeanNativeFrontend/B/Models.lean` (37) | phase 3 RESULTS-B | exit 0, no error |
| `base/LeanNativeFrontend/CPrimeModels.lean` (32) | phase 3 RESULTS-CPRIME | exit 0, no error |
| `base/phase3/CPrime-bypass.lean` | C′ v3 refuses all 8 known bypasses (`left: []`) | 8 refusals, last line `left: []`: same |

Logs: `out/controls/`.

## Trusted computing base per approach (code reading)

These sets are shared by all three approaches:
- the Lean kernel, elaborator and compiler (`addAndCompile`);
- `Elab.async` set off around `addDecl`;
- `Evidentc/Ir.lean` (`Program.eval`, `checked`);
- for downstream claims, the statements of `Ir/RustLower.lean`, `Ir/WgslLower.lean` and
  `Target/*`.

| Approach | Frontend files in the TCB | Kernel-checked, not trusted beyond their statement's reader |
|---|---|---|
| A | `base/LeanNativeFrontend/A/Reify.lean` (meta reader, reference table, statement template, L4 rule), `A/Term.lean` (`Exp.denote`, read by the statement), `A/Translate.lean` (`toIr` and the statements of `toIr_eval` / `toProgram_eval`) | the proofs in `A/Translate.lean` |
| B | `base/LeanNativeFrontend/B/Walk.lean` (walker, table, statement templates for each carrier, L4 rule) | `selectLt_eq` and other bridge theorems |
| C′ | `base/LeanNativeFrontend/CPrime.lean` (command, form gate, L4 rule, statement template), `Hybrid.lean` (`shapeOf`, walker, registry attribute), product `Evidentc/Frontend/Term.lean` and `Translate.lean` (as for A) | `Entries.lean` (registered theorems), `let_cert` |

No TCB file reads `implemented_by`, axioms or `sorryAx`, and none checks what is inside a
closed literal (code reading). R-08 and R-09 `lit` show the first two at the frontend. Existing
downstream checks catch R-09 `lit`. Nothing catches `opqlit` (see "The false accepts").

## Deviations from the pre-registration

- **D1.** The pre-registration says to require evidentc at the already-built package. That package
  has only `Transform/Pass`, `Transform/Refusal`, `Outcomes` and `Evident.Verification.Assurance`
  built, and it is read-only. Requiring it would have made lake write oleans into it. I copied the
  21 source files the approaches need into `vendor/evidentc` instead:
  - the copies are byte-identical (`out/vendor-sha256.txt`, compared with the source);
  - the original `lake-manifest.json` files were copied;
  - my package requires the copy by path, with a path-entry manifest;
  - the two vendored `lakefile.toml` files differ from the originals only by the `--tstack` lines
    of D2 (a comment and `moreLeanArgs`, once per `[[lean_lib]]`), checked with `diff`.
- **D2.** Lean's default thread stack reservation cannot run under `ulimit -v 8 GiB` ("failed to
  create thread"). I added `moreLeanArgs = ["--tstack=8192"]` to the three `lakefile.toml` files,
  and set `LEAN_NUM_THREADS=1` and `MALLOC_ARENA_MAX=2`. These are build options only. The sources
  are unchanged.
- **D3.** `/usr/bin/time` is not installed. Wall time is from `time.monotonic()`, and peak memory
  is the child's `ru_maxrss` from `wait4`, which is the field `time -v` prints.
- **D4.** The archive's `research/lean-native-frontend` was moved to `base/`. Its own `lakefile.toml`
  and manifest (path `../..`) are kept but not used. `f1/lakefile.toml` builds only the approach
  modules, plus the measurement library `F1` (`tools/lean/F1/Probe.lean`). The archived `A` copy
  already contains phase 3's K6 additions (`select`, `UInt32`).
- **D5.** Corpus construction choices, fixed before the first run in `corpus/RULES.txt`:
  - R-05 uses a local `Coe Int Float`, because core has no `Int → Float` coercion;
  - A-12 uses `no_index`, because an ascription leaves no `mdata`;
  - R-05, R-06 and R-09 each have two core instances;
  - four `+` diagnostic variants were added: A-01 `subset`, A-03 `nested`, A-07 `inner` and A-12
    `ascribed`.
- **D6.** Post-hoc addition: R-06 `opqlit` was added **after** the first run, as a diagnostic
  variant (`out/corpus-sha256-after-addition.txt`). It does not change R-06's verdict. It shows that
  R-06 `ax` was rejected only because the axiom is not computable.
- **D7.** The H1.3 realization unit is a second realization of A-01's variant `subset`, not of A-01
  itself, because B and C′ do not accept A-01. M3's two-word realization was assessed by code
  reading only.
- **D8.** The pre-registration describes C′ as converting "to an IR per selected realization". The
  archived C′ v3, used as the starting code as the pre-registration says, converts to `Frontend.Model`
  only. It has no per-realization conversion. The H1.2 and H1.3 results are about that archived C′.
- **D9.** H1.5 used the corpus before D6, and also measured B for information.
- **D11.** Review revisions changed comments in three corpus files (R-02, R-03, A-14). The corpus as first sent for review is recorded in `out/corpus-sha256-after-addition.txt`. The line
  counts are the same, so the recorded line numbers and ranges still hold. Hashes are in
  `out/corpus-sha256-after-review.txt`. No result was re-run for this change.
- **D10.** For accept items rejected by every approach, the table says "not supported" (RULES.txt
  6). No approach rejects such an item with a reason specific to the item, except as listed.

## What this implies for F5 (inference)

- **The one whole-pipeline gap is the literal rule.** All three walkers read a closed
  `OfNat.ofNat` / `BitVec.ofNat` / `Nat.cast` as a literal without looking inside. With an `opaque`
  inside (`opqlit`), nothing downstream catches it:
  - the axioms are standard;
  - there is no warning;
  - the printer emits the compiled default (`0u32`).

  F5 needs a rule that accepts as a literal only a numeral, or a term the kernel reduces to a
  numeral, with `opqlit` as its negative control. The choice between A, B and C′ does not change
  this: the rule is shared.
- **No new axiom gate is needed for `sorry`.** R-09 `lit` is caught by existing checks (the
  warning, `sorryAx` in `#print axioms`, check-axioms, `#eval` aborting). The F1 frontends could
  refuse it earlier, but that is a diagnostic convenience, not a safety gap.
- **`implemented_by` on the specification is a question of which oracle counts.** For R-08
  (`implemented_by` on the specification) the emitted code follows the kernel value, so the claim
  holds, and only tests that compare with compiled Lean would see a difference. This does not hold
  inside a literal: independent controls (outside this corpus, recorded on #689) placed a false
  `implemented_by` inside a closed literal, and the printed Rust used the compiled value (9 or 6)
  while the kernel value was 8 or 5. That case is the literal gap above and is tracked in #776.
  F5 should state that the oracle is the kernel value, or else refuse `implemented_by` / `extern`
  in the read closure.
- **Positions:** no approach keeps them. An `Expr` taken from the environment has none. Sub-term
  ranges would need the definition's info trees (the same file, or recorded at elaboration).
  Otherwise the diagnostic requirement should be restated as "names the sub-term", which capability
  refusals already do.
- **Realizations versus frontend style:** realizations were added beside the frontend, as a Lean
  definition plus a theorem, at the same cost under all three. By construction, this unit cannot
  separate the approaches, so the binding mechanism (F2), not the frontend style, decides its cost.
  `Exp` is still needed only as the carrier of generic translation theorems, and it is the reason
  C′ pays the most per operation. A B-style table of IR constructors with bridge theorems was the
  cheapest for operations and types here.
- **Cost** is not a discriminator at this corpus size.

## Files

- Corpus: `corpus/A01.lean` … `A14.lean`, `R01.lean` … `R11.lean`, and `corpus/RULES.txt`.
- Tools:
  - `tools/run_corpus.py` (H1.1, H1.2, H1.4);
  - `tools/tables.py`;
  - `tools/measure_cost.py` (H1.5);
  - `tools/h13_edits.py`, `tools/h13_run.sh` and `tools/h13_table.py` (H1.3);
  - `tools/elab_forms.lean`;
  - `tools/lean/F1/Probe.lean`;
  - `tools/reproduce.sh`.
- Edits for H1.3: `h13/pristine/`, `h13/<edit>/`, `h13/realization/`.
- Logs: `out/`.
- Not done:
  - the M3 two-word realization through a frontend;
  - F2, F3 and F4;
  - any review.

## Which run produced which log

| Log | Run |
|---|---|
| `out/build-base.log` | the first build (`lake build`) |
| `out/run/`, `out/corpus-results.tsv`, `out/run-corpus.log`, `out/item-approach.md`, `out/retention.md` | the second corpus run, after D6 (33 commands). The first run's rows matched it for every other instance. `item-approach.md` was regenerated after review: only the "before the construct" marks changed (R-05 `spec`). |
| `out/cost-runs.tsv`, `out/cost-summary.tsv`, `out/measure-cost.log`, `out/whole/` | the cost run, before D6 (32 commands) |
| `out/h13/*.diff`, `*.build.log`, `*.test.log`, `pristine-rebuild.log`, `out/h13-table.tsv` | `tools/h13_run.sh`, in two invocations (A-op, then the other five) |
| `out/h13/realization-*.log` | the second run of `h13/realization/*.lean` (the first failed on a literal form and was fixed with `rfl`) |
| `out/controls/` | the controls run, after building `Evidentc.Frontend.Negative` |
| `out/elab-forms.log` | `tools/elab_forms.lean` |
| `out/build-review.log`, `out/gate-probe.log` | the review revision: a rebuild, then the reviewer's probe |

Probe correction: the `spec=` field printed `Int32.toBitVec` for the `Int32` edits
(`out/h13/*-type.test.log`), because the probe did not unwrap the `Int32` template. The probe is
fixed, but those logs were not re-run. The field does not change any table.

## Review revisions

1. The false accepts are split into frontend only (R-09 `lit`) and whole pipeline (`opqlit`, post
   hoc, not counted). R-08 is a frontend false accept that matters only if compiled Lean is the
   oracle. The claim that a new axiom gate is needed was dropped (verdicts, "The false accepts",
   F5).
2. H1.3 is now "not refuted" against its falsifier. The failed comparative clause is a post-hoc
   observation, and the realization unit cannot separate the approaches by construction.
3. H1.4 cites the falsifier clause "gives no range" (R-08, R-09 `lit`).
4. H1.5 explains exit 1, records the reviewer's ratio (0.964 / 1.001), and notes that
   `reproduce.sh` measures the corpus after D6.
5. Corpus comments were fixed for R-03, R-02 and A-14 (D11). R-05 `spec` is marked "before the
   construct" (`tools/tables.py`). The probe's `spec=` for `Int32` was fixed.
6. A-01's rejection by C′ now cites phase 2 N7.
7. Tools:
   - `reproduce.sh` adds `|| true` in the controls loop and runs the review probe;
   - `h13_run.sh` restores `base/` and `vendor/` through `trap … EXIT INT TERM`;
   - the log provenance table above was added;
   - D1 now states how the vendored lakefiles differ.

## Note added after an independent reproduction

An independent reproduction of `tools/reproduce.sh` regenerated the five tables byte for byte. It
found that three extension test logs (`out/h13/{A,B,Cp}-type.test.log`) still show
`spec=Int32.toBitVec`, the output of the probe before its fix, while the reproduction shows the
definition name. This matches the earlier statement that the probe was fixed but those logs were
not re-run; no table depends on that field.
