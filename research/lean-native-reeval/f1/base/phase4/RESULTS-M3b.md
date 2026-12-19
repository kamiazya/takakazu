# Phase 4b, M3: one claim from a requirement to a Rust function (results)

Results of the pre-registration `PHASE4b-M3.md`, which is not changed. Markers as in `PHASE4-M3.md`
section 3: **Proved** (kernel-checked theorem; axioms pinned in `M3/Axioms4b.lean`), **Pinned**
(`decide`, `rfl`, `#eval`/`#guard_msgs` on finitely many cases), **Measured** (a recorded run),
**Not connected**, **Remaining**.

## Pins

| Item | Value |
| --- | --- |
| Repository | branch `research/lean-native-frontend` at `4cf1bb1` (the pre-registration), plus the uncommitted files below |
| Lean | `leanprover/lean4:v4.36.0`, x86_64 Linux |
| rustc | `rustc 1.97.0 (2d8144b78 2026-07-07)` |
| Build | `cd research/lean-native-frontend && lake build`: "Build completed successfully (104 jobs)" |

| File | sha256 (first 12) | Lines | Content |
| --- | --- | --- | --- |
| `LeanNativeFrontend/M3/Choose.lean` | `fd1c701088fa` | 81 | Q8, Q11: `Bounds`, `Chosen`, `choose`, `fits_mono`, `choose_refuse_iff` |
| `LeanNativeFrontend/M3/Chain.lean` | `8a48ba08fd8a` | 77 | Q9, Q10 |
| `LeanNativeFrontend/M3/Axioms4b.lean` | `98398c73d4d4` | 43 | axioms of `choose` and the 9 new theorems, pinned |
| `phase4/EmitChoose.lean` | `69276926b3d4` | 37 | Q12: prints the Rust of the chosen programs and writes the vectors |
| `phase4/run-b.sh` | `8b943608e9fb` | 17 | Q12: the whole run (reuses `phase4/harness.rs` unchanged) |
| `phase4/out/choose/sum4.rs` | `e0358ac98f28` | generated | the printed Rust; byte-identical to Q6's `phase4/out/sum4.rs` |
| `phase4/out/choose/vectors.txt` | `e234e0d6502e` | generated | 114 vectors; the lines after the header are identical to Q6's |
| `phase4/out/choose/run.txt` | `61f5bb075433` | generated | output of `phase4/run-b.sh`, redirected to this file |

The files under `phase4/out/` are ignored by git (`out/` in `.gitignore`) and are not committed; `phase4/run-b.sh`
regenerates them, and the review re-ran it and matched the hashes above.

New code and script lines: **255** (the five written files: `M3/Choose.lean`, `M3/Chain.lean`, `M3/Axioms4b.lean`,
`phase4/EmitChoose.lean`, `phase4/run-b.sh`; this results file is not counted). The budget was about 150 and the stop line 250; see
deviation 1. `grep -n "sorry\|native_decide\|bv_decide\|grind"` over the five files finds nothing. No existing
file was changed.

## Results by question

| # | Expected | Result | Marker |
| --- | --- | --- | --- |
| Q8 | yes for ≤ 30 / ≤ 62 / else refusal | yes; `choose` depends on no axiom | Pinned (`#eval`, `rfl`, `#print axioms`) |
| Q9 | yes | yes, one theorem per program outcome | Proved |
| Q10 | yes, existing theorems only | yes; no extra hypothesis | Proved |
| Q11 | yes | refuses exactly when the widest input exceeds 62 bits; `refuse` is a constructor | Proved, Pinned |
| Q12 | 114/114 or Q6's set | 114/114 at `opt-level` 0 and 3, on Q6's set | Measured |

### Q8, the computable choice (`Choose.lean`)

- A requirement is `Bounds` (`:18`): four `Nat` widths, one per input; `Bounds.Holds w a b c d` is
  `Fits w.a a ∧ … ∧ Fits w.d d`. `Bounds.width` is the widest of the four.
- `choose` (`:39`): `if w.width ≤ 30 then .oneWord r2Program else if w.width ≤ 62 then .twoWords r3Program else
  .refuse w.width`. Its result type `Chosen` (`:33`) carries the program itself, not a tag.
- Pinned: `#eval` on widths `30,30,30,30`, `31,0,0,0`, `62,…`, `63,1,1,1`, `64,…` gives `[1, 2, 2, 3, 3]`
  (1 = one word, 2 = two words, 3 = refuse) (`Choose.lean:74`). By `rfl`: `choose ⟨30,…⟩ = .oneWord r2Program`,
  `choose ⟨62,…⟩ = .twoWords r3Program`, `choose ⟨64, 1, 1, 1⟩ = .refuse 64` (`:77`–`:79`).
- Pinned (`Axioms4b.lean:15`): `#print axioms choose` gives "'LeanNativeFrontend.M3.choose' does not depend on any
  axioms". So no `Classical.choice` in the choice itself (the phase-4 `select` used it).

### Q9, each outcome agrees with R1 (`Chain.lean`)

- Proved `choose_oneWord_agrees`: `choose w = .oneWord p → w.Holds a b c d →
  (p.eval [enc32 a, enc32 b, enc32 c, enc32 d]).map BitVec.toInt = some (sum4 a b c d)`.
- Proved `choose_twoWords_agrees`: `choose w = .twoWords p → w.Holds a b c d → ∃ v : W2,
  p.eval (W2.args (.ofInt a) …) = some [v.hi, v.lo] ∧ v.val = sum4 a b c d`.
- They go through `choose_oneWord_inv`/`choose_twoWords_inv` (the outcome fixes the program and bounds the width),
  `fits_mono` and `Bounds.holds_width` (a narrower width fits in a wider one), Q7's `dom32_of_fits30` /
  `dom64_of_fits62`, and phase 3/4's `r2Program_agrees` / `r3Program_agrees`.

### Q10, through the existing lowering (`Chain.lean`)

- Proved `choose_oneWord_rust name`: under the hypotheses of Q9, `∃ f, p.toRust? name = .ok f ∧
  (f.eval [enc32 a, …]).map BitVec.toInt = some (sum4 a b c d)`. `f` is the Rust AST (`Rust.U32FnDef`).
- Proved `choose_twoWords_rust name`: the same for `Ir.ArrayProgram.toRust?` and `Rust.ArrayFnDef`, in the two-word
  form of Q9.
- Only existing theorems are used: `Ir.Program.toRust?_ok_iff`, `Ir.Program.toRust?_eval` and their `ArrayProgram`
  versions (`Evidentc/Ir/RustLower.lean:373`, `:383`, `:481`, `:491`), with `r2Program_checked` /
  `r3Program_checked`. The stop rule (a hypothesis the lowering theorems do not give) was not triggered.

### Q11, the refusal (`Choose.lean:62`)

- Proved `choose_refuse_iff w : (∃ n, choose w = .refuse n) ↔ 62 < w.width`. The refusal is the constructor
  `Chosen.refuse` (it carries the width), a value of the result type; `choose` has no missing case (it is a total
  `def`, accepted by the kernel).
- Pinned: `choose ⟨64, 1, 1, 1⟩ = .refuse 64` (`rfl`) and the `#eval` above (63 and 64 refuse).
- The refusal is conservative: "outside Q7's lemmas" means widths over 62 bits. It is not proved that no realization
  works there; one input wider than 62 bits can still fit `Dom 64` on some inputs.

### Q12, the run (Measured)

Command, from `research/lean-native-frontend`: `phase4/run-b.sh`. It runs `lake env lean --run
phase4/EmitChoose.lean`, which calls `choose` on `⟨30,30,30,30⟩`, `⟨62,62,62,62⟩`, `⟨63,63,63,63⟩`, prints the Rust of
the two returned programs with the checked lowerings and the existing printer, and writes the Q6 input set (57
inputs × 2 programs) with the expected words from the returned programs' `eval`. It then copies `phase4/harness.rs`
unchanged next to the chosen Rust (as `out/sum4.rs` in a temporary directory) and runs `rustc --edition 2021 -D
warnings -C opt-level=$opt -C overflow-checks=on` for `opt` 0 and 3. Output (`phase4/out/choose/run.txt`), exit 0:

```
bound 30: oneWord; bound 62: twoWords; bound 63: refuse (width 63)
wrote 114 vectors
rustc 1.97.0 (2d8144b78 2026-07-07)
opt-level=0:
pass 114 fail 0
opt-level=3:
pass 114 fail 0
```

- The chosen Rust is byte-identical to Q6's (`sha256 e0358ac98f28…` for both), and the 114 vector lines are identical
  to Q6's (`diff` of the files without their header line: no difference). This is expected, since `choose` returns
  `r2Program` and `r3Program` (`rfl` pins above).
- The refusal outcome has no Rust to run; the run records that `choose` returned `refuse (width 63)`.
- Negative control (Measured, not recorded in `out/`): the first expected word changed to `00000000` in a copy of the
  vectors gives `FAIL r2 inside32 7fffffff 00000000 00000000 00000000 00000000 got [7fffffff]`, `pass 113 fail 1`, exit 1.
- As in Q6, the expected values are the IR's `eval`, and the vector set is Q6's: many vectors lie outside bound 30
  (e.g. `inside 32`, `outside 32`); there the expected word is the wrapped one, not `sum4`.

## Axioms (`M3/Axioms4b.lean`, `#guard_msgs`)

`choose`, `choose_oneWord_inv` and `choose_twoWords_inv`: none. `fits_mono`, `Bounds.holds_width`,
`choose_refuse_iff`: `[propext, Quot.sound]`. `choose_oneWord_agrees`, `choose_twoWords_agrees`,
`choose_oneWord_rust`, `choose_twoWords_rust`: `[propext, Classical.choice, Quot.sound]` (inherited from the phase-3/4
theorems they use, e.g. `r2Program_agrees`). The choice is computable; the proofs about it use `Classical.choice`.

## The chain bounds → IR → Rust

| Step | Status |
| --- | --- |
| R1 (`sum4` on `Int`) → requirement as input bounds (`Bounds`) | Proved: Q9 states agreement with `sum4` on `Bounds.Holds` |
| bounds → program (or refusal) | Pinned: `choose` runs, no axioms (Q8). Proved: refusal ⇔ width > 62 (Q11) |
| bounds → chosen IR program agrees with R1 | Proved, one theorem per outcome (Q9) |
| chosen IR → Rust AST | Proved through the existing `toRust?` theorems (Q10) |
| Rust AST → printed text → rustc | Measured on 114 vectors (Q12). Not connected by a theorem |
| `choose` vs. phase 4's classical `select` | Not connected: no theorem relates them |
| the refusal in the generated Rust | Not connected: the refusal is a Lean value before lowering; the Rust function does not check its inputs against the bounds |

**Remaining obstacle (Judgement):** the step from the Rust AST to the printed text and rustc. Bounds to Rust AST are
now one statement per outcome (`choose_oneWord_rust`, `choose_twoWords_rust`), but the printer (`U32FnDef.print`,
`ArrayFnDef.print`) is not linked to `Rust.*.eval` by any theorem, so the compiled function is covered only by the
114-vector run. Second: the Rust function does not carry the requirement; a caller that passes inputs outside the bounds
gets the wrapped word without a refusal.

## Deviations

1. **Lines: 255, past the stop line of 250** (budget about 150). The stop rule was broken; the results are reported
   anyway, with this deviation. The count was taken after all five questions were
   answered and the package built; I did not track it while writing, so the stop rule was not applied at the point of
   crossing. Breakdown: Lean modules 201 (`Choose` 81, `Chain` 77, `Axioms4b` 43), run files 54 (`EmitChoose` 37,
   `run-b.sh` 17). The overshoot comes mainly from the per-input `Bounds` with the monotonicity lemmas
   (`fits_mono`, `Bounds.holds_width`) and from `EmitChoose.lean` repeating `hex` and `line` of `Emit.lean`
   (which is a script with `main` and cannot be imported, and existing files were not to be changed). I did not
   compress formatting to get under the line.
2. **A requirement is four widths, and the choice reads the widest.** The pre-registration says "bit widths for the four
   inputs"; a bound mixing widths (e.g. `30, 30, 30, 31`) is decided by its widest input, so it gets R3 although a
   tighter lemma might give `Dom 32`. Q7 proves only the uniform widths 30 and 62.
3. **`Fits 0` is `Fits 1`** (because of `n - 1` on `Nat`, unchanged from phase 3): a width 0 allows `-1` and `0`.
   This does not affect the theorems.
4. **Q12 reuses the harness by copying it** into a temporary directory next to the chosen Rust, because `harness.rs`
   includes `out/sum4.rs` by a fixed path and existing files were not to be changed.
5. **Independent review** (required by `PHASE4-M3.md` section 4, carried over by 4b) was not done by the implementer;
   it is left to the coordinator before reporting.

## Independent review

Done before reporting. It re-built the package (104 jobs), re-ran `phase4/run-b.sh` (outputs and hashes matched),
added two negative controls of its own (each gave `fail 1`), and found no problem in the claims. Its corrections to
this record (the stop rule sentence, the counted files, the note on `out/`) are applied. It also noted four lines over
100 characters (`Choose.lean:74`, `EmitChoose.lean:18`, `run-b.sh:14`, `Chain.lean:75`); they are left as they are so
that the recorded hashes stay valid.

## Not verified

- The printed Rust text and rustc against the Rust AST's semantics (only measured, 114 vectors, x86_64, `opt-level` 0
  and 3, edition 2021, overflow checks on).
- Vectors chosen at the edges of the bounds 30 and 62 themselves (Q12 reused Q6's set, as pre-registered).
- That `EmitChoose.lean` and `run-b.sh` are correct beyond the negative control; they are not built by `lake build`.
- Whether `choose` agrees with phase 4's `select` on `Bounds.Holds`.
- The general-width statement of Q7 (still Remaining).
