# Phase 4, M3: from one mathematical model to a Rust run (results)

Results of the pre-registration `PHASE4-M3.md`, which is not changed. Markers as in its section 3:
**Proved** (kernel-checked theorem; axioms pinned in `M3/Axioms4.lean`), **Pinned** (`decide`,
`#guard` or `#guard_msgs` on finitely many cases), **Measured** (a recorded run), **Not
connected**, **Remaining**. A `decide` proof about one concrete input is marked Pinned, even though it
is a theorem.

## Pins

| Item | Value |
| --- | --- |
| Repository | branch `research/lean-native-frontend` at `daccf6e` (the pre-registration `0993dbc` plus deviation 1), plus the files below |
| Lean | `leanprover/lean4:v4.36.0`, x86_64 Linux |
| rustc | `rustc 1.97.0 (2d8144b78 2026-07-07)` |
| Build | `cd research/lean-native-frontend && lake build`: "Build completed successfully (98 jobs)" |

| File | sha256 (first 12) | Lines | Content |
| --- | --- | --- | --- |
| `LeanNativeFrontend/M3/R3Lower.lean` | `6fa36db981e7` | 65 | Q5: `r3Program`, its check, eval and agreement |
| `LeanNativeFrontend/M3/Boundary.lean` | `994a6c1c4b1c` | 106 | Q1, Q2, Q3, Q7 |
| `LeanNativeFrontend/M3/Select.lean` | `94413c174780` | 59 | Q4 |
| `LeanNativeFrontend/M3/Axioms4.lean` | `ff05c69e61bc` | 63 | axioms of the 21 new theorems, pinned |
| `phase4/Emit.lean` | `8bf7ca32be0c` | 30 | Q6: prints the Rust and writes the vectors |
| `phase4/harness.rs` | `78470eb0d442` | 25 | Q6: runs the printed functions on the vectors |
| `phase4/run.sh` | `66ea64ee8048` | 13 | Q6: the whole run |
| `phase4/out/sum4.rs` | `e0358ac98f28` | generated | the printed Rust |
| `phase4/out/vectors.txt` | `a34aae094291` | generated | 114 vectors |
| `phase4/out/run.txt` | — | generated | output of `phase4/run.sh` |

New code and script lines: 361 (the seven written files above). This is over the budget of about 300 and under
the stop line of 450. The 361 lines do not count this file or the generated outputs, as phase 3 did not count
its results file. `grep -rn --include=*.lean --include=*.rs --include=*.sh "sorry\|native_decide\|bv_decide\|grind" LeanNativeFrontend/M3 phase4` finds nothing.

## Results by question

| # | Expected | Result | Marker |
| --- | --- | --- | --- |
| Q1 | yes / yes | yes / yes | Pinned (general case Proved in phase 3) |
| Q2 | outside, refused, accepted | outside, refused, accepted with `2^31 - 1` | Pinned |
| Q3 | stricter: yes; word sum right: yes | yes; yes | Proved (stricter, general word sum), Pinned (the instance) |
| Q4 | R2, R3, refusal | R2, R3, refusal | Proved |
| Q5 | yes | yes | Proved |
| Q6 | yes | 114 / 114 at `-C opt-level=0` and `3` | Measured |
| Q7 | one lemma per width | 30 → `Dom 32` and 62 → `Dom 64`; 31 bits do not give `Dom 32` | Proved; the general `n` is Remaining |

### Q1, edges (`Boundary.lean:24`–`:54`)

- `inside n` has 14 vectors: each input at `2^(n-1) - 1` and at `-2^(n-1)`, then the final sum, `a + b` and `a + b + c`,
  each at max and at min. `outside n` has 14 vectors just outside the domain. In each of them exactly one of the seven
  conditions of `Dom n` fails.
- Pinned (`#guard`, `:47`, `:48`): the vectors in `inside` satisfy every condition. Each vector in `outside` fails
  exactly one condition (n = 32, 64).
- Pinned (`:49`–`:52`): `r2` returns `some (sum4 …)` on `inside 32` and `none` on `outside 32`; `r3` does the same on
  `inside 64` and `outside 64`. Also `:54`: `r3` returns `sum4` on all 28 vectors of the 32-bit edges.
- Pinned (`:100`–`:104`): through the IR, `r2Program` reads back `sum4` on `inside 32`. `r3Program` reads back `sum4`
  on `inside 64`, `inside 32` and `outside 32`.

### Q2 and Q3 (`Boundary.lean:58`–`:80`)

- Pinned: `q2_inputs_fit` shows that the four inputs `2^31-1, 1, -1, 0` and their sum fit in 32 bits.
  `q2_outside` shows that the input is not in `Dom 32`. `q2_r2` shows that `r2` refuses it.
  `q2_r3` shows `r3 … = some (2^31 - 1)`.
- Proved: `dom32_stricter`: it is not the case that "every input and the final sum fit in 32 bits" implies `Dom 32`.
- Proved (phase 3): `r2Word_agrees` needs only the final sum to fit. Pinned through it: `q3_word` (the word sum reads
  back `2^31 - 1`) and `q3_program` (as `q3_word`, through `r2Program.eval`). So `Dom 32` refuses an input on which R2's
  word sum is right. The refusal is stricter than R2's correctness needs.

### Q4, the choice (`Select.lean`)

- `select D` (`:22`) is `if Meets D r2 then oneWord else if Meets D r3 then twoWords else refuse`. It is
  classical and `noncomputable`.
- Proved: `select_dom32 = oneWord`, `select_dom64 = twoWords` and `select_inputs64 = refuse`. `Inputs64` bounds the
  four inputs to 64 bits and does not bound the intermediate sums. The refusal is proved from `¬ Meets` for both
  realizations: `r2_not_meets_inputs64` (witness `2^31, 0, 0, 0`) and `r3_not_meets_inputs64` (witness
  `2^63-1, 1, 0, 0`).
- Proved: `select_sound` (the choice meets the requirement) and `select_refuse_iff` (refusal ⇔ neither meets).

### Q5, R3 lowered (`R3Lower.lean`)

- `r3Program : Ir.ArrayProgram` (`:21`) has 8 parameters (`hi`, `lo` of each input), five `decl`s and two results
  `[hi, lo]`. The carry is `select .lt lo x 1 0`. Only existing constructs are used, and nothing is added to `Evidentc`.
- Proved: `r3Program_checked` (`ArrayProgram.checked = true`, `decide`). `r3Program_eval` (`= some [hi, lo]` of
  `r3Word`, on every `W2` input). `r3Program_agrees` (on `Dom 64`, the two words returned stand for `sum4 a b c d`,
  `#check` pinned).

### Q6, Rust (Measured)

Command, from `research/lean-native-frontend`: `phase4/run.sh`. It runs `lake env lean --run phase4/Emit.lean`, then
`rustc --edition 2021 -D warnings -C opt-level=$opt -C overflow-checks=on` for `opt` 0 and 3, then the harness. Output
(`phase4/out/run.txt`):

```
wrote 114 vectors
rustc 1.97.0 (2d8144b78 2026-07-07)
opt-level=0:
pass 114 fail 0
opt-level=3:
pass 114 fail 0
```

The expected values are the IR's `eval` results, so Q6 checks that the Rust output agrees with the IR. For the
`outside` vectors that value is the wrapped word, not `sum4`; agreement with `sum4` is carried separately by the
`#guard`s at `M3/Boundary.lean:100`–`104` and by the theorems. An extra negative control in review (the carry removed
from the Rust high word) gave `pass 103 fail 11`.

- The Rust comes from `Ir.Program.toRust?` and `Ir.ArrayProgram.toRust?` (both checked), printed by
  `U32FnDef.print` and `ArrayFnDef.print`. Additions print as `wrapping_add` and the carry prints as `if … < … { 1u32 } else { 0u32 }`
  (`phase4/out/sum4.rs`).
- Vectors: for each of `inside 32`, `outside 32`, `inside 64`, `outside 64` and the Q2 input (57 inputs), one line for
  `r2` with the inputs encoded with `BitVec.ofInt 32`, and one line for `r3` with the inputs encoded with `W2.ofInt`. The
  expected words are `Ir.Program.eval` and `Ir.ArrayProgram.eval`, the IR's semantics. They are not the Rust AST's `eval`
  or the printer's output.
- Negative control (Measured, not recorded in `out/`): one expected word changed in a copy of the vectors gives
  `FAIL r2 inside32 … 7ffffffe got [7fffffff]`, `pass 113 fail 1`, exit 1.
- Not proved: `toRust_eval` relates the IR to the Rust AST, not to rustc. The printed text is not linked to the AST's
  semantics by any theorem.

### Q7, input widths (`Boundary.lean:83`–`:97`)

- Proved: `dom32_of_fits30` (four inputs in 30 bits give `Dom 32`) and `dom64_of_fits62`. Also phase 3's
  `dom64_of_inputs` (32 → `Dom 64`).
- Proved: `not_dom32_of_fits31` (witness `2^30-1, 2^30-1, 2^30-1, 0`: `a + b + c` leaves 32 bits). So 30 bits is the widest
  input width that gives `Dom 32` for four inputs.
- Remaining: the statement for every `n` (inputs in `n - 2` bits give `Dom n`). Only the two widths are proved.

## Axioms (`M3/Axioms4.lean`, `#guard_msgs`)

All 21 new theorems use only a subset of `propext`, `Classical.choice` and `Quot.sound`. Four of them use none:
`q2_inputs_fit`, `q2_outside`, `dom32_stricter` and `not_dom32_of_fits31`, all by `decide`. `q2_r2`,
`r2_not_meets_inputs64` and `r3_not_meets_inputs64` use `[propext]`. `q3_word` uses `[propext, Quot.sound]`. The rest
use all three.

## The chain model → requirement → IR → Rust

| Step | Status |
| --- | --- |
| R1 (`sum4` on `Int`) → requirement `Dom n` | Proved: `Meets`, and `r2_agrees`/`r3_agrees` (phase 3) |
| requirement → choice | Proved: `select` (Q4). It is classical, so not a procedure |
| choice → realization `r2`/`r3` | Proved (phase 3) |
| realization → `Ir.Program`/`ArrayProgram` | Proved: `r2Program_agrees` (phase 3), `r3Program_agrees` (Q5) |
| IR → Rust AST | Proved in `Evidentc` (`toRust?_eval`). Not stated for these programs here |
| Rust AST → printed text → rustc | Measured on 114 vectors (Q6). Not connected by a theorem |
| the refusal (`none` outside `Dom n`) | Not connected: it is in the Lean functions `r2`/`r3`, and in neither program nor the Rust |

**First remaining obstacle (Judgement):** the step from the requirement to the IR. `select` is noncomputable and
yields a tag, not a program. No theorem links `select D = oneWord` to `r2Program` (or `twoWords` to `r3Program`), and
the refusal has no place in the IR. So the chain is proved link by link but not composed into one statement from
`D` to the Rust function.

## Deviations

1. **An existing file was changed: `LeanNativeFrontend/Models.lean` (+1/−4).** At `0993dbc`, `lake build` of the package
   failed at `Models.lean:212`. The pin there expects `addOddModel` to stay in the environment after a kernel error.
   Commit `c47bd75` ("Leave no model behind when model_frontend fails"), merged in `e584179`, removed that behaviour.
   Every M3 module imports `Models`, so nothing could be built without fixing the pin. The pin now expects no message, and
   the comment names the commit. The change is committed separately as `daccf6e`. Other documents of the branch that describe the old behaviour are not updated.
2. **`select` is classical** (Q4). `Meets` quantifies over `Int` and is not decidable, so the choice is stated with
   `Classical.propDecidable`. It is not a version that takes the supplied proofs and runs.
3. **Q2 and Q3 instances are proved with `decide`** and marked Pinned, as section 3 requires for finitely many cases.
4. **Lines.** 361 lines, over the budget of about 300 and under 450. See Pins.
5. **`select` returns a tag, not a realization** (Q4). The pre-registration said the choice function returns the
   realization; `select` returns a `Choice` tag (`oneWord`, `twoWords`, `refuse`), and no theorem links a tag to
   `r2Program`/`r3Program`. This is the first remaining obstacle (see the chain above), and the claim of Q4 is about the
   tag only.
6. **Independent review** was done before reporting (section 4). Its corrections (pins, the grep, deviation 5, the
   scope of Q6's expected values) are applied in this file. It noted that the IR → Rust AST step could be closed with
   `Ir.ArrayProgram.toRust?_eval` (`Evidentc/Ir/RustLower.lean:481`); not done here. `M3/R3.lean:11` (phase 3) still says R3
   stops at a Lean function; `M3/R3Lower.lean` now lowers it.

## Not verified

- rustc on other targets, other optimization or overflow settings, and other editions. Only x86_64 with `opt-level` 0
  and 3 was run.
- Inputs other than the 57 recorded. Q6 is not a proof.
- WGSL. It was not run.
- The general-width statement of Q7.
- Whether R3 agrees when only the final sum fits in 64 bits (as phase 3 noted).
- That `Emit.lean` and the harness are themselves correct beyond the negative control. They are not built by `lake build`.
