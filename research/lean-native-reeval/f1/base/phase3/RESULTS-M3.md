# Phase 3, M3: the mathematical type and its representation (results)

Results of M3 as pre-registered in `PHASE3.md` (section 4.3, budget 4.6, checks 4.5).
`PHASE3.md` is not changed. M3 does not go through any frontend and is not evidence for A, B or
C (`PHASE3.md` D4). No approach or representation is adopted.

Markers as in `PHASE1.md`:

- **Fact**: from a cited file and line, or checked by the build of this package (a `theorem`, an
  `example` or a `#guard_msgs` fails the build if it no longer holds).
- **Observed**: seen in a run that this package does not record.
- **Judgement**: the author's reading.

## Pins

| Item | Pin |
| --- | --- |
| Repository | `research/lean-native-frontend` at `32a91bc`, plus the files below |
| Lean | `leanprover/lean4:v4.36.0`, x86_64 Linux |
| Changed existing file | none (the glob `LeanNativeFrontend.+` builds `M3/`; `git status` shows only `M3/` and this file as new) |

| File | sha256 (first 12) | Lines (total / code*) | Content |
| --- | --- | --- | --- |
| `LeanNativeFrontend/M3/R2.lean` | `a5be2961c184` | 122 / 43 | domains, the requirement `Meets`, R2, its IR program, pins |
| `LeanNativeFrontend/M3/R3.lean` | `49de6ba8131f` | 134 / 71 | R3 (two words), the choice by domain, pins |
| `LeanNativeFrontend/M3/Axioms.lean` | `71d14bac96a3` | 58 / 8 | axioms of 19 theorems, pinned |

\* Code lines: not blank, not a comment or docstring, not a pinned message (as in `PHASE2.md`).
314 lines in total and 122 code lines, within the budget of about 300 (4.6).

No `sorry`, `native_decide` or `bv_decide` occurs in `LeanNativeFrontend/M3/` (Fact:
`grep -rn "sorry\|native_decide\|bv_decide" LeanNativeFrontend/M3` returns nothing). No
`#guard_msgs` in M3 pins an error.

## 1. What M3 does (Fact)

- **R1** is `LeanNativeFrontend.Models.sum4` (`Models.lean`, the M2 definition) at `α := Int`.
  Every agreement theorem states `sum4 a b c d` with `a b c d : Int`. The `example` at
  `R2.lean:119` checks the statement only up to definitional equality (L2): an instance with the
  same value under another name also passes it (Observed in review). That the statements of
  `r2_agrees` and `r3_agrees` use `Int.instAdd` itself was seen with a meta-level check of their
  constants in review (Observed, not pinned). R1 holds no
  machine type by construction; as pre-registered, this is not tested further.
- **Domains** (`R2.lean:31`–`:37`). `Fits n x` is `-2^(n-1) ≤ x < 2^(n-1)`. `Dom n a b c d` says
  that the four inputs and every intermediate value of `((a + b) + c) + d` (the order of `sum4`)
  fit in `n` signed bits. Both are plain `Prop` hypotheses on `Int`, and they are decidable.
- **The requirement** (`R2.lean:40`). `Meets D r` holds when `r` agrees with R1 on every input
  of `D`: `∀ a b c d, D a b c d → r a b c d = some (sum4 a b c d)`.
- **R2**, one 32-bit word (`R2.lean:46`–`:55`). Inputs are encoded by `BitVec.ofInt 32`
  (`enc32`). `r2Word` adds them as words, wrapping, in `sum4`'s order. It is written out and does
  not call `sum4`, so the realization does not read the model. `r2` reads the result back with
  `BitVec.toInt` and returns `none` outside `Dom 32` (declared failure).
- **R2 lowered** (`R2.lean:86`–`:101`). `r2Program : Ir.Program` has result
  `add (add (add a b) c) d`, and `r2Program_checked` (`:91`, `decide`) shows it passes
  `Ir.Program.checked`. `r2Program_eval` (`:94`) shows that the existing `Ir.Program.eval` gives
  `r2Word` on every input. `r2Program_agrees` (`:99`) shows agreement with R1 on `Dom 32`.
- **R3**, two 32-bit words (`R3.lean:27`–`:49`). `W2.val` reads a pair as
  `hi.toInt * 2^32 + lo.toNat`, a 64-bit two's complement value. `W2.ofInt` encodes an integer.
  `W2.add` adds the low words, wrapping, and adds a carry to the high words when the low sum is
  unsigned-below an operand (`ult`, the comparison the IR's `select .lt` has). `r3` returns
  `none` outside `Dom 64`. R3 stops at this Lean function.

## 2. The agreement theorems (Fact)

| Theorem | Statement (hypothesis → conclusion) | Where |
| --- | --- | --- |
| `r2_agrees` | `Dom 32 a b c d → r2 a b c d = some (sum4 a b c d)` | `R2.lean:68`, `#check` pinned `:108` |
| `r2_refuses` | `¬ Dom 32 a b c d → r2 a b c d = none` | `R2.lean:72` |
| `r2Program_agrees` | `Dom 32 a b c d → (r2Program.eval [enc32 a, …, enc32 d]).map BitVec.toInt = some (sum4 a b c d)` | `R2.lean:99`, pinned `:115` |
| `r2Word_agrees` | `Fits 32 (sum4 a b c d) →` the word sum reads back as `sum4 a b c d` | `R2.lean:62` |
| `r2Word_wraps` | the word sum of `2^31 - 1, 1, 0, 0` does not read back as R1 (`decide`) | `R2.lean:79` |
| `r3_agrees` | `Dom 64 a b c d → r3 a b c d = some (sum4 a b c d)` | `R3.lean:84`, pinned `:127` |
| `r3_refuses` | `¬ Dom 64 a b c d → r3 a b c d = none` | `R3.lean:96` |
| `W2.val_add` | `Fits 64 (x.val + y.val) → (x.add y).val = x.val + y.val` | `R3.lean:67` |
| `W2.val_ofInt`, `enc32_toInt` | an input that fits is represented faithfully | `R3.lean:51`, `R2.lean:57` |

**The choice as a requirement** (`R3.lean:101`–`:121`):

- `r2_meets : Meets (Dom 32) r2` and `r3_meets_dom32 : Meets (Dom 32) r3`: both qualify for `Dom 32`.
- `r3_meets : Meets (Dom 64) r3`, and `r2_not_meets_dom64 : ¬ Meets (Dom 64) r2` (pinned `:131`):
  for `Dom 64`, R3 qualifies and R2 does not.
- `dom64_of_dom32`: `Dom 64` contains `Dom 32`. The witness `2^31 - 1, 1, 0, 0` of
  `r2_not_meets_dom64` is in `Dom 64` and not in `Dom 32`, so the containment is strict.
- `dom64_of_inputs`: any four inputs that fit in 32 bits are in `Dom 64`.

The choice is read from the domain that a requirement names, never from `sum4`.

**Axioms** (`Axioms.lean:53`, pinned with `#guard_msgs`, using `#standard_axioms` of
`LeanNativeFrontend/Axioms.lean`). All 19 theorems depend on a subset of `propext`,
`Classical.choice` and `Quot.sound`:

- `r2_agrees`: `[propext, Quot.sound]`.
- `r2Program_agrees` and `r3_agrees`: all three.
- `r2_refuses`, `r3_refuses`, `r2Word_wraps` and `r2_not_meets_dom64`: `[propext]`.

They are ordinary `theorem` declarations; no kernel error is pinned. Judgement: a theorem that
the kernel rejected under `Elab.async` would be kept as its own axiom (`RESULTS-B.md` section 7,
deviation 1), and `#standard_axioms` would then name it and fail the build.

## 3. H3-6 (by the pre-registered condition)

**H3-6 holds for this instance (not refuted).** Fact:

- `r2_agrees` and `r2Program_agrees` assume only `Dom 32`, R2's stated domain. `r3_agrees`
  assumes only `Dom 64`, R3's stated domain.
- Each is kernel-checked by `lake build`, with standard axioms only (section 2).
- None is false as stated: each is a proved theorem.
- None needs a hypothesis stronger than its domain. `r2Word_agrees` needs **less** than
  `Dom 32`: only that the result fits.

R2 is lowered to an `Ir.Program`, and its evaluation agrees with R1 on the domain. R3 is not
lowered, as pre-registered.

The verdict covers `sum4` on these two representations only.

## 4. Checks before implementing (4.5, Fact)

These lemmas were searched in Lean core (`src/lean/Init/Data/BitVec/Lemmas.lean` of the
toolchain) and used without re-proof:

- `BitVec.toInt_ofInt` (`:676`) and `toInt_ofInt_eq_self` (`:682`)
- `ofInt_toInt` (`:797`), `ofInt_add` (`:3858`) and `toInt_add` (`:3854`)
- `toNat_add` (`:3800`), `ult_eq_decide` (`:844`), `toInt_lt` (`:764`) and `le_toInt` (`:788`)
- `toInt_add_of_not_saddOverflow` (`:3864`), which has an overflow check on words

The search was `grep` for `ofInt_add`, `toInt_ofInt`, `toInt_add`, `bmod_eq` and `ult` in
`Init/Data/BitVec` and `Init/Data/Int`. `Int.bmod_eq_of_le` (`Init/Data/Int/DivMod/Lemmas.lean:2914`)
was not needed because `toInt_ofInt_eq_self` wraps it.

Not used:

- `saddOverflow` and `uaddOverflow`. The refusal is a domain check on `Int`, and the carry is
  `ult`, which the IR has.
- Std, Batteries, Mathlib and Qq. They were not searched, because core covered every step.
- `omega`, which is a core tactic, closes the arithmetic.

No dependency is added: `lakefile.toml` and `lake-manifest.json` are unchanged.

## 5. Relation to `Realization` and `Preserves₂` (Judgement; not kernel-checked)

The package `experiments/realization-relations` was read and not imported or copied. Its
definitions are in `RealizationRelations/Basic.lean:49` (`Realization`, a relation `R → D → Prop`)
and `:63` (`Preserves₂`).

- Take `ρ := ofReading W2.val`. Then `Preserves₂ ρ (fun x y => Fits 64 (x + y)) (· + ·) W2.add`
  unfolds to `val r₁ = d₁ → val r₂ = d₂ → Fits 64 (d₁ + d₂) → val (W2.add r₁ r₂) = d₁ + d₂`.
  This is `W2.val_add` after substitution.
- The per-operation statement for R2 would use `ofReading BitVec.toInt` with validity
  `Fits 32 (x + y)`. It is not stated. Core's `toInt_add_of_not_saddOverflow` nearly gives it.
- `r2_agrees` and `r3_agrees` are whole-function statements. They state what composing
  `Preserves₂` along the three additions of `sum4` would give, with the encodings (`enc32`,
  `W2.ofInt`) as sections of the readings on the domain (`enc32_toInt`, `W2.val_ofInt`). The
  intermediate conditions in `Dom` are the `valid` arguments of each composed step.
- `r2Word_agrees` shows that, for wrapping addition, the composition needs less than the
  per-step `valid`. A per-step notion does not see this.

## 6. Ownership (Judgement)

- [#302](https://github.com/kamiazya/takakazu/issues/302), representation selection. M3 gives
  one bounded instance: two realizations and a requirement, `Meets D`, that picks between them.
  It builds no selection mechanism, and generated APIs are not touched. As `PHASE3.md` section 5
  says, the key for the choice is the domain (L5), not the instance (`Int.instAdd` is the same
  for R2 and R3).
- [#567](https://github.com/kamiazya/takakazu/issues/567), specialization and optimization.
  M3 does not optimize, and does not reassociate. `Dom` is tied to `sum4`'s order. The
  reassociated order of M2, `(a + b) + (c + d)`, has a different intermediate `c + d`, which
  `Dom 32` does not bound. For wrapping R2, `r2Word_agrees` suggests that this is harmless,
  and for a realization that traps or saturates, it would be an L5 condition on the rewrite.
  Both are stated, not proven: `r2Word_agrees` is about `sum4`'s order, not the reassociated one.
- [#180](https://github.com/kamiazya/takakazu/issues/180), the contract vocabulary. The domains
  are plain hypotheses (`Fits`, `Dom`), and no predicate vocabulary is proposed.

## 7. Build and cost

- Fact: `cd research/lean-native-frontend && lake build` gives "Build completed successfully
  (86 jobs)". This run built the package, with M3 among its modules.
- Observed, one run each, after the imports were built. Times are wall clock, and memory is the
  peak RSS of the child process, with `lake env lean`:
  - `M3/R2.lean`: 12.3 s, 1735 MiB
  - `M3/R3.lean`: 0.7 s, 791 MiB
  - `M3/Axioms.lean`: 0.4 s, 755 MiB
- Judgement, not traced: most of R2's time is the `decide`s, `r2Program_checked` and
  `r2Word_wraps`.

## 8. Deviations from the pre-registration

1. **Where the refusal is.** The refusal of R2 is in the Lean function `r2`, a check of
   `Dom 32` on `Int`. It is not in `r2Program`, because `Ir.Program` has one word of result and
   no failure. So `r2Program_agrees` is stated on the domain, and outside it the program returns
   a wrapped word (`r2Word_wraps`). Lowering the check is not attempted.
2. **R3's domain.** The pre-registration says "a larger stated domain" and does not name it.
   M3 chose `Dom 64`, which is the same shape as `Dom 32` at 64 bits. It also proves
   `dom64_of_inputs`: any 32-bit inputs fit.
3. **`r2Word` is written out**, not `sum4` at `BitVec 32`. The definitional equality with
   `@sum4 (BitVec 32) BitVec.instAdd` (L2) is not stated.
4. **No independent review yet.** `PHASE3.md` 4.6 requires one before the result is reported.

## 9. Not established

- Lowering R3, and any lowering of the refusal. `Ir.Program` returns one word, but the same IR
  has `ArrayProgram`, which returns several (`Evidentc/Ir.lean:77-83`), and its comparison `lt` is
  unsigned (`Ir.lean:171`), which is what R3's carry needs. So a path to lower R3 appears to exist
  (Judgement). It was not tried, as pre-registered.
- Rust or WGSL for `r2Program`. The existing `Ir.Program.toRust?_eval` and `toWgsl?_eval` were not
  applied.
- Whether R3 also agrees when only the result fits in 64 bits, as `r2Word_agrees` shows for R2.
  W2 addition is modular in `2^64`, so this is expected (Judgement) but not proven.
- Any frontend that could carry `Int` (`PHASE3.md` 4.3).
- Other models, operations or representations, and toolchains other than `v4.36.0`.
