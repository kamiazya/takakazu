# Safety oracles: independent falsifiers for the safety claims of generated code

Research record for kamiazya/takakazu#563 ("Design independent benchmarks and falsification
controls for formal security assurance"). Base revision: `origin/main` at
`07e05fec5486ddc586467865028bba37da31c8e7`. This branch is a research record, not for merging.
It changes no product code, no test suite and no policy file.

## 1. Pre-registration (written before any measurement)

### Question

For each safety property that the existing generated Rust and WGSL is claimed to have, is there
an oracle that does not come from the generator (or from the model the generator is proven
against) and that could falsify the claim; are the boundary inputs of that property exercised;
and does a falsification control show that the oracle catches a planted defect?

Properties in scope (existing features only; no security semantics are redesigned):

- P1 no out-of-bounds array access in emitted Rust/WGSL;
- P2 no unguarded division or remainder by zero;
- P3 defined integer overflow behaviour (wrapping where the IR says wrapping, and the four
  policies of `experiments/overflow-policy`);
- P4 no panics on in-range inputs (division, index, shift amount, arithmetic overflow, and the
  `unsafe NonZeroU32::new_unchecked` of `xorshift32_next`);
- P5 parameters stay within declared ranges (contract `requires`, clamped index parameters,
  masked shift parameters, result ranges such as `value < bound`).

### Hypothesis

H: some claimed safety properties are checked only by the generator's own model (the Lean IR
check and the lowering theorems) or by acceptance (rustc compiles, naga validates), and their
boundary inputs are not all exercised by an independent oracle.

Refutation condition: H is refuted if every claim in the claims table has at least one
independent falsifier that is run by an existing suite and exercises every boundary value
listed for that claim in section 3.

### What counts as an independent falsifier

An oracle is independent when its expected result is not computed by the generator, by the IR
check, or by the Lean model that the lowering is proven against. Kinds, strongest first:

1. **External reference semantics**: an implementation written from a published definition
   (Rust reference / std documentation, WGSL specification, a C reference such as OpenBSD
   `arc4random_uniform`), e.g. a Python model or Rust std's `checked_add`.
2. **Target run-time check**: the target itself trapping on the defect (Rust panics on
   `/ 0`, `% 0`, an out-of-bounds index, and, with overflow checks on, on overflow and on a
   shift amount of 32 or more). Independent of the generator, but only for executed inputs and
   only in the build profile that keeps the check.
3. **Acceptance**: rustc lints (`arithmetic_overflow`, `unconditional_panic`) and naga
   validation. Independent, but only sees constant (const-expression) defects.
4. **Boundary enumeration derived from the type**, not from the generator: for `u32`
   {0, 1, 2^31-1, 2^31, 2^32-2, 2^32-1}, signed views {i32::MIN, -1, 0, i32::MAX}, byte
   {255, 256}, divisor {0, 1, max}, shift amount {0, 31, 32, max}, index {0, len-1, len,
   clamp edge, clamp edge + 1}, array length {1}.

The Lean vectors (`generate oracle`, `generate vectors`) are a separate Lean definition (a
"value model") from the IR program, but they come from the same repository and the same
authors and are the model the lowering is proven against. They are recorded here as
**model oracles**, not as independent ones.

### CWE mapping (a mapping, not a certification)

| Property | CWE (mapping only) |
|---|---|
| P1 | CWE-125 out-of-bounds read, CWE-787 out-of-bounds write, CWE-129 improper validation of array index |
| P2 | CWE-369 divide by zero |
| P3 | CWE-190 integer overflow or wraparound (where wraparound is not the declared policy) |
| P4 | CWE-248 uncaught exception (a Rust panic), CWE-617 reachable assertion |
| P5 | CWE-1284 improper validation of specified quantity in input, CWE-20 improper input validation |

The mapping states which weakness class a falsifier would observe. It is not a claim that
the generated code is free of that class, and success on these fixtures does not generalise to
any other weakness or program.

### Evaluation criteria (fixed before running)

For each claim: (a) status in the repository (proven / tested / assumed / unknown); (b) the
independent falsifier that an existing suite runs, if any, and its kind (1-4); (c) whether each
boundary value of section 3 is exercised by that falsifier; (d) a falsification control: a
planted defect in a scratch copy, which the falsifier must be observed to catch, and a correct
copy it must be observed to pass. A control that cannot be run without a cargo or Lean build is
recorded as **unknown** with the exact command, not as passing.

Negative-control rule: every falsifier in `controls.py` is first run on the unmodified input
(must pass) and then on each planted defect (must fail). A falsifier that passes a planted
defect is reported as **blind** to it, which is a result, not an error of the script.

## 2. Reproduce

```sh
python3 -I research/safety-oracles/controls.py   # about 6 s; writes research/safety-oracles/out/results.json
```

Environment of the recorded run: Python 3.13.18, naga-cli 30.0.2 (section N; reported as unknown
without it), x86_64 Linux, base revision above. No cargo, rustc or Lean process was run. Inputs
read: the committed vectors and WESL of `tests/generation/expected/` and
`experiments/overflow-policy/check_vectors.py` (run unmodified as a subprocess). Exit code 0
means every unmodified copy passed its oracle and every planted defect was detected or blind
as the script's `expected` field states; `out/results.json` holds every record. Those
expectations are not pre-registered predictions: see section 8.

## 3. Claims and independent falsifiers

Status uses the repository's vocabulary. "Independent falsifier" is the strongest one an
existing suite actually runs (kinds 1-4 of section 1). Full records: `claims.json`.

| Claim | Status in the repo | Independent falsifier run by a suite | Boundary gap | Result |
|---|---|---|---|---|
| P2 `guarded_div_rem`, Rust | proven (AST model) + assumed (semantics, printer) + tested | kind 2: Rust panics on `/ 0` in `cargo test`; values against the Lean model only | dividend `t = 2^32-1` never occurs (0 of 326 rows) | falsifier exists |
| P2 `guarded_div_rem`, WGSL | proven + assumed + tested (naga, grep) + unknown (GPU) | kind 3 (naga, constants) and a text grep for the guard | no WGSL execution in CI | **syntactic only** |
| P2 IR divisor rule, general | proven | kind 3 for fuzzed programs (compiled, never run); kind 2 where an experiment runs its Rust | fuzzed programs never executed | model + acceptance for the general case |
| P3 overflow policies (13 functions) | proven + tested (Python, Rust std, lavapipe) | kind 1: `check_vectors.py`, Rust std on 2^24 pairs | none found | **strongest**; blind to `+` printed for `wrapping_add` (built with `-O`) |
| P3/P4 `wrapping_add` printing | assumed (printer) | kind 2 only in `tests/generation` (debug `cargo test`) | experiments run `-O` | covered by one suite (predicted, not run here) |
| P4 run-time shift amount < 32 | proven | **none executed**: only a debug-build panic would show it, and no suite runs such code in debug | `s` = 31, 32 not exercised; `s` = 40, max only under `-O` | **model-only** |
| P4 constant shift < 32 | proven + tested | kind 3 with controls (rustc lint, naga) | none | falsifier exists |
| P1 constant indices (`array_state`) | proven + tested (compile, validate) | kind 3 (rustc, naga constant index) | no `index = len` control in the suite | acceptance only |
| P1 run-time indices (`IndexedProgram`) | proven | kind 2 for Rust that an experiment executes; **none** for WGSL (no trap; naga accepts run-time indices) | length-1 arrays and fuzzed programs never executed | model-only for WGSL |
| P1/P5 gather clamp `min(k, 7)` | proven + tested | kind 1 (Python) and kind 2 (Rust bounds check) | `k` = 1, 6, 9 absent; `k = 9` is the pre-registered "clamp edge + 1" (the first `k` whose unclamped read reaches `index = len`) | falsifier exists; clamp edge + 1 not exercised |
| P4 `unsafe new_unchecked` (nonzero) | proven (bv_decide, trusts `Lean.ofReduceBool`) + tested (`--exhaustive` only) | a test-oracle value assertion over all nonzero inputs, run in `--release` and only with `--exhaustive`; not a trap: in release `new_unchecked(0)` is undefined behaviour, and `debug_assert` is off | none with `--exhaustive` | falsifier exists |
| P5 contract `requires state != 0` | assumed (Rust type; WGSL nothing) | kind 3 (compile_fail doctest) for Rust; none for WGSL | WGSL path is fed input 0 by design | assumed, and stated so |
| P5 `bounded_u32_try` value < bound | proven + tested | kind 1 (Python from OpenBSD C) | none | falsifier exists |

## 4. Falsification controls (observed)

All rows below were observed by `controls.py` at the base revision. "Detected" means a panic or
a value different from the independent oracle on at least one existing input; "BLIND" means
the planted defect gives the oracle's value on every input.

**G, `guarded_div_rem` (committed vectors, 326 rows: 70 boundary, 256 random).** The
independent Python oracle (written from the Rust doc comment and u32 semantics) equals all 326
committed rows; a copy with one flipped quotient bit gives exactly one mismatch.

| Planted defect | rust-debug | rust-release | WGSL semantics |
|---|---|---|---|
| guard dropped (`t / d`) | detected, 15 rows (panic) | detected, 15 (panic) | **BLIND** (0) |
| guard value `1` made `0` | detected, 15 (panic) | detected, 15 | **BLIND** (0) |
| guard value `1` made `2` | detected, 13 | detected, 13 | detected, 13 |
| guard condition negated | detected, 296 | detected, 296 | detected, 281 |
| `wrapping_add` printed as `+` | detected, 186 (panic) | **BLIND** | **BLIND** |
| `wrapping_add`/`_sub`/`_mul` made saturating | detected, 186/156/296 | same | same |

The WGSL blindness is a property of WGSL, not of the tests: a run-time `e1 / 0` is `e1` and
`e1 % 0` is `0` (WGSL § 8.8, as `Evidentc/Ir.lean` also states), which are `t / 1` and `t % 1`.
So in WGSL the guard `select(d, 1u, d == 0u)` changes no value, and no output comparison, GPU
included, can falsify its absence. The same holds for `bounded_u32_try` (section B: guard
dropped is detected by a Rust panic on the 9 bound-0 inputs and blind in WGSL). naga accepts the
dropped guard and rejects `t / 0u` (section N, observed).

**O, overflow-policy (transliteration of the emitted expressions as its README prints or
describes them).** Inputs: the experiment's 14 edges in all pairs plus its 4096 SplitMix64
pairs (reproduced from `Main.lean`, 55250 argument lists), and a type-derived set of 21 values.
This oracle (from the Rust std documentation) and the experiment's `check_vectors.py` agree on
all 4473 spec-set inputs. The experiment's own `check_vectors.py`, run unmodified on a vectors
file written from each copy: unmodified exit 0 (55250 vectors); each of 7 defects exit 1
(u32 saturation check dropped; checked flag constant 1; signed overflow test made unsigned;
i32 saturation bound off by one; widening carry dropped; cast compare `<=`; byte clamp `<=`).
`wrapping_add` printed as `+` exits 0: it is value-equivalent under `-O` and WGSL, and the
experiment builds `vectors_cpu.rs` with `rustc -O`. The type-derived extra values detected no
defect that the existing edges missed.

**S, shift by a run-time amount (scalar-params `heat_advance`, `>> (s & 31)`).** The oracle here
is not independent: it is the IR's shift contract (`shrBy`, `a >>> b.toNat`, 0 for `b >= 32`)
applied to the amount the model states, `s & 31`, which is the program's own expression. The
blindness result does not depend on it: `controls.py` also compares the copy with the mask
dropped against the unmodified copy, oracle-free, and they differ on no input under
rust-release and WGSL semantics (both take the amount modulo 32) and differ under rust-debug
(panic). With the mask
dropped: rust-debug detected (12 of 42 existing inputs, panic); rust-release and WGSL BLIND on
all 42 existing and 72 spec inputs, since both take the amount modulo 32. The heat vectors
include `s = 40` and `2^32 - 1` but are run with `-O`.

**I, gather index (scalar-params).** Index traces over `src` of length 16: clamp dropped,
clamp `else 9`, clamp test `<=` and clamp `k < 9 else 8` are each detected on the existing
`k` values {0, 3, 7, 8, 1000, 2^24+1, 2^32-1}; the first two index out of bounds in Rust for
`k >= 9` (resp. `k >= 8`).

**X, xorshift32 nonzero (the `unsafe new_unchecked`).** Committed vectors equal Marsaglia's
xorshift32 (13, 17, 5) on 1088/1088 rows, and `array_state` equals the xoshiro128 state update
on 280/280. The step is linear over GF(2) with rank 32, so no nonzero word maps to 0, for all
inputs, independently of the Lean proof. `^=` made `&=` in the first or third line: witness
input 1 maps to 0 (detected). `^=` made `|=` in the second line: the step is then not linear,
and no witness was found in the candidate set (single bits, pairs of bits, low runs); that is
not a proof that it preserves nonzero.

**N, naga 30.0.2 on the committed WESL (`public` removed).** Unmodified: accepted (3 files).
`(*state)[4u]`: rejected ("Accessing index 4 is out of [0] bounds"). `t / 0u`: rejected
("Division by zero"). `<< 32u`: rejected ("Shift amount exceeds the bit width"). A run-time
index `(*state)[(*state)[0u]]` and the dropped division guard: accepted. Acceptance sees
constants only.

## 5. Verdict on the hypothesis

H is **not refuted (supported)** at this revision. Every claim has a proof in the model, but
three claims have no independent falsifier that runs on their boundary: the run-time shift
amount bound (P4; only a debug-build panic would show it, and no suite runs that code in
debug), WGSL index bounds at run time (P1; WGSL never traps and naga accepts run-time indices),
and the WGSL division guard (P2; value-unobservable by the WGSL definition, checked only by a
text grep). Boundary values not exercised by any falsifier: `t = 2^32 - 1` in `guarded_div`,
`s = 31`/`32` exactly for run-time shifts, `index = len` as a suite control for constant
indices, and length-1 arrays at run time.

Claims with a strong independent falsifier and boundary coverage: the overflow policies
(Python and Rust std, boundary pairs, coverage assertions), `bounded_u32_try` (OpenBSD C
reference), constant shifts, and nonzero preservation (with `--exhaustive`).

Claims with an independent falsifier but a boundary gap: the Rust side of `guarded_div_rem`
(the dividend `t = 2^32 - 1` occurs in 0 of 326 rows) and the gather clamp (the pre-registered
"clamp edge + 1", `k = 9`, is never exercised).

No defect was found in the generated code. The blind spots are blind spots of the oracles;
in each case the production configuration (rustc `-O`, WGSL) gives the same value with or
without the safety construct, so a missing guard or mask there changes no result. The only
observable consequence would be a panic in a debug build of a downstream consumer.

## 6. Gaps (proposals, not changes)

1. Run the emitted Rust of the experiments once in the debug profile (overflow checks on) on
   their existing vectors; this makes run-time shift amounts and `+`-for-`wrapping_add`
   printing falsifiable, with the boundary values that already exist.
2. Add `t = 2^32 - 1` (with `d = 0` and `d = 2^32 - 1`) to the `guarded_div` boundary rows, and
   an external (non-Lean) value oracle to `tests/generation`, as the experiments already have.
3. State in the claims that the WGSL division guard is not observable at run time, so its
   evidence is the text grep and the proof, not a test.
4. For WGSL index bounds, record three points: WGSL does not trap on an out-of-range index,
   so no run-time trap can falsify the claim; the fuzzed indexed programs are never executed;
   and a value comparison (a GPU run against a reference) can still catch a defect that reads
   a different cell, as section I shows for the clamp defects under the clamping model.
5. Add `k = 9` (clamp edge + 1) and `k = 1`, `k = 6` to the gather vectors.

## 7. Limitations

- The transliterations in sections O, S, I and B are written from the emitted text that the
  READMEs print or describe, not from freshly generated files (generating them needs a Lean
  build). A defect in a transliteration would make a control vacuous; the unmodified copies
  passing their oracles on every input is the check against that, not a proof.
- The target semantics are modelled in Python from the Rust reference and WGSL § 8.8/8.9,
  and the out-of-bounds WGSL outcome is modelled by one allowed behaviour (clamping); they
  were not observed on rustc or a GPU here. The rust-release masking and wrapping are as
  `Evidentc/Target/Rust.lean` documents.
- Detection counts are on the listed inputs only; "no miss observed" is not a proof.
- The CWE mapping is a mapping of what each falsifier would observe, not a certification.
- Not attempted (needs a cargo or Lean build): the generation suite's debug `cargo test`
  (`bash tests/generation/check.sh`), the exhaustive nonzero run
  (`bash tests/generation/check.sh --exhaustive`), the rustc side of the constant-index
  control, and executing fuzzed indexed programs (no harness exists). Their status here is
  unknown.
- The WGSL specification text could not be fetched in this environment (w3.org was not
  reachable), so the section numbers and the run-time division and shift rules cited here
  rest on the repository's own comments (`Evidentc/Ir.lean`, `Evidentc/Target/Wgsl.lean`),
  not on a reading of the specification.
- SARD and SV-COMP (named in the issue) were not evaluated; this record covers only the
  repository's existing generated code.

## 8. Pre-registration gaps

Commit `99d8363` pre-registered the question, the hypothesis, the falsifier kinds, the
type-derived boundary values, the CWE mapping and the evaluation criteria. It did not contain
everything its refutation condition refers to. First committed in `c658c2c`, together with the
measurements, were: section 3 (which the refutation condition names), the 13-claim list, the
per-claim boundary lists, and the `expected` detection tables (`E` dicts) in `controls.py`
(sections G, O, S, I, B). The expectations were written while the inventory was being read and
before `controls.py` was first run, but nothing on the branch shows that order, so they are
not pre-registered predictions. Read them as recorded outcomes that the script re-checks on
every run.
