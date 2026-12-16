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

## 2. Results

Written after the measurement; see sections below.
