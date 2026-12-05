# end-to-end-reuse: pre-registration

This document was written before any definition, proof or measurement of the experiment. It
fixes the question, the models, the quantities and how they are counted, the hypotheses, the
acceptance and refutation criteria, and how refused models are handled, so that the results in
`README.md` can be read against it. It is not updated as the experiment changes; a later
deviation is recorded in `README.md` with its reason.

## 1. Question

`end-to-end-request` states a strict compilation request (a model read by the frontend of
`model-frontend`, an open Rust or WGSL adapter of `target-capabilities` after the `u32` rewrite
pass of `transform-composition`, a comparator contract of `conformance-harness`) and proves, for
every request, that a compiled artifact returns the model's denotation and that a request a
layer cannot meet is refused. It was demonstrated on the three functions that
`model-frontend-models` had already read (xoshiro128 output, SWAR byte comparison), chosen
together with the request.

Issue #373 asks that reuse be measured by model-specific translation and proof effort, target
adapter effort, independent consumers and regression evidence, not by code volume or the
number of experiments, and that unsupported cases and tradeoffs be recorded. Applied, without
changing it, to existing models that it was not designed with, what does the request cost per
model and per target, which models does it refuse and why, and what breaks?

## 2. Models and why

Four existing models, chosen before any of them was tried, to cover both outcomes:

| Model (experiment) | Function | Why | Expected outcome |
| --- | --- | --- | --- |
| integer-prng | `IntegerPrng.step`, the xorshift32 step | It reaches Rust and WGSL through an IR and lowerings of its own (inventory section 1.5: "own IR"), the largest per-model path among `u32` models; it is in the frontend's fragment (`let`s, xor, shifts by constants). | compiles |
| crc16 | `Crc16.crcMagicId`, CRC-16/CCITT-FALSE over six bytes | Its hand-written program reassigns variables (`assign`), which the frontend never generates, so the generated program differs from the hand-written one and the existing lowering theorems about it do not apply; its specification proof (`bv_decide`) is substantial. It tests what a model must still prove when its program is not reproduced. | compiles |
| splitmix64 | `Splitmix64.mix` and `Splitmix64.next` | 64-bit words (`BitVec 64`), realized in the shared IR as pairs of `u32` (`U64`), and a result of two words. Candidate of slice 1 of the inventory for a capability difference. | refused |
| two-sum | `TwoSum.twoSumErr Binary32.rne` | binary32 arithmetic on bit patterns of type `BitVec 32` (family `F32Program`): the parameter type is in the fragment, the operations are not. | refused |

The request, the frontend, the adapters, the pass, the comparator contracts and the model
experiments are not changed. If a model can only be measured by extending the request or the
frontend (for example with `U64` or `f32`), it is not extended: the refusal and its reason are
the result, and the extension is reported as work, not done.

## 3. Quantities and how they are counted

Every count is produced by a script from files of the repository, recorded by `check.sh` with
`scripts/tested-claims.py` and verified against the manifest; none is written by hand. The
counts of lines and theorems are a proxy for effort, not a measurement of it, as in
`end-to-end-request` (its H6) and the inventory (`docs/compiler-architecture-inventory.md`,
section 1.5 and its appendix, which count by identifiers found in an experiment's own files).

Declarations are counted with `count.py` of `end-to-end-request`, used unchanged: a
declaration is a `def`, `theorem`, `abbrev` or `model_frontend` command and its indented lines,
without its doc comment; `inductive`, `structure` and `instance` are not counted, so a baseline
that has them (integer-prng's own IR) is a lower bound. The lists are in a file `reuse.txt`
of this experiment, by group:

- **before.M (baseline).** For each compiled model M, what M's own experiment writes to take
  the model from its reference definition to Rust and WGSL ASTs with their theorems: the IR
  program or the IR of its own and its semantics, checks, lowerings, the ASTs, the lowering
  theorems, the proof that the program returns the reference, and helper declarations used
  only by these. Not counted: the reference definitions; declarations that only restate shared
  theorems under the model's names for a crate manifest; generators, APIs and contracts beyond
  the function (integer-prng's safe API and nonzero contract, which the request does not
  reproduce; see H3).
- **spec.M.** Lemmas of M's experiment about the reference alone (not mentioning the IR or an
  AST) that the after cites. They would be written with or without the request and are in
  neither before nor after; they are reported so that a small after is not read as no proof.
- **after.M.** What this experiment adds for M: the definition read by the frontend, the
  `model_frontend` command, the theorem from the definition to the reference, the requests,
  the end-to-end theorems and the suites of the report.
- **target.T.** The Lean declarations this experiment adds for the target T (Rust, WGSL).
  Expected: none; the targets of `end-to-end-request` are used.
- **runner.M and vectors.M.** The non-comment lines of the Rust runner adapter for M (the
  `Target` of `conformance-harness`) and of any script that turns M's existing vectors into the
  runner's format or adds an oracle.

Consumers and regression, counted at the base revision `6a8d9da` and at the head:

- **Independent consumers of the request:** the experiments other than `end-to-end-request`
  whose `lakefile.toml` requires it (base: 0). **Of the shared runner:** the Rust files outside
  `conformance-harness` that include its `runner/harness.rs` (base: 2, both in
  `end-to-end-request`). A consumer written by the same author in the same series of changes is
  a separate package, not an independent team; this is reported with the count.
- **Regression evidence:** (a) the experiments this one requires are unchanged since `6a8d9da`
  (`git diff --quiet`, a check of `check.sh`); (b) each compiled model's vectors are accepted by
  an independent oracle before any run; (c) the Rust runs pass under the request's contract;
  (d) `end-to-end-request/check.sh` exits 0 at the head, run once and recorded in `README.md`.

## 4. Hypotheses

- **H1 (compilation by composition).** For integer-prng and crc16, a request for Rust and one
  for WGSL with the guarantee `exact-bits` compile, and each artifact's AST returns the existing
  reference (`IntegerPrng.step`, `Crc16.crcMagicId`) on every input. The proofs apply
  `compile_ok` and `compile_sound` of `end-to-end-request`, the `denote_eq` theorem that the
  frontend adds, and one theorem per model from the definition read to the reference, which may
  cite spec.M; no theorem here reasons about an IR program or a target AST.
- **H2 (effort).** For each compiled model, after.M has fewer lines and fewer theorems than
  before.M; target.Rust and target.WGSL add no declaration; the runner adapter of each model is
  of the size of those of `end-to-end-request` (29 and 28 lines).
- **H3 (refusal, not weakening).** `model_frontend` refuses `Splitmix64.mix` (a parameter of type
  `BitVec 64`), `Splitmix64.next` (a result that is a pair) and the TwoSum error term on
  `Binary32.rne` (operations outside the fragment), with an error that names the cause, before
  any model or request exists. The refusal is an elaboration error required by `#guard_msgs`
  (tested), not a value of `Unsupported`, which only exists once a model does. integer-prng's
  nonzero contract and safe API (`NonZeroU32`) cannot be stated in a request, whose guarantee is
  a comparator contract; that is recorded as unsupported, not tested.
- **H4 (execution).** The Rust text of each artifact compiles with rustc `-Dwarnings` and the
  runner of `conformance-harness` passes it on the model's vectors: crc16's from its generator,
  accepted first by its `check_vectors.py`; integer-prng's from `generate oracle`, turned into
  the runner's format by a script that recomputes xorshift32 independently in Python and
  accepts the lines first. The run records are checked by `verify_record.py`. The WGSL text is
  validated by naga. A mutant (integer-prng with the last shift 5 changed to 6) compiles for
  both targets and its Rust run fails.
- **H5 (consumers and regression).** Consumers of the request rise from 0 to 1 and of the shared
  runner from 2 to 4; the regression evidence (a) to (d) holds.

## 5. Acceptance and refutation

- H1: theorems listed in `Axioms.lean`, depending on `propext`, `Classical.choice` and
  `Quot.sound` only, except the crc16 theorems that cite `bv_decide` lemmas of crc16, which may
  also depend on `Lean.ofReduceBool` and are named with `--native` in `check.sh`. **Refuted** if
  a compiled model needs a theorem about its IR program or AST, a change to a required
  experiment, or a new target declaration.
- H2: **refuted** for a model if its after has as many lines or theorems as its before or more;
  **refuted** for the targets if a target declaration is needed. A refutation is a result and is
  reported, not repaired by changing what is counted.
- H3: **refuted** if `model_frontend` accepts any of the three definitions (that would be a
  silent reading of 64-bit or binary32 arithmetic as something else).
- H4: `check.sh` runs rustc, the oracles, the runner and naga, checks the records, and verifies
  the tested claims against what it observed, with a teeth control (`tested-claims.py teeth`).
  **Refuted** if a run under `exact-bits` fails for a compiled model, or the mutant's run passes.
- H5: the counts are recorded by `check.sh`; **refuted** if a required experiment changed or
  `end-to-end-request/check.sh` fails.

## 6. Negative controls

1. The integer-prng mutant (H4): compiles, Rust run verdict `fail`.
2. The three refused definitions (H3), required by `#guard_msgs`; `check.sh` shows that one of
   the blocks fails once its definition is replaced by one in the fragment.
3. A wrong tested value: the manifest with one count changed fails verification.

## 7. What will not be claimed

That lines and theorems measure the effort of adding a model or a target; that the request
covers families other than the scalar `u32` `Ir.Program`; that the WGSL artifacts run on a GPU
or that their Lean semantics was evaluated on the vectors (the evaluation of `end-to-end-request`
is in its executable root, which cannot be imported); that four models represent the
experiments of section 1.5 of the inventory; that the consumers counted are independent of the
author of the request.

## 8. Placement

One unit, `end-to-end-reuse/package`, proposed for `retain` only. `scripts/placement-collect.py
graph` and `lake exe assess` of `governance/`, run on the package with the requirements above:
for `evidentc-core` the dependency closure is `forbidden` (it reaches `end-to-end-request`, the
model experiments and the other layer experiments); `retain`, `test-infrastructure` and
`model-kernel` have no closure rule. It is not a `model-kernel` (it spans four problems and
generates no kernel of its own), and not `test-infrastructure` (it holds measurements and
instances for named models, so `common.generality` would not hold). It is a record of a
measurement, which is what `retain` holds.
