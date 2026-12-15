# Type realization: hypotheses and evaluation methods

This document is written before any experiment on the question below is run. It fixes the hypotheses, what would support or refute each, and how each is evaluated, so that the later report (`docs/type-realization.md`) can be read against it. Nothing here is a result. Where a statement about a tool or a language was not checked for this document, it is marked *not verified*.

## 1. Question and scope

**Question.** Can mathematical types, executable representations and target-language types (Rust, WGSL/WESL) be managed as three separate things, linked by explicit evidence, so that a caller gets a target-native API (dimensions, representation invariants, algebraic abstraction in its types) without losing the mathematical guarantee, while a shader specializes the same model to the operations it has?

**In scope.**

- A comparison of three layers on small examples: the mathematical domain and its laws; the executable representation and its operations; the target type and API. For each boundary: what is preserved, erased, checked, specialized or unavailable.
- Interpretation relations between a representation and a domain, for one exact and one approximate or partial realization, and how their obligations compose.
- Three worked examples: an algebraic one (monoid scan), a shape-indexed one (matrix product), a refinement one (nonzero PRNG state).
- A capability assessment of Rust and WGSL/WESL at the versions this repository pins.
- The existing concrete approach (each model chooses its representation before lowering) as one of the alternatives compared.

**Out of scope.** These are limits of the question, not omissions:

- No redesign of `Evidentc` or `evident-std`, and no change to either by these experiments. A successful experiment implies no admission to a shared core; that is decided by `docs/placement-policy.md`.
- No general-purpose compiler from Lean to Rust, and no universal mathematical IR.
- No weakening of an existing guarantee or check.
- No new arithmetic or error analysis that the experiments on numerical representations, conversions, refinements and dimensions already contain; they are reused through Lake path dependencies.
- Typestate, units in target types and ABI/layout are assessed as follow-up questions, not implemented.

Target-specific facts (what rustc or naga accepts) are kept apart from mathematical theorems throughout. A negative result (a hypothesis refuted, a capability unavailable) is a valid outcome and is reported as such.

## 2. Current state, confirmed from the repository

Everything in this section was read from the files named.

**The IR has two value types and no parameters.** `Evidentc/Ir.lean` defines `Ty` with the constructors `u32` and `f32` only. Its programs are `Program` (named `u32` parameters, one `u32` result), `ArrayProgram` (several result words), `F32Program` (typed parameters, an `f32` result), and the indexed programs `IndexedProgram` and `F32IndexedProgram` (`Evidentc/Ir/Indexed.lean`, `Evidentc/Ir/F32Indexed.lean`), whose array length `len` is a number fixed in the program. The semantics is `BitVec 32`; the `f32` part is stated over any `Binary32Ops` and instantiated at `Binary32.rne`. A 64-bit value is a pair of `u32` expressions (`Evidentc/Ir/U64.lean`, `Pair`). There is no type variable, no value parameter, no trait or law, and no refinement in the IR.

**The target ASTs mirror that.** `Evidentc.Rust.Ty` and `Evidentc.Wgsl.Ty` (`Evidentc/Target/Rust.lean`, `Evidentc/Target/Wgsl.lean`) each have `u32` and `f32` only. The function forms are `FnDef`, `U32FnDef`, `F32FnDef`, `ArrayFnDef` and `InPlaceFnDef`. Neither AST has generic parameters, traits, const generics, newtypes or structs.

**Lowering is proven against the AST semantics, not against the tools.** For example `Ir.Program.toRust?_eval`, `Ir.Program.toWgsl?_eval`, `Ir.ArrayProgram.toRust?_eval`, `Ir.F32Program.toRust?_eval` (`Evidentc/Ir/RustLower.lean`, `Evidentc/Ir/WgslLower.lean`). That the AST semantics agrees with rustc or a WGSL implementation, and that the printers print text that parses back to the same AST, is assumed (the module comments of the two target files; `experiments/integer-prng/README.md`). `scripts/check-generated.sh` compiles emitted Rust with rustc (`-Dwarnings`) and validates emitted WGSL with naga.

**WESL.** `Evidentc/Wesl/Package.lean` models a package layout and item imports on an abstract representation. Its comment lists what it leaves out of the WESL specification, conditional translation (`@if`) among them. Generated kernels use no WESL-only syntax in function bodies (`experiments/integer-prng/README.md`).

**Three layers in existing experiments.**

| Experiment | Mathematical domain and laws | Executable representation and operations | Target type and API | What today's lowering erases |
| --- | --- | --- | --- | --- |
| `experiments/binary-format` | `Format` (precision, exponent range, field width), `Val`, rounding in four directions; `laws` proves `Laws F` for every valid format | `Evidentc.Binary32` on `BitVec 32`; agreement at binary32 by `add_agrees`, `sub_agrees`, `mul_agrees`, `div_agrees`, `ofRat_agrees`, `enc_dec` | none generated: the experiment prints vectors and claims, compared with Rust `f32` and `f64` | the format parameter. Only the binary32 instance, round to nearest, reaches a program; `binary16_differs_from_binary32` shows that the instance matters |
| `experiments/prefix-xor`, `experiments/block-scan` | prefix parity at every width, composition `prefixXor_append`; block summaries form a monoid (`combine_assoc`, `false_combine`, `combine_false`, `act_combine`, instances of `Std.Associative` and `Std.LawfulIdentity`) | `ArrayProgram` on `u32` words; `program_eval`, `program_chain`, `program_summary` | `pub fn prefix_xor(q: u32, s: u32) -> [u32; 2]`, `fn prefix_xor(q: u32, s: u32) -> array<u32, 2>` | the width parameter (two fixed widths are emitted), the monoid (the caller sees words, not a law), and that the state word is one bit |
| `experiments/integer-prng` | `step` on 32-bit states; `step_zero`, `step_ne_zero`; the contract `stepContract` with `stepContract_sound` | core IR on `BitVec 32`; `Ir.eval_lower`, `rustStepOf_eval`, `wgslStepOf_eval` | Rust: `xorshift32_next(state: NonZeroU32) -> NonZeroU32` with `new_unchecked` justified by the theorem; `gpu_seed_buffer(&[NonZeroU32])`. WGSL: `fn xorshift32_step(state: u32) -> u32` | in WGSL the refinement is erased and moved to the host. In Rust it is kept, but the API around the step is fixed text in the generator, not derived from the contract |
| `experiments/dimensioned-quantities` | `Dim`, `Quantity d` indexed by dimension, exact scales; `Model.den_gauge` | an `f32` program of the IR after `Model.toIr`; `Model.erase_sound`, `Model.rust_sound`, `Model.wgsl_sound` over exact rational arithmetic | `pub fn rayleigh(wavelength_nm: f32) -> f32`; the units appear in a comment and in the manifest | every unit and dimension. The check happens before lowering; the target type carries nothing |

**Related facts used below.**

- `experiments/conversions` defines four kinds of conversion as predicates, `IsExact`, `IsRounded`, `IsChecked`, `IsBitcast` (`Conversions/Kinds.lean`), and proves that a bitcast keeps no value (`bitcast_not_value`) and that Rust's `as` differs from WGSL's conversion out of range (`rust_not_wgsl`). This is already an example of one machine word read as different mathematical values.
- `experiments/refined-values` carries a property with a value (`Refined`, Lean's `Subtype`), proves when a check can be erased (`erase_run`, `checkFree_ne_of_rejects`), and proves that real positivity does not give rounded positivity (`real_positive_not_rounded`, `rounded_operands_lose_positivity`, `flush_loses_positivity`). It records that the IR rejects an unguarded remainder even under a contract (`unguarded_rejected`) and that evidence reaching the lowering is unknown.
- `experiments/reference-realization` compares a program with an independently proven enclosure (`enclose_sound`, `measureWith_within_sound`), separating a universal proven bound from sampled agreement.
- A compile-fail test already exists as a pattern: `experiments/integer-prng/check.sh` requires rustc to reject `host_reject_u32.rs` with E0308, and `experiments/dimensioned-quantities/negative/` holds Lean files that must fail to elaborate.

**Toolchain facts that constrain the experiments** (from `.github/workflows/experiments.yml`, `lean-toolchain`, `crates/evident-kernels/Cargo.toml`; the crate was retired later, in [#622](https://github.com/kamiazya/takakazu/pull/622), and the WESL linker crate is now used by `tests/generation/expected`):

- Lean `v4.19.0`. Evidentc and evident-std depend on Lean core only; mathlib is used only in an experiment that requires it.
- rustc `1.97.1`, selected per experiment with the tool `rust-toolchain` in `ci.json`. Only stable features of that version count as available.
- naga-cli `30.0.2`. It validates WGSL; it does not link WESL.
- The WESL linker is available only as the crate `wesl = "=0.6.0"`, which `crates/evident-kernels` uses under cargo. No experiment job installs a WESL command-line tool, and a new tool needs a workflow edit. An experiment that needs linking or conditional translation must either use that crate through cargo with a committed lock file, or state the WESL question as unanswered.
- CI runs on x86_64 Linux. GPU execution is not repeated on every pull request (`tests/gpu-conformance` keeps records of runs on a software Vulkan driver).

## 3. Hypotheses

Each hypothesis is falsifiable. "Method" names the kind of evidence: a Lean theorem (with its axioms reported through `scripts/check-axioms.py`), a compile-fail test with the pinned rustc, validation with the pinned naga, a measured cost, or a negative control that the check must reject.

### Layers and realizations

**H1. The three layers can be stated separately without changing the IR.** A realization is a record of a mathematical domain with its operations, a representation type with its operations, and an interpretation relation between them; it can be written in Lean on top of the existing libraries, and the relation is many-to-many across the repository's examples.
- *Supports:* one definition of realization that is instantiated (a) by two different representations of one domain (a 64-bit word as `BitVec 64` and as a pair of 32-bit words), and (b) by one machine type realizing several domains (`BitVec 32` as integers modulo 2³², as natural numbers below a bound, as a vector of 32 bits under xor, as a binary32 value), each with a theorem.
- *Refutes:* an instance needs a change to `Evidentc`, or the relation has to be a total function in one direction for the theorems to go through (then partial and many-valued readings, such as NaN payloads, fall outside it; that limit is recorded).
- *Method:* Lean theorems; a negative control in which a wrong reading (a bitcast used as a value conversion) fails to satisfy the realization.

**H2. Exact realizations compose without new obligations.** If each operation of the domain is preserved exactly on a stated domain of validity, the composite of two exact realizations is exact on the intersection of the domains carried back along the first, and nothing else needs to be proven.
- *Supports:* a composition theorem stated once and used for at least two chains.
- *Refutes:* a chain of two exact realizations whose composite fails outside a condition that neither states. It is recorded as a counterexample.
- *Method:* Lean theorem; a kernel-decided counterexample for a chain where the domain condition is dropped (wrapping outside the range).

**H3. Approximate and partial realizations compose only with explicit error and domain terms, and are not closed like exact ones.** The obligations of a composite are a domain condition and an error bound built from both parts (the first error carried through the second operation, plus the second), and a composite of two correctly rounded steps is in general not a correctly rounded step.
- *Supports:* a composition theorem with those two terms, and a concrete double-rounding counterexample decided by the kernel.
- *Refutes:* the composite always equals the single rounding on the examples (then the stronger statement is investigated), or no bound of the stated shape can be proven without analysis that belongs to the numerical experiments (then the limit is recorded and the hypothesis is left unknown).
- *Method:* Lean theorems reusing `IsRounded` and `IsChecked` of `experiments/conversions`; kernel-decided counterexamples.

**H4. The link from target execution to the formal AST is a separate, weaker link, and can be scoped as such in the same record.** Every chain of evidence has the form: domain to representation (proven), representation to IR program (proven), IR to target AST (proven by the existing lowering theorems), AST to tool behaviour (assumed, or tested on stated inputs).
- *Supports:* each experiment's manifest states the four links with their statuses, and no claim of status proven mentions rustc or naga behaviour.
- *Refutes:* a guarantee that the caller needs depends on tool behaviour with no test or stated assumption available.
- *Method:* manifest claims verified by `scripts/tested-claims.py`; review of every claim against this split.

### Algebraic example: monoid scan

**H5. A law-dependent transformation is proven once for every lawful instance and fails on a non-lawful one.** Splitting a fold or scan into blocks and combining the block results equals the sequential computation for every operation that is associative with an identity; for an operation without the law there is an input on which they differ.
- *Supports:* one theorem over an abstract lawful operation, instantiated for xor (the summary of `experiments/block-scan`) and for at least one other operation; a kernel-decided counterexample for a non-associative operation (wrapping subtraction, and binary32 addition under `Binary32.rne`).
- *Refutes:* the theorem needs more than the two laws, or no counterexample exists for the chosen control (then the control is wrong and is replaced, which is reported).
- *Method:* Lean theorems; the compiled Rust control must produce different results for blocked and sequential evaluation on the counterexample input.

**H6. A Rust trait bound does not establish a law; a law-aware API needs a second mechanism.** rustc accepts an implementation of a `Monoid` trait whose operation is not associative. A generated API can still restrict the law-dependent function to proven instances by a trait that outside code cannot implement, whose implementations are emitted only for instances with a theorem.
- *Supports:* the non-lawful implementation compiles against the plain trait; an attempt to implement the restricted trait from outside the generated crate is rejected by rustc; the generator refuses to emit an instance without evidence.
- *Refutes:* rustc cannot express the restriction at the pinned version, or the restriction is bypassed by safe code. The bypass is recorded.
- *Method:* compile-pass and compile-fail tests with the observed error code recorded, not predicted; a negative control in the generator.

**H7. Polymorphism can be kept through the computational representation and resolved at lowering.** A program schema that takes the operation as a parameter is instantiated to an existing IR program per instance; instantiating then lowering yields, for Rust, the same function as monomorphizing the generic function, and, for WGSL, a concrete function per instance, because the shader language has no user-defined generic functions (*not verified* for this document against the WGSL and WESL specifications; the experiment records the source and what naga rejects).
- *Supports:* a theorem that every instance of the schema has the semantics of the abstract scan at that instance; WGSL output for each instance validated by naga; a recorded rejection of a generic form by naga.
- *Refutes:* the schema cannot be written over the existing IR without a new IR feature (then "ruled out without changing the IR" is the result), or WESL offers a mechanism that keeps the parameter until link time (then that alternative is evaluated).
- *Method:* Lean theorem; naga validation; static comparison of the emitted functions.

**H8. Generic Rust code has the same static operation count as the specialized code; no cost ordering is assumed beyond that.** This is the null hypothesis for cost.
- *Supports or refutes:* the static count from `Evidentc.Cost` for the specialized function, and for the generic function an operation count of the monomorphized code, are compared. Compilation time and run time are measured and reported with their spread; a difference in either direction is a result.
- *Method:* measured cost with the tools, platform, input sizes and repetition counts recorded. A measurement that CI cannot repeat is recorded as one run, not as a tested claim.

### Shape-indexed example: matrix product

**H9. Const generics express agreement of shapes for nested fixed-size storage, and a mismatch is a compile error.** A product of an `M×N` and an `N×P` matrix with const parameters has a Rust signature that accepts exactly matching inner dimensions.
- *Supports:* the function compiles at the pinned rustc; a call with mismatched inner dimensions is rejected; the Lean model's product, indexed by shape, has the same result as the emitted function on the tested shapes, and the associativity and identity laws are proven for the model.
- *Refutes:* the signature does not compile on stable, or a mismatched call is accepted.
- *Method:* Lean theorems; compile-fail test with the observed error recorded; vectors compared with an independent implementation.

**H10. Some shape constraints cannot be expressed in the supported target type systems, and each has a recorded rejection or a justified alternative.** Candidates: flat storage of length `M·N` computed from const parameters, and shapes computed by arithmetic (concatenation, `M + N`). In WGSL, a function generic over shape.
- *Supports:* rustc at the pinned version rejects the flat generic form on stable (expected from the stability of const expressions over generic parameters; *not verified*); naga rejects a shape-generic function; the alternative for each (nested arrays; a function per shape; the shape check performed by the generator, where a mismatched instantiation produces no code) is implemented and tested.
- *Refutes:* a candidate turns out to be expressible. It then moves to the supported column with the evidence.
- *Method:* compile-fail tests; naga validation and rejection; a generator negative control.

### Refinement example: nonzero PRNG state

**H11. The three ways a refinement enters and persists can each be generated from the contract.** Proof-backed introduction (an unchecked constructor justified by a named theorem), boundary validation (a checked constructor that rejects the invalid input), and preservation by an operation (the step) are derived from a contract with a soundness theorem, not written as fixed text.
- *Supports:* the API is produced from `stepContract` and `stepContract_sound` of `experiments/integer-prng`; the checked constructor returns no value for 0; a step that does not preserve the refinement gets no refined signature, because the soundness theorem does not exist and the generator refuses.
- *Refutes:* the derivation needs information that the contract does not hold, which is then listed.
- *Method:* Lean theorems; a rejected invalid input at run time; compile-fail test for an unrefined argument; a generator negative control with a non-preserving step.

**H12. Target type checking is not semantic proof.** A hand-mutated API that claims the refinement for a non-preserving step, through the same unchecked constructor, is accepted by rustc and caught only by the model comparison.
- *Supports:* the mutant compiles and a test against the model fails on a stated input.
- *Refutes:* rustc rejects the mutant (not expected).
- *Method:* negative control in `check.sh`.

**H13. Rounding destroys a mathematical refinement, so the target type of a rounded result cannot carry it without a side condition or a check.** A positive real quantity can round to zero; an API that types the rounded product of two positive values as positive is unsound.
- *Supports:* the existing counterexamples of `experiments/refined-values` (`real_positive_not_rounded`, the product that underflows) reproduced as a compiled case, and a signature that carries the refinement only under the proven sufficient condition or after a check.
- *Refutes:* none expected at the model level, where the theorems exist; what is open is whether the target API can state the side condition, which is recorded either way.
- *Method:* existing Lean theorems cited by name; a compiled case on the counterexample input.

### Capability assessment

**H14. Every capability the three examples request from a target is either supported at the pinned version, or has an explicit rejection and a justified alternative.** The cells of the table below are filled from a separate pass over the language references and from the probes in the experiments, with the source of each cell.

| Capability | Rust (rustc 1.97.1, stable) | WGSL (naga 30.0.2) | WESL (wesl 0.6.0) |
| --- | --- | --- | --- |
| Type parameters on functions and types | to be filled | to be filled | to be filled |
| Traits or another bound on operations; associated types | to be filled | to be filled | to be filled |
| Value (const) parameters; arithmetic on them in types | to be filled | to be filled | to be filled |
| Specialization: per instance, at link time, by conditional translation, by override constants | to be filled | to be filled | to be filled |
| Refinement by type: newtypes, private fields, niche types | to be filled | to be filled | to be filled |
| Storage and layout: fixed arrays, runtime-sized arrays, alignment, layout attributes | to be filled | to be filled | to be filled |
| Ownership, borrowing, lifetimes; aliasing rules for pointers and references | to be filled | to be filled | to be filled |
| Behaviour when a capability is unavailable (error, silent difference, extension) | to be filled | to be filled | to be filled |

Questions the pass must answer:

1. Which generic forms does each language accept on user functions and types, and from which version?
2. Can a bound on a type parameter require operations, and can it carry an associated type? Is there any form that a law could attach to?
3. Which expressions over value parameters are allowed in a type at the pinned stable version?
4. What do WESL linking and conditional translation add over WGSL, and can either keep a parameter open until link time? Which of these does version 0.6.0 of the linker implement?
5. What do WGSL override declarations specialize, and when?
6. Which invariants can a type carry by construction in each language, and what breaks them (unsafe code, bitcasts, buffer writes from the host)?
7. Which storage forms are available for a matrix of a parameterized shape, and which layout rules apply at the host-shader boundary?
8. Which requirements of the mathematical model are about state and aliasing (a state updated in place, two results that must not overlap), and which are constraints that only Rust imposes?
9. For typestate, units in types and ABI/layout: what would a follow-up have to establish first?

- *Refutes H14:* a requested capability for which neither a rejection nor an alternative can be recorded.

## 4. Experiments

Four experiments, each a normal experiment of this repository: a Lean package with its theorems listed in `Axioms.lean`, generated or hand-checked Rust and WGSL, a `check.sh` with negative controls, a manifest of claims with `tested-claims.txt`, and an entry in `governance/units.json`. None changes `Evidentc`, `evident-std` or another experiment. The capability assessment is not an experiment: its probes live in the experiments below and its table in the report.

**`experiments/realization-relations`** (H1, H2, H3, H4). It models a realization as a domain, a representation and an interpretation relation, with operation preservation stated under a domain condition and, for the approximate case, an error term. The exact case is integer arithmetic modulo 2³² and, on a range, natural-number arithmetic on `BitVec 32`, with a 64-bit word in two representations. The approximate and partial case is a rounded and a checked conversion. It reuses the conversion kinds of `experiments/conversions` (Lake dependency, which brings `experiments/overflow-policy`) and, if the double-rounding counterexample is taken between formats, `convert` of `experiments/binary-format`. It generates little or no target code: its subject is the composition theorems and counterexamples. It does not prove new rounding error bounds and does not define a general IR of domains. Expected size: a few hundred lines of Lean, Lean core and evidentc only.

**`experiments/monoid-scan`** (H5, H6, H7, H8). It models a scan over an abstract operation with the two laws, proves the blocked form equal to the sequential one, and instantiates it. It reuses the summary monoid of `experiments/block-scan` (Lake dependency, which brings `experiments/prefix-xor`) as the lawful instance that already has a generated program, and adds one more lawful instance and one non-lawful control. Rust is a small generic crate checked by hand against the model (the Rust AST of the shared library has no generics, so the generic text cannot be printed from it; that is a finding to record, not something to fix here). WGSL is one concrete function per instance through the existing lowering. It does not build a parallel or multi-workgroup GPU scan and does not extend the Rust AST. Expected size: comparable to `experiments/block-scan`, plus a compile-fail directory and a cost script.

**`experiments/shape-indexed-matmul`** (H9, H10). It models matrices indexed by their shape over integers modulo 2³², so that the product is exact and no rounding enters, with the product, its associativity and its identity. Mathlib's `Matrix` is searched first; the plan is to depend on mathlib only if its definitions are used directly, and otherwise to follow its names in a core-only definition and record the search. It reuses the indexed programs of the shared library for a fixed shape. Rust is a const-generic function over nested arrays with compile-fail tests; WGSL is a function per shape, with the shape check in the generator. Alternative representations are limited to nested and flat dense storage; sparse storage is described as a follow-up, not built. It does not treat floating-point matrices or `mat` types of WGSL beyond recording what they cover. Expected size: a few hundred lines of Lean, two or three small Rust files, three or four negative files.

**`experiments/refinement-api`** (H11, H12, H13). It derives the refined Rust API and the host boundary for WGSL from a contract with a soundness theorem, for the nonzero state of `experiments/integer-prng` (Lake dependency), and uses the refinement vocabulary and the positivity theorems of `experiments/refined-values` (Lake dependency, which brings `experiments/overflow-policy`, `experiments/conversions` and `experiments/two-sum`). Negative controls: the input 0 rejected by the checked constructor; an unrefined argument rejected by rustc; a non-preserving step for which the generator emits no refined signature; a hand-mutated API that compiles and fails the model comparison; a positive quantity whose rounded value is zero. It does not design an IR that carries refinements (recorded as unknown in `experiments/refined-values`) and does not change the generated crate under `crates/`. Expected size: comparable to the API part of `experiments/integer-prng`.

The experiments are independent of each other and can be reviewed in any order. `realization-relations` supplies the vocabulary the report uses for the other three, so it is best read first.

## 5. The report and non-goals

The report is `docs/type-realization.md`. It will contain:

1. The three-layer comparison, with for each boundary what is preserved, erased, checked, specialized or unavailable, including the two examples of H1 and the existing concrete approach as an alternative.
2. For each hypothesis: supported, refuted or unknown, with the theorem names and their axiom dependencies, the tested platforms, tools, inputs and counts, and the negative controls and what they rejected.
3. The capability table of H14 with a source for every cell, and the answers to the nine questions.
4. The limits of each result, and the links of evidence that remain assumptions (H4).
5. Follow-up problems, each stated so that it can be reviewed on its own: among the candidates are an IR that carries refinements, generics in the target ASTs, sparse and alternative numerical realizations under one contract, typestate, units in target types, and ABI/layout.
6. The result units registered for placement assessment. Registration is not a proposal to move anything.

Non-goals of the report: it does not recommend a redesign of the core, does not claim that a successful prototype generalizes beyond its examples, does not rank the alternatives by a single score, and does not present a test over finitely many inputs as a guarantee.
