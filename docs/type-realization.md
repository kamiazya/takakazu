# Type realization: report

This is the report on the question of [issue #302](https://github.com/kamiazya/takakazu/issues/302): can mathematical types, executable representations and target-language types (Rust, WGSL/WESL) be managed as three separate things, linked by explicit evidence, so that a caller gets a target-native API without losing the mathematical guarantee? It is read against [type-realization-plan.md](type-realization-plan.md), which fixed the hypotheses H1 to H14, their methods and their refutation conditions before any experiment was run.

The report adds no evidence of its own. Every verdict, theorem name, count and limit below is taken from the README of the experiment named, and each verdict is quoted in that README's words. A test over finitely many inputs is reported as a test. The report recommends no redesign of the shared libraries and proposes no placement.

## 1. What was asked and what was done

The plan described four experiments and one capability assessment. The four experiments exist, each with a Lean package, `Axioms.lean`, a `check.sh` with negative controls, a manifest of claims and a unit registered in `governance/units.json` (`realization-relations/package`, `monoid-scan/package`, `shape-indexed-matmul/package`, `refinement-api/package`). None changes `Evidentc`, `evident-std` or another experiment.

| Experiment | Hypotheses | Subject | Theorems in `Axioms.lean` |
| --- | --- | --- | --- |
| `experiments/realization-relations` | H1–H4 | a relation between a representation and a domain; composition of exact, rounded and checked links; the chain to the tools | 78 |
| `experiments/monoid-scan` | H5–H8 | a blocked scan over an abstract lawful operation; a sealed generic Rust API; one WGSL function per instance | 47 |
| `experiments/shape-indexed-matmul` | H9, H10 | matrices indexed by shape over integers modulo `2^32`; const generics; probes of what rustc and naga accept | 42 |
| `experiments/refinement-api` | H11–H13 | a refined API derived from a contract and its evidence; mutants; rounding and positivity | 44 |

Each `check.sh` accepts the axiom reports only when every listed theorem depends on `propext`, `Classical.choice` and `Quot.sound` at most; none is named as depending on `Lean.ofReduceBool`. The tested claims of the three experiments that emit code (`monoid-scan`, `shape-indexed-matmul`, `refinement-api`) were run with rustc 1.97.1 (stable) and naga-cli 30.0.2 on x86_64 Linux; `realization-relations` emits no code and uses neither tool, and its tested claims compare compiled Lean with Python. No experiment runs code on a GPU, and no experiment runs a WESL linker.

The capability assessment was made as a separate reading of the Rust, WGSL and WESL references (section 4 lists what was read and what was not).

**Deviations from the plan.**

- *H1.* The plan words a realization as a record of a domain with its operations, a representation with its operations, and a relation. `Realization` holds the relation only; preservation is stated for one pair of operations at a time.
- *H3.* The double-rounding counterexample is on natural numbers rounded to multiples of a power of two, in a model of that package, not between two binary formats. The error term for an operation needs a Lipschitz constant, which the hypothesis did not name.
- *H4.* The plan expects each experiment's manifest to state the four links with their statuses. This was examined for `realization-relations` only (its claim `other_experiments_links` is unknown).
- *H5.* The plan's method asks that the compiled Rust control differ on the counterexample input. That is done for wrapping subtraction. The binary32 control is about the model only; no binary32 scan is compiled.
- *H7.* The operation is a parameter of a Lean function that produces programs, not of the computational representation. Whether WESL can keep it open until link time was not evaluated.
- *H8.* Times were measured once by hand and are a record, not a tested claim.
- *H10.* Two of its three expectations did not hold as written (section 2).
- *H11.* The host boundary for WGSL is not derived from the contract; that of `experiments/integer-prng` is referred to. The emitted refined items are fixed text for each kind of entry.
- *`shape-indexed-matmul`* does not depend on mathlib; its definitions take mathlib's names, and the search is recorded in its README. The plan allowed either.
- *H14 and the capability pass.* The plan's column for WESL names the linker `wesl 0.6.0`. No linker was run; the WESL cells come from the specification pages only. The plan's nine questions are answered only as far as the table of section 4 goes: questions 8 (which requirements are about state and aliasing, and which only Rust imposes) and 9 (typestate, units, ABI/layout) are not answered and are listed as follow-up problems. Questions 1 and 4 are answered in part only: "from which version" is not answered, because the Rust reference pages that were read carry no version number, and which WESL features version 0.6.0 of the linker implements was not surveyed.

## 2. Verdicts

"Verdict" is the wording of the experiment's README. Theorem names are in the namespace of the experiment unless qualified.

| | Hypothesis | Verdict | Evidence | Limit |
| --- | --- | --- | --- | --- |
| H1 | The three layers can be stated separately without changing the IR; the relation is many-to-many | "supported, with a narrower definition than its wording" | One definition, `Realization`, no change to `Evidentc`. One domain, two representations: `mod64_add`, `pairWord_add`, `pairMod64_add`. One machine type, four domains: `mod32_add`, `natBelow_add`, `bits32_xor`, `f32_partial_many`, `one_word_four_readings`. Not a function in either direction: `mod32_many`, `natBelow_partial`. Negative control: `bitcast_not_converts` | The structure holds the relation only; the binary32 reading has no operation; NaN payloads have no domain value |
| H2 | Exact realizations compose without new obligations | "supported, for binary operations" | `Realization.Preserves₂.comp`, used for three chains: `pairMod64_add`, `pairNat64_add`, `u32Int_add`. Dropped condition: `pairNat64_add_wraps` (outer), `u32Int_add_wraps` (inner) | Operations of two arguments; the composite domain quantifies over every intermediate value, which may be stronger than needed |
| H3 | Approximate and partial realizations compose only with explicit error and domain terms, and are not closed like exact ones | "supported" | `IsRounded.comp` (instance `u32_f32_int_rounded`), `IsChecked.comp`, `approx_step`, `approx_two_steps` (instances `double_rne_step`, `double_rne_two_steps`; bound attained in `double_rne_attained`). Not closed: `double_rounding`, `rne_rne_ne`. Smaller composite domain: `checked_through_narrower`. Tested: 7710 example lines against Python, 0 mismatches | The operation is a model on natural numbers, not a binary32 operation; that rounding to nearest fails to compose in general is an inference, not proven; no double rounding between binary formats |
| H4 | The link from target execution to the formal AST is a separate, weaker link | "partly supported" | Four links for `u32_wrapping_add`; `rust_ast_realizes`, `wgsl_ast_realizes`; `endToEnd_status`, `endToEnd_tested`, `chain_proven_iff`, `endToEnd_not_proven`. Tested: none of the 13 proven claims names a tool (a search for words) | One function; the manifests of the other experiments not examined; the fourth link has no test in that package |
| H5 | A law-dependent transformation is proven once for every lawful instance and fails on a non-lawful one | "Supported." | `scanBlocked_eq_scan` (associativity and a right identity); instances `xor32_blocked`, `add32_blocked`, `combine_blocked`; controls `sub32_seq`, `sub32_blocked`, `f32add_blocked_ne_seq`. The compiled Rust control returns the values of the subtraction theorems | The binary32 control is about the model only; no theorem says associativity is necessary |
| H6 | A Rust trait bound does not establish a law; a law-aware API needs a second mechanism | "Supported, with limits." | `controls/plain_bound.rs` compiles with subtraction as a `Monoid`. Sealed trait: `negative/call_nonlawful.rs` (E0277), `negative/impl_lawful_outside.rs` (E0277), `negative/impl_sealed_outside.rs` (E0603). The generator refuses `wrapping_sub`; `sub_not_lawful` | That no safe code outside the crate gets around the seal is not proven (three attempts rejected); the Rust `op` being the Lean operation is tested, not proven; the bound protects the function, not the algorithm |
| H7 | Polymorphism can be kept through the computational representation and resolved at lowering | "Partly." | Supported: `scanProgram_eval`, `scanRust_eval`, `scanWgsl_eval`; naga validates three functions and rejects `negative/generic_fn.wgsl` and `negative/fn_param.wgsl`. Not supported as stated: every IR program is concrete, so the parameter is resolved before lowering starts | The emitted function being the monomorphized generic one is tested (vectors, pseudo-random blocks, equal opcode sequences), not proven; WESL at link time not evaluated |
| H8 | Generic Rust code has the same static operation count as the specialized code | "Partly." | Equal for xor (4 xor) and addition (4 additions). Different for subtraction: emitted source 8 additions and 4 xor, monomorphized generic 4 subtractions; after optimization the generic and the emitted function have the same opcodes in the same order for all three instances | One compiler, optimization level 3, one target; times are one run by hand (`records/timing.json`) in which the ranges overlap, so no ordering is shown |
| H9 | Const generics express agreement of shapes for nested fixed-size storage, and a mismatch is a compile error | "supported" | `matrix.rs` compiles; `negative/mismatch.rs` rejected with E0308, also with `--emit=metadata`; `negative/matched.rs` compiles. 448 products over seven shapes equal the model. Laws of the model: `Matrix.mul_assoc`, `Matrix.one_mul`, `Matrix.mul_one` | "Exactly matching" rests on one rejected and one accepted call; agreement with the model is a test, not a theorem (claim `const_generic_proven`, unknown) |
| H10 | Some shape constraints cannot be expressed in the supported target type systems, and each has a recorded rejection or a justified alternative | "partly supported" | Each candidate has a recorded rejection and a tested alternative. Held with a caveat: rustc rejects `[u32; R * C]` and `R1 + R2`, without an error code. Did not hold as written: shape arithmetic can be checked by an inline const assertion (E0080 at instantiation). Did not hold as written: naga accepts an array parameter sized by an `override` | Observations of two tool versions; the experiment "records both facts and does not decide" whether the assertion counts as expressed |
| H11 | The three ways a refinement enters and persists can each be generated from the contract | "Partly supported; the plan's refutation condition is met on the points listed below." | Holds: `api_eq`, `derive_justified`, `derive_preserving_iff`, `checkWord_examples`, `derive_badStep`, `justified_no_badStep`; `reject_u32.rs` rejected with E0308; `negative/BadEvidence.lean` fails to elaborate. Refuted: the derivation needs information the contract does not hold; the emitted items are fixed text | The host boundary for WGSL is not derived; no theorem is about the emitted text of the refined items |
| H12 | Target type checking is not semantic proof | "Supported." | Two hand-mutated copies compile under rustc 1.97.1 with `-Dwarnings`; only the comparison with the model's vectors rejects them, at `step 1` (`135201` and `0` against `270369`; `badStep_one`) | For the second mutant the mismatch is found on the raw step; the refined step is not called where it would construct a `NonZeroU32` from `0` |
| H13 | Rounding destroys a mathematical refinement | "Supported at the model and on a compiled case; whether a target type can state the side condition is unknown." | `RefinedValues.real_positive_not_rounded`, `RefinedValues.mul_underflows`, `RefinedValues.rounded_operands_lose_positivity`; `round_not_preserving`, `mul_not_preserving`, `mulPositive_val`, `mul_check_examples`, `positive_converts_to_zero`; `rounding_cpu.rs` equals the model on 9 values | Binary32, round to nearest even; the compiled `Positive` type is a hand-written control; claims `target_side_condition_expressible_rust` and `target_side_condition_expressible_wesl` are unknown |
| H14 | Every capability the three examples request is supported at the pinned version, or has an explicit rejection and a justified alternative | not evaluated | No experiment evaluates it, and no README states a verdict for it. Its inputs are in sections 4 and 5: the probes of the experiments and the reading of the references | Reason: the plan's refutation condition quantifies over every requested capability; cells of section 4 remain not confirmed, and the WESL column rests on specification pages with no linker run. No verdict is inferred here |

Two READMEs word the same partial outcome differently: `realization-relations` and `shape-indexed-matmul` write "partly supported" (H4, H10), `monoid-scan` writes "Partly." (H7, H8). Neither is read as stronger than the other.

## 3. Layers and boundaries

The plan asked about three layers. The experiments needed six places where information sits, because the executable side has an IR, a formal target AST, and then the target's own type system and the tool, which are not the same thing.

| Layer | What it can carry | What it cannot carry (in these experiments) |
| --- | --- | --- |
| Domain model (Lean) | Any type; operations as parameters; laws as hypotheses or instances (`scanBlocked_eq_scan`); shapes as indices, so a mismatched product does not elaborate (`negative/MismatchedProduct.lean`); predicates with evidence (`Refined`) | Nothing about a machine. Laws of binary32 addition that do not hold (`f32add_not_assoc`) |
| Realization relation | Which domain a word stands for; a domain of validity; an error term (`approx`); partial and many-valued readings | Operations as fields; predicates, an order, laws other than commutativity (`Realization.comm_of_leftUnique`); under `mod32`, an order or equality of the integers |
| Computational IR | Two value types (`u32`, `f32`), fixed array lengths, straight-line or indexed programs | A type variable, an operation parameter, a law, a shape, a refinement. An "instance" or a "shape" is an argument of a Lean function that returns a concrete program (`scanProgram`, `kernel`, `kernelOf?`) |
| Target AST (`Evidentc.Rust`, `Evidentc.Wgsl`) | The same two types and the function forms of the IR; lowering theorems | Generic parameters, traits, associated items, const parameters, `NonZeroU32`, `Option`, constant items, `unsafe` blocks. Every generic or refined Rust item in these experiments is hand-written or fixed text, outside the AST |
| Target type system | Rust: type parameters with trait bounds, associated types and constants, one const parameter in two types, a sealed trait, `NonZeroU32`, private fields. WGSL: the total length of a fixed array | Rust: a law; arithmetic on const parameters in a type. WGSL: a shape, an operation parameter, a restriction of a `u32` |
| Tool (rustc, naga, a WGSL implementation) | Acceptance or rejection of a text, pinned per version | A proof. naga 30.0.2 accepts one form that the specification's text excludes (`override_array_param.wgsl`) |

For each boundary, using the four links of `realization-relations` (`RealizationRelations.links`):

| Boundary | Proven | Tested | Assumed or unknown |
| --- | --- | --- | --- |
| Domain to representation | Preservation theorems on a stated domain of validity (`mod32_add`, `natBelow_add`, `Matrix.getElem?_flat` with `Matrix.ofFlat_flat`, `next_val`); composition (`Realization.Preserves₂.comp`, `IsRounded.comp`, `IsChecked.comp`) | Models of rounding against Python on example lines | That a binary32 operation preserves a real or rational operation within an error: not shown here |
| Representation to IR program | `program_realizes`, `scanProgram_eval`, `kernel_runWith_flat` (at most 64 input words) | Vectors from compiled Lean against Python | The Lean runtime that computes the vectors |
| IR program to target AST | `rust_ast_realizes`, `wgsl_ast_realizes`, `scanRust_eval`, `scanWgsl_eval`, `kernelRust_run`, `kernelWgsl_run`, `IntegerPrng.xorshift32Rust_eval`, `IntegerPrng.xorshift32Wgsl_eval` | — | — |
| Target AST to tool behaviour | Nothing; `endToEnd_not_proven` shows the derived claim is never `proven` while this link is not | Emitted Rust compiled and run on the vectors; emitted WGSL validated by naga, not run | That the AST semantics agrees with rustc and with a WGSL implementation, and that the printers print that AST |
| Hand-written or templated target text to the model (generic scan, `Matrix<R, C>`, the refined items) | Nothing: no AST, so no lowering theorem | Vectors and mutants | That the text computes the model on other inputs (claims unknown in each experiment) |

The last row is the boundary where the target-native API lives. In all three examples the API that uses the target type system is the part with one link, a test.

**The existing concrete approach** (each model fixes its representation before lowering) is what the per-instance and per-shape functions are: `scan4_xor`, `matmul_2x3_3x2`, the raw `xorshift32_step`. It keeps the proven chain end to end up to the tool link and erases the operation, the law, the shape and the refinement from the target type. The alternatives examined keep some of that in the Rust type and lose the lowering theorem for the text that carries it. The experiments do not rank the two.

## 4. Capability table

Sources: **[P]** observed by an experiment's probe with the pinned tools (the probe and its pinned outcome are named); **[S]** stated in a reference that was read (the number is the list below); **[I]** inferred by the reader of the references from the absence of a mechanism, with no sentence that states it; **not confirmed** where neither exists. A probe says what one tool version does, not what the language specifies.

| Capability | Rust (rustc 1.97.1, stable) | WGSL (naga 30.0.2) | WESL (specification pages [S13]; no linker run) |
| --- | --- | --- | --- |
| Generic functions and types | Functions, structs, enums, traits and implementations may be parameterized by types, constants and lifetimes [S1]. [P] `monoid-scan`: `scan_seq<M: Monoid>` compiles | [P] `monoid-scan` `negative/generic_fn.wgsl` and `shape-indexed-matmul` `negative/generic_fn.wgsl`: naga's parser rejects, expected `(`, found `<`. Parameterized types are predeclared only [S11, by enumeration]; that a user cannot declare one is [I] | Absent from the specification; its README says generics "are also of interest in the community" [S14] |
| Function values | not surveyed; the probes pass the operation as a type parameter, not as a value | [P] `monoid-scan` `negative/fn_param.wgsl`: rejected by naga's parser. Each user-defined function has one overload [S11] | not confirmed |
| Traits and laws | Traits with functions, types and constants [S2]. A bound checks structure only: [P] `controls/plain_bound.rs` compiles with a non-associative `Monoid`. `Ord` documents its requirements as a "logic error" when violated [S8]; that no bound carries a law is [I] | No trait mechanism [I] | No trait mechanism [I] |
| Sealed traits | [P] `monoid-scan`, three rejected attempts: a call of `scan_blocked` with the non-lawful type (`negative/call_nonlawful.rs`, E0277), an implementation of `LawfulMonoid` from another crate (`negative/impl_lawful_outside.rs`, E0277), and an implementation of the sealed supertrait through its path (`negative/impl_sealed_outside.rs`, E0603). Private-by-default items [S5]. That the seal cannot be bypassed by safe code: not confirmed | not applicable (no traits) | not applicable |
| Associated types and constants | Available [S3]. [P] `monoid-scan`: `type T`, `const IDENTITY` compile | None [I] | None [I] |
| Const generics | Const parameters of integer types, `char`, `bool` [S1]. [P] `matrix.rs`, `negative/mismatch.rs`: one parameter in two types; mismatch is E0308 | The count of `array<E, N>` is a const-expression or an override-expression [S11] | `@if` conditions are boolean feature flags [S16]; constant injection by the linker is marked experimental [S17] |
| Shape arithmetic in types | A const parameter may appear only standalone in a type [S1]. [P] `flat_generic.rs`, `concat_generic.rs`: rejected, "generic parameters may not be used in const operations", no error code; `flat_generic_feature.rs`: E0554. [P] `concat_assert_bad.rs`: inline const assertion, E0080 at instantiation only | `const_assert` requires a const-expression [S11]. WGSL matrix types have 2 to 4 columns and rows and a floating-point component [S11] | not confirmed |
| Override-sized arrays | not applicable | An array sized by an overridable constant is valid only as a memory view in the workgroup address space [S11]. [P] `override_array_param.wgsl`: naga accepts it as a parameter and cannot parse the WGSL it writes back. [P] `runtime_array_param.wgsl`: rejected by naga's validator | not confirmed |
| Refinement-like types | `NonZero::new` returns `Option<Self>`; `new_unchecked` is `unsafe` with undefined behaviour on zero; layout as `T` except the zero pattern [S6, S7]. Private fields [S5]. [P] `refinement-api` `reject_u32.rs`: E0308 for a `u32` where `NonZeroU32` is expected | [P] `refinement-api` `zero_call.wgsl`: naga accepts `xorshift32_step(0u)`. Struct types are distinguished by name [S11]; no visibility, so anyone can construct one [I] | A `private` struct is an ordinary struct after linking [I] |
| Visibility | Private by default; `pub` [S5] | None [I] | `public`, package (default) and `private` on top-level declarations; no member-level visibility; "newly specified", implementation status left to each linker [S15] |
| Specialization | Monomorphization of generic code [S10]; `specialization` is an unstable feature [S9]. [P] `monoid-scan`: same opcode sequences as the emitted functions at optimization level 3 | Override declarations of concrete scalar type, evaluated at pipeline creation [S11]; none by type [I] | `@if` at translate time [S16]; virtual modules and constant injection, experimental [S17]; `@for`, `@comptime` listed as possible extensions [S16] |
| Storage and layout | `repr(Rust)` guarantees only what soundness needs; `repr(C)` has a stated offset algorithm; `repr(transparent)` [S4] | Alignment, size and member offset formulas; observable only through host-shareable buffers; extra 16-byte rules for uniform buffers [S12]. `vec3<f32>` has alignment 16 and size 12, so `repr(C)` alone does not match it [I]. The layout of `bool`: not confirmed | No layout rules of its own [I] |
| Ownership, lifetimes, aliasing | Lifetimes are generic parameters [S1]; the borrowing rules were not read | Pointers and references are not storable and cannot be returned; two pointer arguments with the same root identifier, one written, is a shader-creation error [S11] | Nothing added [I] |
| When a capability is unavailable: error, or silent acceptance | *Error* [P]: mismatched const arguments (E0308), an unrefined argument (E0308), the sealed trait (E0277, E0603), an unstable feature (E0554); arithmetic on const parameters in a type, in two probes (`flat_generic.rs`, `concat_generic.rs`), with a message that has no error code. *Passes silently* [P]: a non-lawful implementation of a trait (`controls/plain_bound.rs` compiles, and the blocked scan then returns other states than the sequential one); a violated inline const assertion under `--emit=metadata` (`concat_assert_bad.rs`) and in a generic library function that nothing calls (`concat_assert_uninstantiated.rs`); a mutant with a non-preserving step under the refined signature (`refinement-api`) | *Error*: [P] template parameters on a function, a parameter of a function type, a runtime-sized array parameter (naga). `f16` without its enable-extension is a shader-creation error [S11]. *Passes silently* [P]: a call with a value outside the refinement (`zero_call.wgsl`); an array parameter sized by an `override`, which the specification's text excludes (`override_array_param.wgsl`). Concrete scalars are `bool`, `i32`, `u32`, `f32`, `f16` [S11]; floating-point evaluation may be reassociated [S12]. *Extension*: `f16` only, among what was read | Declarations can be selected with `@if`; no capability detection described [I] |

References read:

1. <https://doc.rust-lang.org/reference/items/generics.html>
2. <https://doc.rust-lang.org/reference/items/traits.html>
3. <https://doc.rust-lang.org/reference/items/associated-items.html>
4. <https://doc.rust-lang.org/reference/type-layout.html>
5. <https://doc.rust-lang.org/reference/visibility-and-privacy.html>
6. <https://doc.rust-lang.org/core/num/struct.NonZero.html> (the first part of the page)
7. <https://doc.rust-lang.org/core/num/type.NonZeroU32.html>
8. <https://doc.rust-lang.org/core/cmp/trait.Ord.html>
9. <https://doc.rust-lang.org/unstable-book/language-features/specialization.html>
10. <https://rustc-dev-guide.rust-lang.org/backend/monomorph.html>
11. <https://www.w3.org/TR/WGSL/> (Candidate Recommendation Draft of 28 November 2026; read up to the middle of section 12.4)
12. <https://raw.githubusercontent.com/gpuweb/gpuweb/main/wgsl/index.bs> (the source of the editor's draft; memory layout and floating-point evaluation only)
13. <https://wesl-lang.dev/spec/>
14. <https://wesl-lang.dev/spec/README.html> and <https://wesl-lang.dev/docs/Design-Discussions.html>
15. <https://wesl-lang.dev/spec/Visibility.html>
16. <https://wesl-lang.dev/spec/ConditionalTranslation.html>
17. <https://wesl-lang.dev/docs/WESL-Extensions.html> and <https://wesl-lang.dev/spec/Imports.html>

Limits of this reading:

- Sections 13 and later of the WGSL specification (memory layout, floating point) were read from the editor's draft source, not from the TR, so wording and section numbers may differ from the TR. The table of alignments and sizes was obtained as a paraphrase, not verbatim.
- The layout of `bool`, and whether `bool` is host-shareable, was not confirmed.
- No sentence was found in the WGSL specification that says a user cannot declare a generic function, a parameterized type or an operator; those cells are inferences from the absence of a mechanism. Two experiments word their own position differently: `monoid-scan` lists as assumed "that WGSL has no user-defined generic functions and no function values (from the grammar of the specification)"; `refinement-api` says that WGSL having no type that can carry the predicate "was not verified against the text of the WGSL specification for this experiment".
- Whether the element count of an array "must be an override-expression" includes const-expressions was not read verbatim.
- For Rust, the reference pages carry no version number; the pages on `Eq`, on borrowing and lifetimes, and the state of `specialization` were not read. No nightly rustc was run.
- For WESL, the pages carry no version or date; the name-mangling page and the current state of any generics proposal were not read. Which features the linker `wesl 0.6.0` implements is not surveyed.
- Which extensions and layout checks naga implements was not surveyed.

## 5. Constraints that the target types cannot express, and what is used instead

| Constraint | Where it fails | Alternative used | What the alternative does not guarantee |
| --- | --- | --- | --- |
| A law (associativity, identity) of an operation | Rust: a trait bound accepts a non-lawful implementation (`controls/plain_bound.rs`). WGSL: no trait | **Sealed trait** `LawfulMonoid`, with implementations printed by the generator only for instances that carry the two proofs (`lawfulInstances_names`, `sub_not_lawful`) | rustc checks that the implementation exists, not the law. The link from the proof to the Rust type is a name. That safe code cannot bypass the seal is not proven. Anyone can write the algorithm again with the plain bound |
| An operation parameter in a shader function | WGSL: `generic_fn.wgsl`, `fn_param.wgsl` rejected | **Per-instance emission**: `scan4_xor`, `scan4_wrapping_add`, `scan4_wrapping_sub` | The law is erased in the emitted functions: the control instance is emitted in the same form as the lawful ones |
| Flat storage of length `R * C` over const parameters | Rust stable: `flat_generic.rs` rejected | Nested arrays `[[u32; C]; R]` in the const-generic type; **per-shape emission** with a literal length for the flat layout | The nested type is not the emitted flat layout; the const-generic text has no proof |
| A shape computed by arithmetic (`R1 + R2`) | Rust stable: `concat_generic.rs` rejected | A further const parameter and an **inline const assertion** | It is a check at instantiation, not a type: `--emit=metadata` accepts the wrong use (`concat_assert_bad.rs`), and a generic library function that nothing calls compiles (`concat_assert_uninstantiated.rs`). Tested for stacked rows only |
| A function generic over the shape; agreement of inner dimensions | WGSL: template parameters and a runtime-sized array parameter rejected; `ptr<function, array<u32, 16>>` carries the total length only | **Generator-side refusal** (`kernelOf?_ok_iff`, `mismatch_refused`; `generate wesl-shape 2 3 2 2` prints nothing) and per-shape emission | It is a property of one generator function. A caller of the emitted WGSL can pass any 16 words |
| A refinement of a `u32` argument | WGSL: naga accepts a call with `0u` (`zero_call.wgsl`) | The invariant is kept in the generator (for the constant) and at the host boundary (`gpu_seed_buffer(&[NonZeroU32])` of `experiments/integer-prng`) | Nothing inside the shader. The host boundary is not derived from the description |
| That an operation preserves a refinement | Rust: the mutant with a non-preserving step compiles under the refined signature | **Generator-side refusal**: a `preserving` entry exists exactly when the request carries a proof (`derive_preserving_iff`, `derive_badStep`); the generator prints only a `Consistent` list | No theorem is about the emitted text. The theorem name in the `SAFETY` comment is a label. A vacuous contract would get a refined step |
| A refinement of a rounded result (positivity of a product) | Unconditionally false in the model (`mul_not_preserving`) | A proven side condition (`mulPositive_val`) or a **run-time check** (`mul_check_examples`; the hand-written `Positive` type returns `None`) | Whether a Rust or WGSL type can state the side condition was not investigated (`target_side_condition_expressible_rust` and `target_side_condition_expressible_wesl`, unknown). The check returns no value on failure, so the caller must handle that case |
| The laws of the matrix product | Neither target; not attempted | A theorem about the model | Nothing in a target type |

Expressible, for contrast: agreement of the inner dimensions of a product in Rust, by one const parameter in two types (`negative/mismatch.rs`, E0308 from the type checker alone).

## 6. What is not established

Collected from the four "Not proven" sections. The READMEs give more detail.

**The target-native APIs.**

- Nothing proves that the hand-written generic Rust (`scan_seq`, `scan_array`, `scan_blocked`) computes the model, that the Rust operations are the Lean operations, or that monomorphization gives the emitted functions.
- The const-generic `matrix.rs` is tested on 448 products and on products of 896 matrices with the identity; nothing connects its text to the model for other inputs or shapes.
- No theorem is about the emitted text of the refined items (the constant, the checked constructor, the refined step). Theorem names in comments are labels.
- The Rust AST of the shared library would need generic parameters, traits, associated items, const parameters and refined types before any of this could be stated.
- That rustc rejects every implementation of `LawfulMonoid` outside the crate is not proven; code in the crate can add one. A hand-written type named `Xor` with another operation would get the generated implementation.
- One mutant is undetected by the tests of `monoid-scan`: `scan_blocked` with the arguments of the operation exchanged where the incoming state and a summary are combined.
- Undefined behaviour is not executed: the refined step of the non-preserving mutant on a state it sends to `0`, the checked constructor without its check, and a constant built from `0` are not run, and no theorem covers them.

**The relation and its composition.**

- `Realization` carries no operations, predicates or order; preservation is vacuous for an empty relation, and non-emptiness is proven for `mod32` only.
- No binary32 operation is shown to preserve a real or rational operation within an error. The approximately preserved operation is a toy. Errors are integers in a common unit; relative errors are not modelled.
- A double rounding between two binary formats is not exhibited, and why rounding to nearest fails to compose where truncation does is not proven.
- The composed error bounds are upper bounds; one is attained in one instance.
- The chain of four links is for one function.

**The models and the programs.**

- The models of the scan, of the matrix and of the API description are home-made; no theorem connects `Matrix` to mathlib's.
- The blocked scan is one arrangement; no theorem says associativity is necessary. Emitted scans have four words; no loop over blocks and no parallel execution exists.
- The matrix program is proven for at most 64 input words, straight-line, dense, row-major, integers modulo `2^32` only; that the lowering accepts a shape is proven for two shapes.
- The description of the refined API has one predicate (`nonzero`), one argument, one constant and one step; justification is per entry; `Consistent` compares operation lists only; vacuous contracts are not checked.
- Rounding results are for binary32, round to nearest even, without division, infinities or NaN operands.

**The targets.**

- Target semantics and printers are assumed in every experiment that emits code.
- No WGSL is run on a GPU. The predicate is not enforced in WGSL at all.
- No WESL linker is run; linking, conditional translation and whether WESL can keep a parameter open until link time are not evaluated.
- The probes are observations of rustc 1.97.1 and naga-cli 30.0.2 on x86_64 Linux. The reading of the WGSL specification on `override` was not checked against a second implementation.
- Instruction counts are of one compiler, one optimization level and one target; the times are one run by hand.

## 7. Follow-up problems

Candidates for issues; none is created by this report.

1. Decide whether the Rust target AST should gain generic parameters, traits, associated items and const parameters, so that a generic emitted function can have a lowering theorem.
2. Design an IR or target AST that carries a refinement, so that the constant, the checked constructor and the refined step are printed from an AST and not from fixed text.
3. Establish what links a law proof to the Rust type that implements a sealed trait, other than the name of the instance.
4. Evaluate the WESL linker at its pinned version: which of imports, conditional translation, visibility, constant injection and virtual modules it implements, and whether any keeps a parameter open until link time.
5. Exhibit a double rounding between two binary formats, and state a realization in which a binary32 operation preserves a rational operation within an error.
6. Determine whether a target type can state a side condition that relates two run-time values, such as the one under which a rounded product stays positive.
7. Check the override-sized array parameter that naga 30.0.2 accepts against a second WGSL implementation, and report the difference from the specification's text if it is confirmed.
8. Derive the host boundary for a shader input from the API description, and confirm the WGSL layout rules, the layout of `bool` included, against the TR text.
9. Compare sparse and other alternative numerical realizations with dense storage under one mathematical contract, including cost and error.
10. Separate the state and aliasing requirements of a mathematical model from the constraints that only Rust's ownership rules impose, for an in-place or overlapping-output operation.
11. Assess typestate, units in target types, and ABI/layout, each as its own question with what it would have to establish first.
12. Examine the manifests of the other experiments against the four-link split of H4, and add a test for the fourth link where a caller's guarantee depends on it.
13. Emit a scan and a matrix product with loops and variable length, and run the emitted WGSL on a GPU against the model's vectors.
14. Find a weaker sufficient domain condition for a composite realization than validity at every intermediate value.

## 8. The issue's completion criteria

The seven items of "Done when" in the issue, in order.

1. *Three-layer comparison, with one type having several realizations and one machine type realizing several domains.* Met in part by this report. Section 3 says what each layer can and cannot carry and what is proven, tested or assumed at each boundary; it does not classify by preserved, erased, checked, specialized and unavailable. That classification is in two tables of the experiments: "What crosses each boundary" of `experiments/realization-relations` (preserved, erased, checked, unavailable) and "What each boundary does with the information" of `experiments/monoid-scan` (preserved, specialized, erased, checked, unavailable, for the carrier, operation, identity, law and length). No such table exists for the shape-indexed and the refinement example. The two examples asked for are `one_word_four_readings` (one machine type, four domains) and `mod64_add` with `pairMod64_add` (one domain, two representations).
2. *Exact and approximate or partial realizations with scoped relations; composition; the target-to-AST relation separately scoped.* Met in part. The exact case, rounded and checked conversions, the counterexamples and the separate fourth link are in `realization-relations` (H2, H3, H4). **Not met:** the approximately preserved operation is a model on natural numbers; no binary32 operation is shown to realize a real or rational operation within an error.
3. *Algebraic example with a law-aware Rust API, concrete WGSL specialization, a non-lawful negative control, and cost.* Met by `monoid-scan` for Rust and WGSL: polymorphism could not be kept through the computational representation, because the IR has no type variable and no operation parameter (read from its definition, as the plan records), and an extension of the IR was not tried, so this is neither a demonstration nor a ruling out in general (H7, "Partly."), the control cannot obtain the lawful implementation (H6), and static counts are compared (H8). **Not met:** the WESL side of the comparison (no linker run); compilation and run time are one unrepeated record.
4. *Shape-indexed example with const generics, a compile-fail test and an explanation of inexpressible constraints.* Met by `shape-indexed-matmul` (H9, H10) and section 5 for Rust and for WGSL as naga validates it. **Not met:** WESL ("WESL was not examined": the emitted text uses no WESL-only syntax and no linker is run). Alternative representations are limited to nested and flat dense storage.
5. *Refinement example with proof-backed introduction, boundary validation, preservation, a rejected invalid input and a rounding case.* Met by `refinement-api` (H11–H13), with the stated refutations of H11: the emitted refined items are fixed text and are tested, not proven.
6. *Capability assessment.* **Not met in full.** Section 4 records versions, generic and specialization mechanisms, associated types, value parameters, layout and aliasing with a source for each cell, and section 5 the rejection or alternative for each unavailable capability that the examples met. Not done: the separation of mathematical state and aliasing requirements from Rust-specific constraints; the borrowing rules were not read; the WESL column has no observation of a linker; several cells are inferences or not confirmed; H14 has no verdict. Typestate, units and ABI/layout are listed as follow-up questions without an assessment of what each would need.
7. *Research report with hypotheses before experiments, reproducible evidence, limitations, follow-up problems, and registered units.* Met by the plan, the four READMEs with their `check.sh`, this report, and the four units in `governance/units.json`. Theorem names are recorded here; axiom dependencies, tested inputs and negative controls are recorded in each README and manifest, and summarized in sections 1 and 2. No admission to a shared library is implied or proposed.
