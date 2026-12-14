# realization-relations

A Lean model of what links a mathematical type to an executable one. A *realization* is an interpretation relation between a representation (a type of executable values, such as `BitVec 32`) and a mathematical domain (a Lean type with its own operations and laws, such as `Int`). The experiment shows that the relation is many-to-many on concrete examples, proves how exact realizations compose, proves how rounded and checked conversions compose with explicit domain conditions and error terms and where that composition stops being closed, and scopes the link from a target AST to tool behaviour as a separate, weaker link.

It evaluates the hypotheses H1 to H4 of [docs/type-realization-plan.md](../../docs/type-realization-plan.md), which were written before this experiment. The hypotheses about an algebraic example, a shape-indexed example and a refinement example are left to separate experiments that the plan describes (planned; see docs/type-realization-plan.md); nothing here says anything about their results.

It emits no Rust and no WESL. Its subject is the theorems and the counterexamples, and the one program it reasons about, `u32_wrapping_add`, is the program of `experiments/overflow-policy`, which emits it. An experiment that printed that function again would add a second copy of text that is already emitted and tested, and no new evidence, so `check.sh` has no step that compiles or validates target code.

## Design

**The relation** (`RealizationRelations.Basic`). `Realization D R` holds `rel : R → D → Prop`: `rel r d` says that the representation value `r` stands for the domain value `d`. It is a relation because the examples need one: a word may stand for no value, for one or for many, and a value may have no representative, one or many. A total reading `val : R → D` is the special case `Realization.ofReading val`.

An operation `impl` of the representation *preserves* an operation `op` of the domain on a domain of validity `valid` (`Realization.Preserves₂`) when arguments that stand for values in `valid` give a result that stands for the result of `op`. This is the condition of a logical relation at a first-order binary type, with an explicit domain of validity. The laws of the domain stay in the domain; preservation is what carries them to the representation (`Realization.comm_of_leftUnique`).

The structure holds the relation only. The operations are not fields of it: preservation is stated for one pair of operations at a time, so one relation serves `+`, `*` and `-` without a signature type. This departs from the wording of H1 ("a record of a domain with its operations, a representation with its operations, and a relation") and is recorded under "Not proven".

**One machine type, four domains** (`RealizationRelations.Words`). A `u32` word is read as:

| Realization | Domain | The word stands for | Preserved, and where |
| --- | --- | --- | --- |
| `mod32` | `Int`, as integers modulo `2^32` | every integer whose residue it is | `+`, `*`, `-`, with no condition |
| `natBelow b` | `Nat`, below the bound `b` | `w.toNat` if it is below `b`, else nothing | `+`, where the sum is below `b` (`b ≤ 2^32`) |
| `bits32` | `Fin 32 → Bool`, sets of bit positions | the set of its set bits | `^^^` as symmetric difference, `&&&` as intersection |
| `f32` | `Int`, binary32 values in units of `2^-149` | its signed magnitude if finite, else nothing | no operation is treated here |

**One domain, two representations.** The integers modulo `2^64` are realized by `BitVec 64` (`mod64`) and by a pair of `u32` words, upper half first (`pairMod64`), the form the shared IR uses for 64-bit values (`Evidentc.Ir.U64`). The second is the composite of "a pair stands for the word `hi ++ lo`" and `mod64`.

**Approximate and partial** (`RealizationRelations.Approx`). `approx val e` is the realization in which `r` stands for every integer within `e` of its reading. Values are integers in a unit fixed per statement, as in `experiments/conversions`, whose predicates are reused: a rounded conversion (`Conversions.IsRounded`) is a map into such a realization, and a checked conversion (`Conversions.IsChecked`) is a partial map with a stated domain.

**The chain of evidence** (`RealizationRelations.Links`). For `+` of integers modulo `2^32` there are four links: domain to representation, representation to IR program, IR program to target AST, target AST to tool behaviour. The first three are theorems. The fourth is not a statement about Lean objects. The four are held as claims of the assurance model of evident-std (`Evident.Verification.Assurance`), which gives a derived claim the greatest lower bound of the statuses of its premises.

## What crosses each boundary

For the examples of this experiment:

| Boundary | Preserved | Erased | Checked | Unavailable |
| --- | --- | --- | --- | --- |
| Domain to representation | the operations with a preservation theorem, on their domain of validity | which domain is meant: one word has four readings, and the representation type does not say which | the domain of validity where the realization is partial (`natBelow`, checked conversions) | an order or an equality of the domain under `mod32`, where a word stands for many integers |
| Representation to representation (conversion) | the value, for a value-keeping conversion; the value within an error, for a rounded one | exactness, after a rounded conversion; being correctly rounded, after two roundings to nearest (one example) | the domain, for a checked conversion | a value, across a bitcast |
| Representation to target AST | the result on every pair of words (`rust_ast_realizes`, `wgsl_ast_realizes`) | the domain: the AST has the type `u32` only | nothing | a proof about printed text or a tool |

## Theorems

All names are in the namespace `RealizationRelations`. Every theorem below, and each theorem of another package that it relies on, is listed in `Axioms.lean`.

**Composition of exact realizations.**

- `Realization.Preserves₂.comp`: if `impl` preserves `opM` on `validM` under a realization of `M` by `R`, and `opM` preserves `opD` on `validD` under a realization of `D` by `M`, then `impl` preserves `opD` under the composite relation, on `Realization.pullValid`: `validD` holds, and every pair of intermediate values that stand for the arguments is in `validM`. No other hypothesis.
- `Realization.Preserves₂.mono`: preservation holds on every smaller domain of validity.
- `Realization.comm_of_leftUnique`: if every domain value has at most one representative and `op` is commutative, `impl` gives the same result in both orders on arguments that stand for valid values.
- `Realization.converts_ofReading_iff`: between total readings, a value-keeping conversion (`Realization.Converts`) is exactly `Conversions.IsExact`. `Realization.Converts.preserves`: a value-keeping conversion that commutes with the operations carries preservation to the other representation.

**Words.**

- `mod32_add`, `mod32_mul`, `mod32_sub`; `natBelow_add`; `bits32_xor`, `bits32_and`: the preservation statements of the table above.
- `mod32_total`: every word stands for an integer under `mod32` (its signed value), so the relation is not empty and the statements about `mod32` are not vacuous.
- `mod32_many`: the word `0` stands for `0` and for `2^32`. One example about order: `0xFFFFFFFF` stands for `-1`, which is below `0`, while `0xFFFFFFFF < 0` is false as unsigned words.
- `natBelow_partial`: with the bound `10`, the word `9` stands for `9` and the word `10` for no number.
- `f32_partial_many`: the NaN `0x7FC00000` stands for nothing; `+0` and `-0` both stand for `0`.
- `one_word_four_readings`: `0xFFFFFFFF` is `-1` modulo `2^32`, the natural number `4294967295`, the set of all 32 positions, and no binary32 value.
- `mod64_add`, `nat64_add`, `pairWord_add` (from `Evidentc.Ir.U64.add_append`), and the two chains obtained from the composition theorem: `pairMod64_add` (no condition) and `pairNat64_add` (the sum is below `2^64`).
- `natInt_add` and the third chain `u32Int_add`: a word as a non-negative integer through the natural numbers (`u32Int = (natBelow (2^32)).comp natInt`) preserves `+` of `Int` where the sum is below `2^32`. The condition is that of the inner link, `natBelow_add`, carried back along `natInt` by `Realization.pullValid`; in the two chains above the inner link `pairWord_add` has no condition.
- `pairAdd_comm`: the pair sum is commutative, obtained from the commutativity of `+` on `Int` through `Realization.comm_of_leftUnique`.

**Rounded and checked.**

- `isRounded_iff`, `approx_zero`: a rounded conversion maps into `approx`; with error `0` it is the reading.
- `IsRounded.comp`: two rounded conversions in sequence are rounded on the first domain and the second domain at the converted value, within the sum of the errors. `u32_f32_int_rounded` is the instance `u32` to binary32 to integer, from `Conversions.ofU32_rounded` and `Conversions.truncScaled_rounded`.
- `approx_step`: if `op` has the Lipschitz constant `L` and `impl` computes `op` of its own reading within `err` on `dom`, then from a value that stands for `z` within `e`, `impl` gives a value that stands for `op z` within `L * e + err`. `approx_two_steps`: two operations give `L₂ * (L₁ * e + err₁) + err₂`, under the first domain at the argument and the second at the first result.
- `double_lipschitz`, `doubleRne_rounded`, `double_rne_step`, `double_rne_two_steps`: an instance of the two theorems above. `doubleRne k r = rne k (2 * r)` computes the double of its reading within `2^k / 2`, and doubling has the Lipschitz constant `2`; so if `r` stands for `z` within `e`, `doubleRne k r` stands for `2 * z` within `2 * e + 2^k / 2`, and applying it twice stands for `2 * (2 * z)` within `2 * (2 * e + 2^k / 2) + 2^k / 2`. `double_rne_attained`: at `k = 2` the first bound is attained: `3` stands for `2` within `1`, `doubleRne 2 3 = 8`, and `8` is `4 = 2 * 1 + 2^2 / 2` away from `2 * 2`.
- `rne_multiple`, `rne_nearest`, `rne_tie_even`, `rne_rounded`: `rne k n` is a multiple of `2^k`, no multiple of `2^k` is closer to `n`, at a tie the quotient of the result is even, and the error is at most half a step.
- `trunc_trunc`: truncating to a multiple of `2^j` and then of `2^k`, `j ≤ k`, is truncating to a multiple of `2^k`.
- `IsChecked.comp`: two checked conversions in sequence are the checked form of the composite on the first domain and the second domain at the converted value. `uChecked_isChecked`, `through_narrower_isChecked`: the instance of a natural number to 16 bits through 8 bits.

**The chain.**

- `program_add` (from `OverflowPolicy.u32WrappingAdd_eval`), `program_realizes`: the IR program returns `a + b` and so realizes `+` of integers modulo `2^32`.
- `rust_ast_realizes`, `wgsl_ast_realizes` (from `OverflowPolicy.rust_eval`, `OverflowPolicy.wgsl_eval` and `OverflowPolicy.programs_checked`, which apply `Evidentc.Ir.Program.toRust?_eval` and `Evidentc.Ir.Program.toWgsl?_eval`): the Rust and the WGSL AST realize it, under the AST semantics of the shared library.
- `endToEnd_status`: the claim derived from the four links is `assumed` and carries the assumption `link_target_ast_to_tool`. `endToEnd_tested`: with that link tested it is `tested`.
- `chain_proven_iff` (from `Evident.Verification.Assurance.combineStatus_le` and `Evident.Verification.Assurance.le_combineStatus`): a claim derived from premises is `proven` exactly when every premise is. `endToEnd_not_proven`: so the end-to-end claim is not `proven` while one link is not.

## Negative controls

Each is a theorem that pins the values involved.

- `natBelow_add_wraps`, `natBelow_add_needs_valid`: `0xFFFFFFFF + 1 = 0` as words; the arguments stand for `4294967295` and `1`, and the result stands for `0`, not for their sum. So `natBelow_add` fails without its condition.
- `pairNat64_add_wraps`, `pairNat64_add_needs_valid`: `(0xFFFFFFFF, 0xFFFFFFFF) + (0, 1) = (0, 0)` as pairs; the arguments stand for `18446744073709551615` and `1`, and the result stands for `0`. So the second chain fails without the condition that the composition theorem gives it.
- `u32Int_add_wraps`, `u32Int_add_needs_valid`: in the third chain the words `0xFFFFFFFF` and `1` stand for the integers `4294967295` and `1`; their sum as words is `0`, which stands for `0` and not for `4294967296`. So the third chain fails without the condition that comes from its inner link.
- `add_not_symmDiff`: `1 + 1 = 2` and `1 ^^^ 1 = 0`: the operation that realizes `+` modulo `2^32` does not realize the symmetric difference.
- `bitcast_not_converts` (from `Conversions.bitcast_not_value`): the bitcast from `u32` to binary32 is not a value-keeping conversion between the two readings. `zeroExtend_converts` (from `Conversions.zeroExtend_exact`) is the positive case.
- `double_rounding`, `rne_rne_ne`, `double_rounding_error`, `rne_rne_rounded`: `rne 2 5 = 4`, `rne 3 4 = 0` and `rne 3 5 = 8`. The error of the composite is `5`, the error of the direct rounding is `3`, the half step of `rne 3` is `4`, and the composed bound of `IsRounded.comp` is `2 + 4 = 6`.
- `checked_through_narrower`: `256` to 16 bits through 8 bits is `none`; directly it is `some 256`. This is not a failure of composition (`IsChecked.comp` holds): it shows that the composite domain is smaller than the domain of the direct conversion.

`check.sh` adds controls of the checks themselves: three example lines with a wrong value, each of which `check_examples.py` must report as exactly one mismatch at the added line; a manifest in which a proven claim names a compiler, which `check_tool_names.py` must report; and a requirement that the end-to-end claim be proven, which the requirement checker must report as unmet.

## The hypotheses

| | Result | Evidence |
| --- | --- | --- |
| H1 | supported, with a narrower definition than its wording | One definition, `Realization`, written on top of the existing libraries with no change to `Evidentc`. (a) One domain, two representations: `mod64_add`, `pairWord_add`, `pairMod64_add`. (b) One machine type, four domains: `mod32_add`, `natBelow_add`, `bits32_xor`, `f32_partial_many`, `one_word_four_readings`. Neither direction of the relation is a total function in every instance, and the theorems go through: from words to values, `mod32_many` (many values) and `natBelow_partial`, `f32_partial_many` (no value); from values to words, `f32_partial_many` (two zeros); `Realization.Preserves₂.comp` assumes nothing about the relations. A single instance may be a function in one direction (`mod32` is a total function from integers to words). Negative control: `bitcast_not_converts`. Narrower: the structure holds the relation only, the binary32 reading has no operation, and NaN payloads have no domain value. |
| H2 | supported, for binary operations | `Realization.Preserves₂.comp` has the two preservation statements as its only hypotheses, and is used for three chains. In `pairMod64_add` and `pairNat64_add` the inner link is the same and has no condition, so only the outer validity is exercised; in `u32Int_add` the condition is the inner one, carried back along the outer relation. The domain of the composite is the outer validity together with the inner validity at every intermediate value, which is the form the hypothesis expected. The counterexamples for a dropped condition are `pairNat64_add_wraps` (outer) and `u32Int_add_wraps` (inner). No chain was found that fails outside a condition that neither part states. |
| H3 | supported | Composition with a domain term and an error term, for conversions: `IsRounded.comp` with the instance `u32_f32_int_rounded`, and `IsChecked.comp`; for an approximately preserved operation: `approx_step` and `approx_two_steps` with the instance `double_rne_step`, `double_rne_two_steps`, whose first bound is attained (`double_rne_attained`). The instance of an operation is a model of this package on natural numbers (doubling with rounding), not a binary32 operation. Rounded and checked conversions are each closed as a kind: the composite is rounded with a larger error, or checked on a domain that may be smaller than that of the direct conversion (`checked_through_narrower`), as in the exact case. What is not closed is being correctly rounded: `double_rounding` and `rne_rne_ne`. Truncation composes in this model (`trunc_trunc`) and rounding to nearest fails on one example; that the failure is a property of rounding to nearest in general is an inference from these two facts and is not proven. The counterexample is on natural numbers, not between binary formats, and the error term for an operation needs a Lipschitz constant of that operation, which the hypothesis did not name. |
| H4 | partly supported | Supported for this experiment: the manifest states the four links with their statuses for one function; the first three compose to `rust_ast_realizes` and `wgsl_ast_realizes`, which are not vacuous because every word stands for an integer (`mod32_total`); the fourth is `assumed`; `endToEnd_status`, `endToEnd_tested`, `chain_proven_iff` and `endToEnd_not_proven` show that the derived claim is `assumed` or `tested` and never `proven`; and no proven claim of the manifest names a tool (tested, a search for words). Not examined: the manifests of the other experiments, which the hypothesis is also about. The fourth link has no test in this package. |

## Claims

`lake exe generate manifest` prints the claims. Proven: `one_machine_type_several_domains`, `relation_not_function`, `one_domain_two_representations`, `wrong_readings_rejected`, `exact_realizations_compose`, `validity_condition_needed`, `rounded_obligations_compose`, `double_rounding`, `checked_obligations_compose`, `status_of_a_chain`, and the links `link_domain_to_representation`, `link_representation_to_ir` and `link_ir_to_target_ast`. Assumed: `link_target_ast_to_tool` and, derived from the four links, `target_execution_realizes_domain`. The statuses of the links and of the derived claim are read from the Lean definitions `RealizationRelations.links` and `RealizationRelations.endToEnd`, the objects of the theorems, so the manifest cannot state another status than the one proven.

Tested, on what `check.sh` ran:

- `rounding_models_match_python`: the values of `rne`, `truncTo` and two of each in sequence, evaluated by compiled Lean, against `check_examples.py`, which uses Python's `round` on `fractions.Fraction` and integer floor division: 7710 example lines (the exponents 1 to 5, the numbers 0 to 256), 0 mismatches. Not a statement about other arguments.
- `proven_claims_name_no_tool`: none of the 13 proven claims has one of the words rustc, naga, cargo, wgpu, GPU, driver or compiler in its evidence or scope. A search for words, not a review of meaning.

Unknown: `other_experiments_links`, `double_rounding_between_formats`, `not_covered`.

## Not proven

- **The definition is narrower than a record of operations.** `Realization` holds the relation only. Preservation is stated per operation, for operations of two arguments in the exact case and of one argument in the approximate case. Predicates, an order, and laws other than commutativity are not carried.
- **Preservation is vacuous for an empty relation.** `Preserves₂` holds of every pair of operations when nothing is related (`natBelow 0`, for example). That values are related is a separate statement, proven for `mod32` only (`mod32_total`); for the other readings the theorems with pinned values show single related pairs.
- **Exact does not mean readable.** Under `mod32` a word stands for many integers, so no integer can be read back from a result. `mod32_many` gives one example where the unsigned order of words disagrees with the order of the integers they stand for; that no operation on words preserves the order or the equality of integers is not proven.
- **The binary32 reading has no operation.** `f32` reads finite patterns and nothing else. Binary32 arithmetic as a realization of real or rational arithmetic, infinities, NaN payloads, overflow and underflow are not treated; the experiments on numerical representations treat them.
- **`rne`, `truncTo` and `doubleRne` are models of this package**, written for the examples: rounding of natural numbers to multiples of a power of two. `rne` is constrained by `rne_multiple`, `rne_nearest`, `rne_tie_even`, `rne_rounded` and, with `truncTo`, compared with Python on the example lines; they are not the rounding of any binary format. A double rounding between two binary formats is not exhibited, and why rounding to nearest fails to compose where truncation does is not proven.
- **The bounds are upper bounds.** The bound of `approx_step` is attained in one instance (`double_rne_attained`). That the errors of `IsRounded.comp` and `approx_two_steps` are attained is not proven; `double_rounding_error` shows one composite error, `5`, below its bound `6`.
- **The approximately preserved operation is a toy.** The issue's approximate realization is shown for conversions with existing theorems of binary32 (`u32_f32_int_rounded`) and for one operation of this package's own model (`double_rne_step`). No binary32 operation is shown to preserve a real or rational operation within an error.
- **One domain condition is left as a hypothesis.** `u32_f32_int_rounded` requires that the binary32 value of the `u32` is finite. It is not discharged here.
- **Errors are integers in a common unit.** Relative errors and errors in units of the last place are not modelled.
- **The composite domain of validity quantifies over intermediate values.** For a relation that gives a domain value several intermediate values, `Realization.pullValid` requires the inner validity at each of them, which may be stronger than needed. No weaker sufficient condition is proven.
- **The chain is for one function.** `u32_wrapping_add` and integers modulo `2^32` only. That the printed text is the AST, and that a Rust compiler or a WGSL implementation executes it as the AST semantics says, is an assumption with no test in this package; `experiments/overflow-policy` emits the text and tests it.
- **Nothing is emitted.** No Rust, no WESL, no static cost, no run on a CPU or a GPU. Target types and APIs are left to separate experiments, which are planned (see docs/type-realization-plan.md).

## Searched before writing

- Lean core (`Init`, `Std`): searched for `Realiz`, `Represent`, `Abstraction`, `Simulation` and `Refines`; no relation between a representation and a domain with preservation and composition was found. The readings themselves are core's: `BitVec.ofInt`, `BitVec.toNat`, `BitVec.getLsbD`.
- This repository: `experiments/conversions` states its four kinds over two total readings into a common set of values (`IsExact`, `IsRounded`, `IsChecked`, `IsBitcast`); they are reused, and `Realization.converts_ofReading_iff` and `isRounded_iff` prove the agreement. `experiments/refined-values` carries a predicate with a value. `experiments/reference-realization` compares a program with an enclosure. `experiments/binary-format` argues, without a theorem, that rounding a quotient twice is harmless in its reference; it has no double rounding counterexample. `Evidentc.Ir.U64` proves the pair operations against `BitVec 64`; `pairWord_add` restates its `add_append` as a preservation. `Evident.Verification.Assurance` already has statuses, their order and derived claims; it is used as it is.
- Mathlib (the revision that `experiments/reference-realization` pins, `Mathlib/Logic/Relator.lean`): `Relator.LiftFun`, written `R ⇒ S`, is `∀ a b, R a b → S (f a) (g b)`, the unconditional form of preservation: `ρ.Preserves₂ (fun _ _ => True) op impl` is `(ρ.rel ⇒ ρ.rel ⇒ ρ.rel) impl op`, and the hypothesis of `Realization.comm_of_leftUnique` is `Relator.LeftUnique ρ.rel`. It has no domain of validity, and its module lists composition laws as not done. It is not reused, because this package and the two it requires depend on Lean core and evidentc only; the agreement stated in this item is read off the two definitions and is not checked in Lean, since mathlib is not imported. Mathlib's homomorphisms and equivalences of algebraic structures are functions, which a partial, many-valued relation is not. The notion is that of the logical relations of Mitchell, *Representation Independence and Data Abstraction* (POPL 1986).

## Running

```
bash experiments/realization-relations/check.sh
```

`check.sh` builds evident-std, evidentc and this package (no mathlib, every Lean process under a bound of 3 GiB of resident memory, `scripts/lean-mem.py`), prints the axioms of the 78 theorems of `Axioms.lean`, generates `out/` (examples, manifest), compares the examples with Python, searches the proven claims for the name of a tool, runs the requirement checker, and verifies the tested claims. It needs Lean (through elan) and python3; it does not need rustc or naga. `out/` and `.lake/` are build output and are not committed.
