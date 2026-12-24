<div align="center">

# takakazu

**A model compiler from Lean mathematics to Rust and WESL, with a claim and its evidence for every guarantee.**

<img src="docs/assets/overview.svg" alt="The model author writes relations, domains and required properties. takakazu turns them into Rust and WESL code, a manifest of claims, and a list of unmet requirements." width="820" />

</div>

---

## Key ideas ✨

- 📐 **Write the mathematics, not the procedure.**
  - The author states relations, input domains and required properties in Lean.
  - Solving steps, evaluation order and rounding are decisions of the compiler, and each one is recorded.
- 🧾 **A claim for every guarantee.**
  - Each property of the output is marked proven, tested, assumed, unknown or refuted.
  - Each mark comes with its evidence, such as a theorem name or the platforms and inputs of a test.
- 🚫 **Requirements are never silently weakened.**
  - If you require a proven error bound and none exists, the build reports it as unmet.
- 🔢 **Real numbers and machine numbers are kept apart.**
  - A theorem over ℝ says nothing about f32 results.
  - The finite computational model makes rounding, overflow and evaluation order explicit.
- 🖥️ **CPU and GPU from one model.**
  - The same model produces Rust for the CPU and WESL for the GPU.
- 📦 **No runtime dependency.**
  - Generated code is usable and distributable without takakazu.

## Your first function 🚀

This section turns one Lean function into a Rust function and a WGSL function. You need [elan](https://github.com/leanprover/elan), the Lean toolchain manager. Make a new directory with three files.

1. `lean-toolchain`: a copy of [the file of the same name](lean-toolchain) in this repository.

2. `lakefile.toml`: the package, which depends on takakazu's library `evidentc`. Lake records the commit that it fetched in `lake-manifest.json`.

   ```toml
   name = "my_kernels"

   [[require]]
   name = "evidentc"
   git = "https://github.com/kamiazya/takakazu"
   rev = "main"

   [[lean_lib]]
   name = "First"
   ```

3. `First.lean`: the function, and the commands that generate code from it.

   ```lean
   import Evidentc.Frontend.Reify
   import Evidentc.Frontend.Translate

   -- An ordinary Lean function on 32-bit words.
   def scramble (x : BitVec 32) : BitVec 32 :=
     let y : BitVec 32 := x ^^^ (x >>> 15)
     y * 2654435769

   -- Read it as a model. This also proves `scrambleModel.denote_eq`: the model returns the same
   -- value as `scramble` for every input.
   model_frontend scrambleModel from scramble

   -- Print the Rust and the WGSL function, or fail with the reason.
   #eval do
     let program ← IO.ofExcept scrambleModel.toChecked
     IO.println (← IO.ofExcept (program.toRust? "scramble")).print
     IO.println (← IO.ofExcept (program.toWgsl? "scramble")).print
   ```

Build once, then print the code. The first build also compiles the part of the library that the file imports, which takes a few minutes.

```console
$ lake build First
$ lake env lean First.lean
pub fn scramble(x: u32) -> u32 {
    let y = x ^ (x >> 15u32);
    y.wrapping_mul(2654435769u32)
}
fn scramble(x: u32) -> u32 {
    let y = x ^ (x >> 15u);
    return y * 2654435769u;
}
```

- **What is proven.** The theorems `Model.toRust_eval` and `Model.toWgsl_eval` in [Evidentc/Frontend/Translate.lean](Evidentc/Frontend/Translate.lean) say that the generated Rust and WGSL syntax trees return the model's value for every input. What a Rust or WGSL compiler does with the printed text is outside these proofs.
- **What is read.** `model_frontend` reads a fixed set of operations on `BitVec 32` and refuses everything else with an error that names the term. The header of [Evidentc/Frontend/Reify.lean](Evidentc/Frontend/Reify.lean) lists what it reads and each kind of refusal.

This example asks for no accuracy, input range or evidence. The next one does.

## Example 🔍

The example below comes from the [derive-rayleigh experiment](https://github.com/kamiazya/takakazu/tree/540f891462239698131dc7bcde925bd302ebdf90/experiments/derive-rayleigh), which is archived at that commit with its GPU runner. It computes the Rayleigh scattering coefficient of air at sea level.

The `lake exe generate` commands below run in the directory `experiments/derive-rayleigh` of a checkout of that commit, not at the root of this repository. That package also needs mathlib; its `check.sh` shows every step.

### 1. The author writes a relation and a domain

The author writes no solving steps and no evaluation order.

```lean
-- β · λ⁴ = k   (λ in µm, β in 1/km)
def skyRel : Rel := ⟨.mul (.var .beta) (.pow (.var .lam) 4), .var .k⟩
```

### 2. takakazu derives a formula and proves when it holds

A solving rule turns `x · c = r` into `x = r / c` and emits the side condition `c ≠ 0`. Lean proves that the author's domain discharges the condition. It also proves that the result fails without the condition.

```lean
theorem sky_equiv (ρ : Var → ℝ) (hlam : 0 < ρ .lam) :
    skyRel.Holds ρ ↔ ρ .beta = ρ .k / ρ .lam ^ 4

theorem sky_equiv_needs_condition :
    ¬ ∀ ρ : Var → ℝ, skyRel.Holds ρ ↔ ρ .beta = ρ .k / ρ .lam ^ 4
```

### 3. The formula is lowered to Rust and WESL

```console
$ lake exe generate rust
```

```rust
pub fn rayleigh(wavelength_nm: f32) -> f32 {
    let lambda_um: f32 = (wavelength_nm) / (1000.0);
    let cse_0: f32 = (lambda_um) * (lambda_um);
    (0.00124062) / ((cse_0) * (cse_0))
}
```

```console
$ lake exe generate wesl
```

```wgsl
fn rayleigh(wavelength_nm: f32) -> f32 {
    let lambda_um: f32 = (wavelength_nm) / (1000.0);
    let cse_0: f32 = (lambda_um) * (lambda_um);
    return (0.00124062) / ((cse_0) * (cse_0));
}
```

### 4. Every claim comes with its status and evidence

```console
$ lake exe generate manifest
```

An excerpt; `...` marks text left out of the generator's output:

```json
{"claim": "real_model_equivalence", "status": "proven",  "evidence": "DeriveRayleigh.sky_equiv"}
{"claim": "f32_literal_rounding",   "status": "assumed", "evidence": "target language rules"}
{"claim": "bounded_numeric_error",  "status": "proven",  "evidence": "DeriveRayleigh.sky_f32_error, ...",
 "scope": "for every finite f32 input x with 1 ≤ x ≤ 10^6 ... |result − k/λ^4| ≤ ((1+u)^2/(1−u)^7 − 1)·k/λ^4 ... u = 2^-24 ..."}
{"claim": "cpu_gpu_agreement_wesl", "status": "tested",  "evidence": "tests/gpu-conformance/run-rayleigh.sh: WGSL on Mesa lavapipe ..."}
{"claim": "finite_on_positive_inputs", "status": "refuted",
 "scope": "positive f32 inputs whose λ^4 underflows to 0 give +inf"}
```

### 5. Unmet requirements fail the build

```console
$ lake exe generate check real_model_equivalence=proven,bounded_numeric_error=proven,finite_on_positive_inputs=tested
requirements unmet:
  finite_on_positive_inputs: required tested, actual refuted (positive f32 inputs whose λ^4 underflows to 0 give +inf)
$ echo $?
1
$ lake exe generate f32-example check bounded_numeric_error=proven
requirements unmet:
  bounded_numeric_error: required proven, actual unknown (no bound on the f32 error of f32_ops has been established (it subtracts, so no relative bound follows from the standard model))
$ echo $?
1
```

## How it works ⚙️

<div align="center">
<img src="docs/assets/pipeline.svg" alt="Pipeline: modelling language in Lean, mathematical transformation with side conditions, finite computational model, formal core IR with claims, lowering to Rust and WESL. A CAS or an AI proposes transformations; Lean checks the proofs." width="560" />
</div>

1. **Modelling language.** The model is a typed syntax tree embedded in Lean, with a meaning over the real numbers.
2. **Mathematical transformation.** This stage covers solving, simplification, discretisation and approximation.
   - Each step states the conditions under which it is valid and passes them on.
   - A computer algebra system or an AI may propose candidate steps. Lean decides whether a proof holds.
3. **Finite computational model.** This stage fixes number formats, rounding, overflow, special values and evaluation order. Claims about executed code are stated against this model, not against ℝ.
4. **Formal core IR.** The IR holds the finite model together with the claims attached to it.
5. **Lowering and backends.** Lowering may choose only transformations that preserve the required properties. The backends emit Rust and WESL.

## Guarantees 🛡️

Each property of the output has its own status. There is no single global level.

| Status | Meaning |
|---|---|
| proven | A Lean theorem, named in the manifest |
| certified | A checkable certificate produced for this output |
| runtime checked | Checked by code that runs with the output |
| tested | Observed on stated platforms and inputs; says nothing beyond them |
| assumed | Taken as given, such as target language rules |
| unknown | Not established |
| refuted | A counterexample is known |

A claim can have several independent supports, for example a test on one platform and a test on another; in the assurance model, a claim with a refuted support meets no requirement (`Evident.Verification.Assurance.not_satisfied_of_refuted`). A requirement reads every claim with its id, so a refuted claim is not hidden by another claim with the same id (`Evident.Verification.Assurance.Requirement.not_satisfied_of_refuted`). Each claim in a manifest that covers several targets, such as that of the reference consumer `tests/generation`, also names its target (Rust, WESL, or shared by both) and its layer (model, lowering, printing, linking or execution).

A claim can say what it is about, its subject: for example the model, or the generated Rust. A requirement is keyed by its id and its subject, matched exactly, and is written `id@subject=level` (the subject is the text between the first `@` and the `=`); `id=level` names no subject. A requirement about one subject is not met by a claim about another, so a proof about the model does not meet a requirement on the generated code, and a requirement that names no subject is not met by a claim about some subject (`Evident.Verification.Assurance.Requirement.not_satisfied_of_no_claim_about`, `Evident.Verification.Assurance.Requirement.not_satisfied_of_only_claims_about`, `Evidentc.unmetRequirementsAbout_no_subject`). Manifests and requirements that name no subject keep their verdicts, for the levels proven and tested that a requirement can ask (`Evidentc.satisfied_toStd_iff_satisfiedById`). When a generator starts to give a claim a subject, a requirement that names that id without `@` stops being met and must be rewritten as `id@subject=level`; this is deliberate, since the requirement did not say what it was about. Evidence about one subject is never reused for another implicitly: a derivation that does not state the subject of its conclusion reads only claims with no subject, and its conclusion is at most unknown when a premise names one (`Evident.Verification.Assurance.deriveFrom_filter_no_subject`, `Evident.Verification.Assurance.derive_status_le_unknown`); the only way is an explicit derivation that states the subject of the conclusion and names each premise by its id and subject (`Evident.Verification.Assurance.deriveFromAbout`), which the conclusion records. The limits: the subjects come from a table that the generator supplies, from claim ids to subjects, and an id that is not in the table has no subject. The table fails open in one direction: removing a row turns `id@subject=level` from met to unmet, which is safe, but turns `id=level` from unmet to met when the claim reaches the level; the check neither tells a claim with no subject from a claim with no row nor pins the table (a third state and a pin of the table are the subject of issue #793). A subject is a free string, compared as written. A claim id that contains `@` cannot be required, since `a@b=proven` is the id `a` about the subject `b` (`@b=proven` and `a@=proven` are errors), nor can an id that contains `=` or `,`; a generator's check of its claims rejects such ids (`Evidentc.claimsWellFormed`). A conclusion with supports carries no subject. There is no claim about every subject, so a refutation about one subject fails the requirements on that subject only.

A claim of the assurance model can also say over which inputs it holds, and a requirement over which inputs it asks: a range, given as closed integer intervals for named variables, in a field of its own beside the id and the subject (`Evident.Verification.Assurance.Domain`). A claim with no stated range is not read as a claim over every input. A requirement is met when the range of some claim serves it, no refutation applies, and the ranges compared are well-formed. A claim supports the requirement when it has its id and its subject and its range covers the asked one; its range serves when that claim and every claim with the id and the subject over the same range reach the level and carry only allowed assumptions. So records over one range are compared and the weakest decides, and a record over another range is not: a test over `[0, 20]` beside a proof over `[0, 10]` leaves a requirement for proven over `[2, 5]` met (`Evident.Verification.Assurance.Requirement.SatisfiedWith.cons_of_other_range`). A refuted claim with the id and the subject fails the requirement unless its range is provably disjoint from the asked one, also when the ranges only overlap (`Evident.Verification.Assurance.Requirement.not_satisfied_of_refuted`); the one exception is a requirement for the level refuted, which every status reaches and which `--require` cannot ask for. A range is well-formed when no variable is constrained twice and no interval is empty (`Evident.Verification.Assurance.Domain.wellFormed`); a requirement over a range that is not, or with a claim of its id and subject over one, is not met (`Evident.Verification.Assurance.Requirement.not_satisfiedWith_of_illFormed`, `Evident.Verification.Assurance.Requirement.not_satisfiedWith_of_illFormed_claim`). Narrowing the asked range to a well-formed range keeps a met requirement met (`Evident.Verification.Assurance.Requirement.Satisfied.narrow`), and evidence is never reused beyond its range (`Evident.Verification.Assurance.Requirement.not_satisfiedWith_of_no_claim_over`). Migration: a manifest has no range, a `--require` spec has no grammar for one, and the manifest format is unchanged, so existing manifests and specs keep their verdicts and reports (`Evident.Verification.Assurance.Requirement.satisfiedAllowing_iff_satisfiedByKey`, `Evidentc.parseAllowingProfile_domain`, `Evidentc.unmetRequirementsWithAbout_eq`). A generator that states ranges supplies a table from claim ids to ranges beside the tables of subjects and of assumptions (`Evidentc.DomainTable`, `Evidentc.Claim.toStdWithAboutOver`) and checks a profile built in Lean (`Evidentc.unmetProfileOver`); once a claim has a range, a requirement on it that asks for none is no longer met, and a claim whose assumptions are not known still meets no requirement. Lean code that builds a claim or a requirement of the assurance model with the anonymous constructor gives the new last field (`none` for no range). The limits: the integers are not interpreted (the generator and the author of the requirements share an encoding); the inclusion and disjointness tests are sufficient tests, and a wrong answer of either is on the refusing side (a claim does not support, or a refutation applies); the test for "the same range" is the inclusion test in both directions, and a wrong answer of it would be on the accepting side, since two records over equal ranges that it does not relate are not compared, but on well-formed ranges it is complete (`Evident.Verification.Assurance.Domain.same_complete`) and the other ranges are refused, so a weaker record over an equal range defeats the stronger however the two ranges are written, or the requirement is not met (`Evident.Verification.Assurance.Requirement.not_satisfiedWith_of_not_good_of_same_points`, `Evident.Verification.Assurance.Requirement.not_satisfied_of_range_not_recognised`); a generator therefore writes a range with each variable constrained once and no empty interval, and an entry of its table of ranges that is not so written makes the requirements on that claim unmet, with a message that says so; there is no union of ranges; a weaker record over a wider or narrower range is not read as a contradiction, only a refutation is read across ranges; and a derived claim carries no range unless its author states one: the stated range must be inside the range of every premise, a premise with no stated range does not support a conclusion over a range, and otherwise, or when a range is not well-formed, the conclusion is at most unknown (`Evident.Verification.Assurance.deriveAbout_status_le_unknown`, `Evident.Verification.Assurance.deriveAbout_status_le_unknown_of_no_domain`, `Evident.Verification.Assurance.deriveAbout_status_le_unknown_of_illFormed`). The table of ranges fails open in the same direction as the table of subjects: a claim whose row is lost at the generator is read as a claim with no stated range, which stops meeting a requirement over a range (safe) and starts to count for a requirement that asks for none, and the check does not pin the table. The full rule and its limits are in [std/README.md](std/README.md).

Some code has no single result: Rust leaves the precision of `f32::powi` unspecified, and an optimised build may evaluate `powi` of a constant at compile time in `f64` and round the result to `f32`, so a reference implementation that calls it can give different bits in a release and a debug build. A claim about such code is made once per build profile, each with its own id, which names the build profile, and its own status (`Evidentc.BuildProfileClaim`); a requirement then names the build profile it needs. Generated f32 code does not depend on the build profile in this way: a power by a constant is written out as a fixed product tree, such as `(x * x) * (x * x)` for `x ^ 4`.

Generated f32 code can negate a value (`-x`, IR `FExpr.neg`): the sign bit flipped, also of a zero and of a NaN, so `-(+0)` is `-0`, which `0 - x` is not. Since negation was added, a result of the binary32 model can be a NaN with the sign bit set (`-x` of a NaN); before, every NaN result of the model was the one quiet NaN `0x7FC00000`. Comparisons of results treat every NaN as equal, whatever its bits. That `a + (-(x * k))` and `a - x * k` have the same bits is the definition of subtraction in the model (`Evidentc.Binary32.rne_add_neg_mul`, `Evidentc.Ir.FExpr.add_neg_mul_eval`). Rewriting a negative coefficient, `a + x * (-k)` into `a - x * k`, is another matter: it keeps the value under round-to-nearest-even except perhaps the sign of a zero, and a directed rounding of the product can break it, since rounding `x * (-k)` down is rounding `x * k` up. Directed rounding is not covered by these statements.

A requirement is written `claim=level`, with the level `proven` or `tested`. A requirement can also allow named assumptions, as `claim=level/a+b`: a claim that carries an assumption the requirement does not allow fails it whatever its status, and `claim=level` allows none (`Evident.Verification.Assurance.Requirement.not_satisfiedAllowing_of_not_allowed`). The level and the allowed assumptions are independent: allowing a name never lowers the level (`Evidentc.unmetRequirementsWith_level_reached`). The check reads the assumptions of a claim from a table that the generator gives it (`Evidentc.runCheckWith`, `Evidentc.AssumptionTable`), not from a manifest. An entry of the table says that the claim rests on no assumption, that it rests on the named ones, or that its assumptions are not known; a claim whose assumptions are not known meets no requirement, whatever the requirement allows, so forgetting an entry never turns an unmet requirement into a met one (`Evidentc.unmetRequirementsWith_of_forgets`). A requirement can name a subject and allowed assumptions together, as `id@subject=level/a+b`. One check reads both tables, the subjects and the assumptions (`Evidentc.runCheckWithAbout`), and the checks with one table or none are cases of it. A claim about a subject keeps its assumptions: a subject does not stand for "no assumption", and a claim about a subject whose assumptions are not known meets no requirement (`Evidentc.unmetRequirementsWithAbout_ne_nil_of_unknown`, `Evidentc.unmetRequirementsWithAbout_of_forgets`). The check with subjects and without a table of assumptions (`Evidentc.runCheckAbout`) reads every manifest claim as naming none, as the check without a table does. A table that states "no assumption" falsely is not detected, and a table has no inventory. The manifest format has no field for assumptions, so the check without a table (`Evidentc.runCheck`) reads every manifest claim as naming none: this is a reading by design, which nothing establishes, and a generator whose claims rest on assumptions uses the form with a table. The check of the library evident is the same on its own: its plain check, `Evident.Verification.Assurance.check`, allows no assumption, so a claim that names an assumption, or whose status is assumed, meets no requirement under it, one for the level assumed included (`Evident.Verification.Assurance.Requirement.not_satisfied_of_assumptions`, `Evident.Verification.Assurance.Requirement.not_satisfied_of_assumed`); a requirement that accepts an assumption names it (`Evident.Verification.Assurance.checkAllowing`), and the plain check is that check with nothing allowed (`Evident.Verification.Assurance.check_met_iff_checkAllowing_nil`). The table of every case, and what to write where a profile relied on a check that compared statuses only, are in [std/README.md](std/README.md). For a spec written without `/` (the specs that `Evidentc.parseProfile` reads), the verdicts of `Evidentc.runCheck` are those of the level alone as well (`Evidentc.unmetRequirements_eq_nil_iff_satisfiedLevel`): its levels are proven and tested, and a manifest claim carries an assumption only when it is assumed. `Evidentc.Claim.json` writes no assumptions; a generator may render a derived claim with a key of its own, as `experiments/assumed-ops` renders `assumptions` for its one derived claim and passes the same names to the check.

Requirement profiles can be combined. Examples are research use, formal verification, determinism across CPU and GPU, and bounded numerical error.

## Static cost 📏

Each manifest also records, under `cost`, how many operations of each kind every generated function contains, in Rust and in WGSL. The counts are computed in Lean from the target ASTs that the code is printed from (`Evidentc/Target/Cost.lean`), so they are exact for the emitted text and the same on every machine. For each function the manifest gives `static`, every operation once where it is written; `per_call`, the operations that one call evaluates, with each loop body counted once per iteration (every loop runs its literal trip count; both values of a WGSL `select` or a Rust `if` are counted); and `loops`, each with its depth, trip count and body. From `tests/generation/expected/manifest.json`:

```json
"wgsl": {
  "xorshift32_step": {"static": {"u32.xor": 3, "u32.shl": 2, "u32.shr": 1}, "per_call": {"u32.xor": 3, "u32.shl": 2, "u32.shr": 1}, "loops": []}
```

The committed manifest of `tests/generation/expected`, and the committed `cost*.json` of the experiments whose manifests are not committed, are compared with what the generators produce, and CI fails when they differ. A lowering that recomputes a shared subexpression, splits a computation or stops folding a constant therefore shows as a changed count in the diff of a pull request.

This is a static measure, not a benchmark. Operations of different kinds cost different amounts, and the counts say nothing about what a compiler or GPU driver makes of the code (constant folding, common subexpressions, instruction selection such as rotations or fused multiply-adds), about scheduling or latency, about memory traffic and caches, about register pressure, about bounds checks that an implementation adds to a run-time index, or about GPU occupancy. The loop counter, its comparison and its increment are not counted.

## Non-goals

- Compiling arbitrary Lean programs. Only models written in the modelling language are compiled.
- Verifying the compiler itself end to end.

## Repository layout 🗂️

| Path | Contents |
|---|---|
| `Evidentc/` | The evidentc library (working name), the shared Lean library that every generator builds on: SHA-256, layer fingerprints, the claim model (status, evidence, scope, and build-profile claims, one per build profile, for code whose bits depend on it), manifest rendering, the requirement checker, the assurance report of a crate's manifests (`Evidentc/Report.lean`), typed targets (`Evidentc/Target/`: Rust and WGSL ASTs, each with its semantics and printer, and the static cost of the functions printed from them, `Evidentc/Target/Cost.lean`), a finite model of IEEE 754 binary32 with round-to-nearest-even, square root included, with truncation to an integer, conversion to `u32` and bit cast defined where Rust and WGSL agree (`std/Evident/Numerics/Binary32.lean` in evident, named in Evidentc by `Evidentc/Target/Binary32.lean`), and an IR over several `u32` variables (xor, and, or and complement, shifts and rotation by a constant, shifts by an amount proven below 32, wrapping `+` and `*`, `/` and `%` by a divisor proven non-zero, a branch-free `select` on an unsigned comparison, and the loop `for i in 0..N` with a literal `N`, no `break`, a readable `u32` counter and a block-scoped body, proven equal to its body unrolled `N` times when the body consists of assignments) with one or several `u32` result words (returned as an array, or stored back into a state array in place) or `f32` results (`+`, `-`, `*`, `/`, negation, square root, truncation toward zero, decimal literals, conversion from `u32`, the value of a bit pattern computed from an `f32` value converted to `u32` and shifted, powers by a constant as a fixed tree of `*`, and the choice of one of two values on the comparison `<` of two values (IEEE 754 compareQuietLess, so false on a NaN and on two zeros), from which `min`, `max` and a clamp are defined, with binary32 semantics; which further functions, such as `exp` or `sin`, belong in the IR and how, is decided in [docs/transcendentals.md](docs/transcendentals.md), and `exp` is a program of these operations, `Evidentc/Ir/Exp.lean`) and lowerings to both ASTs, proven for every checked program (`Evidentc/Ir.lean`, `Evidentc/Ir/`). `u64` values are written as pairs of `u32` words, with pair expressions for xor, wrapping `+` and `*`, shifts by constants and the halves, each proven to compute the `BitVec 64` operation, so that the same lowerings and their proofs cover them (`Evidentc/Ir/U64.lean`). Declared success and failure outcomes of a function (the input space, the failures in order of precedence, the success relation), with a Boolean check proven to imply them and the notation `declare_outcomes`, are in `Evidentc/Outcomes.lean` and `Evidentc/Outcomes/Dsl.lean`. Programs with calls of assumed target operations (a call is a declaration whose result is any value a contract allows, independently per call), their check, their Rust and WGSL printing and their lowerings, proven relative to every contract, are in `Evidentc/Assumed.lean` and `Evidentc/Assumed/`. Indexed programs with `f32` and `u32` scalar parameters bound once per run, their Rust and WGSL functions with the parameters after the arrays and their lowerings, proven for every checked program, are in `Evidentc/Ir/Params.lean` and `Evidentc/Ir/Params/`. Other lowerings from a model to a target stay in the experiment that defines the model. It depends on Lean core and evident only, not on mathlib. |
| `std/` | evident, the Lean library that model authors import: the contract language (what requires and ensures mean, the predicates a contract can name, the soundness statement), and the assurance model (claim statuses and their partial order, how a conclusion's status and assumptions follow from its premises, a conclusion's independent supports (a proof under assumptions, a test on a range), and the check of claims against a requirement profile, proven sound, complete and monotone), and number formats: a finite model of IEEE 754 binary32 on bit patterns with round-to-nearest-even (`Evident/Numerics/Binary32.lean`). It depends on Lean core only and not on the generator; how each predicate is represented in Rust and WGSL is defined in `Evidentc/ContractTarget.lean`. Licensed under `MIT OR Apache-2.0`, separately from the rest of the repository. |
| `tests/generation/` | The downstream generation suite: a small reference consumer, kept as a test. It requires evidentc and evident by path, defines one reference model (the xorshift32 step) as a consumer would, and fixtures of compiler constructs stated in the shared IR (an array return value and a whole-array store through a pointer, `array_state`; nine parameters and a division and remainder by a guarded divisor, `guarded_div`), and generates their Rust and WESL into `expected/`, a crate that is not published. CI fails when the regenerated output differs from `expected/`, and runs the printer round trip, the WESL link, the generated tests with each Cargo feature, their teeth and mutation testing on it (`tests/generation/check.sh`). This repository distributes no generated crate: downstream projects generate their own code from the models and run the same checks on it. |
| `experiments/` | Experiments that use the shared library. Each one tests one part of the pipeline and has its own model, claims and reproduction steps. |
| `experiments/binary32-real/` | Binary32Real, the Lean package for f32 error bounds, which depends on mathlib and on evidentc (evidentc and evident do not depend on mathlib): the shared library's binary32 read over ℝ, the standard model of rounding for `+`, `-`, `*`, `/` and decimal literals (relative error `u = 2^-24` on normal results, the top binade included, and an absolute term of at most `2^-150` on subnormal results) and for square root (relative error `u` on every positive finite input), the real values of exact operations, truncation, conversion to `u32` and bit cast, the error bound of the IR's `exp` against mathlib's `Real.exp` (`6·u` relative on `|x| ≤ 87`, `Binary32Real.exp_f32_error`), the composition of per-operation error bounds through products and quotients (`Binary32Real.Expr.allowed_rel`), and the discharge of its range side condition from intervals for positive inputs (`Binary32Real.Expr.SafeOn`). Models that need a proven f32 error bound require it as a Lake path dependency, as `experiments/derive-rayleigh` does; its README lists what is out of scope. |
| `experiments/contract-vacuity/` | Vacuity of contracts: a Lean package that depends on evident only (Lean core only). Non-vacuity witnesses, intended-domain coverage (proven or sampled) and human review of adequacy, kept as separate statuses; the proof that no contract of evident's vocabulary is vacuous; a strict policy with explicit required-claim sets beside evident's unchanged check, proven to accept only what the default accepts; negative controls (unsatisfiable preconditions, trivial and weakened postconditions, the empty profile) and mutants. |
| `scripts/` | Scripts shared by the experiments. `check-generated.sh` builds emitted Rust with rustc (unoptimised, with `-C overflow-checks=on` passed explicitly) and validates emitted WGSL with naga, with the same flags for every experiment, and its `harness` mode builds a harness linked to that Rust with optimisation and overflow checking as independent settings: by default `-O` with `-C overflow-checks=on` for verification, and with `--overflow-checks off` the normal release build that a benchmark measures; `--opt` chooses `-O`, `-C opt-level=0` or `-C opt-level=3` (the same level as `-O` on rustc 1.97, named explicitly) without changing the overflow checks; its self-test checks that it rejects a `u32` shift by 32 and a `%` by the constant 0 in both languages, rejects Rust that draws `unused_mut`, `unused_assignments`, `unused_variables` or `unused_comparisons` under `-D warnings`, rejects integer literals without the `u32` suffix that the Rust printer writes (an out-of-range literal inferred as `i32`, a method call on a binding of unknown integer type), rejects WGSL that declares a name twice in one scope, requires that a library it builds, linked to a harness built with `-O` as the experiments link theirs, panics in a non-generic function without `#[inline]` (the form the Rust printer writes) on a `u32` `+` that overflows and on a `u32` shift by 32 (and not with `wrapping_add` and a shift masked with `& 31u32`), requires that the same defects panic in a plain, an `#[inline]` and a generic function under a harness built by the `harness` mode with its defaults and with `--opt 3` (checked on rustc 1.97.0), and that the correct functions return the same values with overflow checks off, and fails when rustc or naga is missing; it refuses an empty, root or current output directory. `cost-check.py` compares an experiment's committed static cost (`cost*.json`) with what its generator produces and with the member `cost` of its manifest, after a negative control with one count changed. `rewrites-check.py` compares the rewrites that a manifest records (member `rewrites`, written by generators that lower after the rewrites of `Evidentc/Ir/Rewrite.lean`, `Evidentc/Ir/F32Rewrite.lean` or `Evidentc/Ir/IndexedRewrite.lean`) with the declarations that they add to the emitted Rust and WGSL, and, when they match, runs a negative control with one more shared subexpression recorded for each function. `wgsl-predeclared-naga.py` runs naga on small shaders in the printed forms with each predeclared WGSL name as a parameter or declaration, and `wgsl-predeclared-naga.txt` is its recorded result. `identifier-check.py` runs naga and rustc with each keyword and reserved word of WGSL and Rust, and a sample of accepted names, as the name of a parameter, and `identifier-check.txt` is its recorded result. `check-axioms.py` checks the axiom reports that Lean prints for the `#print axioms` lines of an experiment's `Axioms.lean`, for every `check.sh`: each theorem may depend only on the allowed axioms (by default `propext`, `Classical.choice` and `Quot.sound`; `Lean.ofReduceBool` only for the theorems named with `--native`), never on `sorryAx`, the number of reports must be the expected one, and output that is not a report is a failure; it reads reports that Lean breaks over several lines, and its self-test, which `governance/check.sh` runs, holds such reports from Lean 4.19.0 and the negative controls. |
| `docs/transcendentals.md` | Which functions beyond `+`, `-`, `*`, `/` (square root, `exp`, `pow`, `sin`, `cos`, `asin`) and which number formats (`f64`) belong in the IR, from what the Rust and WGSL specifications promise for each |
| `docs/division-by-constant.md` | Division by a literal constant as multiplication by its reciprocal: the exact case (a power of two) and the rewrite that changes the rounding, with its proven change of the error, and what the WGSL specification promises for each form |
| `docs/horner-form.md` | Polynomials in Horner's form: the exact rewrite of `u32` polynomials, when lowering applies it, and why `f32` polynomials are not rewritten (an error model that composes additions is needed) |
| `docs/bit-operations.md` | Which bit operations belong in the `u32` IR (and, or, complement, population count, count of trailing zeros), from what the Rust and WGSL specifications promise for each |
| `docs/placement-policy.md` | Where a result of an experiment may go (Evidentc, evident, shared mathematics, a model kernel, test infrastructure, an external integration, or retained where it is), what each destination requires, how evidence and claim statuses meet a requirement, and who decides a placement |
| `docs/backend-lifecycle-policy.md` | When a target backend is admitted, supported, certified for production, revalidated, narrowed, deprecated or retired, fragment by fragment, and who decides each step; separate from where code is placed |
| `docs/backends/` | Revision-pinned admission records of the existing backends (a backend record and one record per fragment), in the format the backend lifecycle policy defines |
| `governance/` | The placement policy as Lean types and data, with the theorem that the policy is well formed. It depends on Lean core and evident only, and nothing depends on it. `governance/check.sh`, which CI runs on every event, builds it, checks its tables against the document, replays the hand assessments and runs the collector of placement facts with its negative controls |
| `docs/assets/` | Images used in this README |

Progress and open questions are tracked in the issue tracker, not in this file.

## Verifying artifacts 🔏

This repository no longer distributes generated crates, and no workflow attests artifacts. Until the crate `evident-kernels` was retired, the `provenance` workflow signed [SLSA build provenance](https://slsa.dev/spec/v1.0/provenance) with GitHub artifact attestations for its `.crate` file, WESL modules and manifests on every push to `main` that changed `crates/`; its last run attested the files of commit `28b8eda450f64ab20e924c4758b56a684e77de7e`, which are unchanged up to the commit before the retirement. Those attestations stay in this repository, so a file taken from such a commit can still be checked:

```sh
git show 28b8eda450f64ab20e924c4758b56a684e77de7e:crates/evident-kernels/src/shaders/random/xorshift32.wesl > xorshift32.wesl
gh attestation verify xorshift32.wesl \
  --repo kamiazya/takakazu \
  --signer-workflow kamiazya/takakazu/.github/workflows/provenance.yml
```

## Contributing

At this stage the project does not accept external pull requests. Issues that report problems or ask questions are welcome.

How to set up a clone, check a change and submit it is described in [CONTRIBUTING.md](CONTRIBUTING.md).

## Warranty

takakazu is provided without warranty, as stated in sections 15 and 16 of the AGPL. The claims that takakazu reports are records of evidence, not warranties. This covers claims marked proven, tested, assumed, unknown or refuted, and any manifest it writes. A claim marked proven can still be wrong, for example because of a bug in takakazu or a mismatch in its assumptions.

## License

takakazu itself is licensed under [AGPL-3.0-only](LICENSE), with the [takakazu Output Exception](OUTPUT-EXCEPTION.md):

- You may use, copy, modify and distribute the code that takakazu generates, and offer it over a network, under terms of your choice. This includes the fixed text and templates that takakazu copies into it, and any runtime library marked as covered by the exception when it is included in or linked with the generated code. The runtime library on its own stays under the AGPL with the exception. If you ship generated code that contains modified takakazu code, you must share the source of those changes. This covers a modified runtime library, and templates or fixed text that you changed in the generator and that end up in the output. Your own code stays under your terms, and changes to the generator that are not copied into the output need not be shared. The one exception is building another code generator that copies those templates into its own output.
- The parts of the output that come from your input are yours.
- The output comes with no warranty. The claims that takakazu reports are evidence records, not guarantees.

The model-facing standard library in `std/` (evident) is licensed separately, under `MIT OR Apache-2.0`, by its own license files and SPDX headers, so that models which import it are not bound by the AGPL. See [std/README.md](std/README.md).
