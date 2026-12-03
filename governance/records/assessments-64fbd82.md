# Two assessments by hand at 64fbd82

Two results were assessed by hand against version 0 of the placement policy, to find what
the criteria leave unclear before an evaluator is written. An agent wrote them, so every
judged requirement is a gap until a maintainer attests it; the evidence an agent can cite
is listed for the reviewer.

## binary32-real/rounding → shared-math

The unit: `Binary32Real.Basic`, `Full`, `Sqrt`, `Convert`, `Expr`, `Interval`, `Ir` and
`Recip`: the standard model of rounding for binary32 over ℝ and its composition over
expressions. `Exp` and the examples are other units.

| Criterion | Kind | State | Evidence or gap |
|---|---|---|---|
| `common.mission` | judged | gap (unknown) | reusable laws with mathlib; three models require it |
| `common.responsibility` | judged | gap (unknown) | one responsibility: binary32 read over ℝ |
| `common.semantic-assurance` | assurance | supported | the theorems build under `check.sh`; see unclear point 2 |
| `common.generality` | judged | gap (unknown) | not tied to one model: `derive-rayleigh`, `exp-f32`, `vector-length` use it |
| `common.composition` | judged | gap (unknown) | no parallel copy found in the repository |
| `common.prior-work` | judged | gap (unknown) | the README records the search of mathlib, Lean core and Batteries |
| `common.boundaries` | judged | gap (unknown) | the README's Scope section |
| `common.reproducible` | observed | supported | `check (binary32-real)` succeeded on `64fbd82` |
| `common.ownership` | judged | gap (unknown) | no maintainer has accepted it |
| `math.dependency-closure` | computed | **refuted** | requires `evidentc` as well as mathlib |

Outcome: refuted, on the dependency closure. It is a fact of the repository, not a flaw of
the result: the unit reads `Evidentc.Binary32`, the bit-level definitions.

## prefix-xor/reference → shared-math

The unit: `PrefixXor.Reference`: `prefixXor` and `parity` on `BitVec n` and the
composition law `prefixXor_append`, which `block-scan` uses. The generated scan
(`PrefixXor.Model`) is another unit, for model-kernel.

| Criterion | Kind | State | Evidence or gap |
|---|---|---|---|
| `common.semantic-assurance` | assurance | supported | the theorems build under `check.sh` |
| `common.reproducible` | observed | supported | `check (prefix-xor)` succeeded on `64fbd82` |
| `common.generality` | judged | gap (unknown) | used by `block-scan`, on any width `n` |
| `math.dependency-closure` | computed | **refuted** | the package `prefix-xor` requires `evidentc` (its `lakefile.toml`); `PrefixXor/Reference.lean` itself has no `import`, so its source imports are Lean core only |
| the other judged criteria | judged | gap (unknown) | as above: no attestation |

Outcome: refuted, on the dependency closure, which the policy computes over the Lake
requirements as well as the source imports. The unit itself reads nothing outside Lean
core; it is the package around it that requires evidentc, for the generated scan. See
unclear point 3.

## Unclear criteria

1. **The closure of shared-math.** "Lean core and mathlib only" excludes a result that
   reads evidentc-core's definitions, as `binary32-real` does. Either the closure should
   allow evidentc-core (it is below shared-math, and evidentc-core never depends on
   mathlib, so no cycle arises), or such a result must be split. The policy has to say
   which.
2. **Whose claim an assumption is.** `sqrt_rel` is proven about `Evidentc.Binary32.sqrt`;
   that this function gives IEEE 754's bits is tested in evidentc, not proven. The
   assurance criterion does not say whether a claim the unit relies on, made by its
   dependency, counts toward the unit's assurance.
3. **A destination for small lemmas without mathlib.** `prefix-xor/reference` would meet
   shared-math's closure if it were split into a package of its own, because its source
   imports are Lean core only, a subset of "Lean core and mathlib". But shared-math is
   described as the place for results that use mathlib. Whether a reusable lemma about
   `BitVec` belongs in shared-math, in evidentc-core next to `BitVec` lowerings, or stays
   with its model is not decided by the criteria. Nor is whether a unit's closure may be
   computed apart from the package that holds it, which decides the outcome above.
4. **What an agent can supply for a judged requirement.** The model treats an agent's
   assertion as unverified. The policy should say whether an agent's cited evidence (a
   README section, a search record) shortens the maintainer's review, for example as a
   checklist the maintainer attests, or carries no weight at all.
5. **Units.** The policy assesses a unit, but nothing yet declares the units of an
   experiment; both assessments above had to choose module boundaries by hand.
