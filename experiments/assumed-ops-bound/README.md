# assumed-ops-bound

The bound layer of [`experiments/assumed-ops`](../assumed-ops/): the stated bounds of `exp` as
predicates over `BitVec 32` against `Real.exp` of mathlib, and the error bound of that
experiment's Beer–Lambert channel under each. The question, the hypotheses (H3 and H4 here),
the claims and the results are those of assumed-ops; its README and pre-registration describe
them. This package holds only the proofs that need mathlib.

The work was done in `experiments/assumed-ops` and then split (2026-12-07): the module
`AssumedOps.Bound` moved here unchanged as `AssumedOpsBound.Bound`, so that assumed-ops requires
Lean core, evident-std and evidentc only. This package requires assumed-ops, `experiments/binary32-real`
and mathlib by path or by version. The declarations keep the namespace `AssumedOps.Bound`, so
the theorem names that the claims of assumed-ops cite are those before the split.

## Contents

`AssumedOpsBound/Bound.lean`:

- `InDomain`, `expContract c`, `rustExp = expContract 2` and `wgslExp = expContract (2·(3 + 2|x|))`:
  on the domain `D` (finite `x`, `|x| ≤ 87`) a permitted result `z` is finite with
  `|z − e^x| ≤ c(x)·u·e^x`, `u = 2^-24`; outside `D` every result is permitted, and every bound
  below carries the domain hypothesis.
- `exactRat_grid` and `units_grid`, copies of the lemmas of the same names in
  `experiments/exp-f32/ExpF32/SinCosBound.lean`, so that this package does not require exp-f32.

## Claims

The claims are in the manifest of assumed-ops (`lake exe generate manifest` there), which
`experiments/assumed-ops/check.sh` generates and checks; this package has no generator and no
manifest of its own. The theorems below are proven here; `check.sh` builds them and checks the
reports of `Axioms.lean` (8 `#print axioms` lines; `propext`, `Classical.choice` and
`Quot.sound` only, accepted by `scripts/check-axioms.py`).

| Claim of assumed-ops | Status there | Theorems |
|---|---|---|
| `contract_instances` (H3): `rustExp ⊆ wgslExp`; the library's proven `exp` meets `wgslExp` on `D`; `3.0` is not a permitted `exp(1.0)` under either | proven | `AssumedOps.Bound.rustExp_sub_wgslExp`, `AssumedOps.Bound.poly_meets_wgslExp` (from `Binary32Real.exp_f32_error`), `AssumedOps.Bound.three_not_wgslExp`, `AssumedOps.Bound.three_not_rustExp` |
| `channel_bound_under_rust_contract` (H4): for finite `paper, wash ∈ [2^-8, 1]`, finite `v, k ≥ 0`, `v·k ≤ 16`, every result the channel permits under `rustExp` is finite and within `21·u` relative of `paper·wash·e^(−v·k)`, in the IR's semantics | proven | `AssumedOps.Bound.channel_error_rust` (from `AssumedOps.Bound.channel_error`) |
| `channel_bound_under_wgsl_contract` (H4): the same under `wgslExp`, within `89·u`; in the IR's semantics, not in a WGSL implementation's | proven | `AssumedOps.Bound.channel_error_wgsl` (from `AssumedOps.Bound.channel_error`) |
| `exp_polynomial_error_bound`: the library's `exp` program within `6·u` on finite `|x| ≤ 87` | proven | `Binary32Real.exp_f32_error` (in binary32-real; its report is printed here) |

These are theorems about predicates. That Rust's `f32::exp` or a WGSL implementation meets
`rustExp` or `wgslExp` is assumed by assumed-ops (`rust_exp_within_bound`,
`wgsl_exp_within_bound`), and one driver is recorded there as not meeting the WGSL statement
(`lavapipe_exp_within_wgsl_bound`, refuted). `wgslExp` reads a ULP as at most `2^-23·e^x`, so it
is weaker than the WGSL statement.

## Departures

- **Split from assumed-ops after the results (2026-12-07).** The pre-registration of assumed-ops
  put this module in that package. The module's text is unchanged; only its module name and
  package are new. The claims that its theorems prove stay in the manifest of assumed-ops,
  because its derived claim `channel_error_bound_rust` and its control 4 read them.
- **The package build runs without a memory bound.** mathlib's build cannot create its threads
  under 4 GiB of virtual memory, as in assumed-ops before the split; the shared library is still
  built under a bound of 3 GiB of resident memory (`scripts/lean-mem.py`). CI fetches mathlib's
  build cache (`ci.json`, `mathlib-cache`).

## Running

```sh
bash experiments/assumed-ops-bound/check.sh
```
