# runtime-monitor

A property that is not proved for every input can still be checked on the calls that are made. This experiment generates a monitor from a contract: a function that takes the inputs and the output of one call and returns a verdict. It proves that the generated monitor agrees with the modeled predicate on every pair of input and output, defines the four outcomes that an observation can have, separates monitoring (report) from enforcement (replace the result), and records observations bound to the generated code and the platform that ran it. One kernel is emitted as Rust and WESL: alone, with a monitor inline, and with enforcement. The proofs use Lean core, evidentc, `experiments/refined-values`, `experiments/overflow-policy` and `experiments/contract-vacuity` only (no mathlib).

A contract in the sense of Hoare, [An Axiomatic Basis for Computer Programming](https://doi.org/10.1145/363235.363259), is a statement about every execution: if the precondition holds before, the postcondition holds after. A monitor evaluates that implication for one execution. A verdict of `success` is a fact about one call. This experiment never reads a set of such verdicts as the universal statement.

## Design

**Contracts** (`RuntimeMonitor.Contract`). A contract is a formula over named `u32` words, the inputs and outputs of one call; a formula that mentions both is a relation between input and output. Terms are names, literals, and wrapping sums and products (a cheap specification such as `x * 3 + 1`). Atoms are `a ≤ b`, `a = b`, the tolerance `within a b tol` (`|a - b| ≤ tol` on natural numbers, with `tol` written in the atom), a property of one word (`nonzero`, `below n`), and a tolerance between two binary32 values. Formulas are atoms under `and`, `or` and `not`; `imp p q` is a precondition and a postcondition. `Contract.Holds` is the modeled predicate.

**The fragment**. Every atom except the binary32 tolerance has a verdict expression in the `u32` IR of the evidentc library. The binary32 tolerance is in the language, with a meaning (`F32Within`: the exact difference of the represented numbers), and outside the fragment: the generator returns nothing for a contract that uses it.

**Monitors** (`RuntimeMonitor.Monitor`). `monitor? sig c` is a program of the named words `sig` that returns `1` or `0`. `monitored? params out kernel c` is a kernel with the monitor inline, returning `[output, verdict]`. `enforced? params out ok kernel c d` returns `[output, 1]` or `[d, 0]`. Each is returned only if it passes the check of the IR before lowering, so the proved lowerings of the library give the Rust and WGSL functions.

**Outcomes and policies** (`RuntimeMonitor.Outcome`). One call under one contract is `success`, `violation`, `unsupported` or `unchecked`. A policy is data: `off`, `always`, or `every n`. A plan gives a policy to each contract by its identifier; a contract that the plan does not name is `off`.

**Records** (`RuntimeMonitor.Record`). An observation record names the contract, the context (a hash of the generated code, the toolchain, the target), the index of the call, its words and the outcome. `finding` reads the records of one contract in one expected context and returns a refuting record or two counts.

**The kernel** (`RuntimeMonitor.Kernel`). `midpoint(a, b) = (a + b) >> 1` with a wrapping sum, and two contracts over `a`, `b` and the output `y`: `between`, `(a ≤ y ∧ y ≤ b) ∨ (b ≤ y ∧ y ≤ a)`; and `near`, `|a - b| ≤ 32` implies `|y - a| ≤ 16`. The emitted WESL:

```wgsl
fn midpoint(a: u32, b: u32) -> u32 {
    return (a + b) >> 1u;
}

fn monitor_between(a: u32, b: u32, y: u32) -> u32 {
    return select(1u, select(select(1u, 0u, a < y), 0u, select(1u, 0u, y < b) == 0u), select(select(1u, 0u, b < y), 0u, select(1u, 0u, y < a) == 0u) == 0u);
}

fn monitor_near(a: u32, b: u32, y: u32) -> u32 {
    return select(1u, select(1u, 0u, 16u < select((y + (a ^ 4294967295u)) + 1u, (a + (y ^ 4294967295u)) + 1u, y < a)), select(0u, 1u, select(1u, 0u, 32u < select((a + (b ^ 4294967295u)) + 1u, (b + (a ^ 4294967295u)) + 1u, a < b)) == 0u) == 0u);
}

fn midpoint_monitored(a: u32, b: u32) -> array<u32, 2> {
    let y = (a + b) >> 1u;
    return array<u32, 2>(y, select(1u, select(select(1u, 0u, a < y), 0u, select(1u, 0u, y < b) == 0u), select(select(1u, 0u, b < y), 0u, select(1u, 0u, y < a) == 0u) == 0u));
}

fn midpoint_enforced(a: u32, b: u32) -> array<u32, 2> {
    let y = (a + b) >> 1u;
    let ok = select(1u, select(select(1u, 0u, a < y), 0u, select(1u, 0u, y < b) == 0u), select(select(1u, 0u, b < y), 0u, select(1u, 0u, y < a) == 0u) == 0u);
    return array<u32, 2>(select(y, 0u, ok == 0u), ok);
}
```

The IR has no boolean type. `x - y` is `x + ~y + 1`, not the wrapping `-` of the IR, whose check needs a first operand that reads a variable: in a contract the variable may be only in `y`, and the sum can put the operand that reads a variable first. `and`, `or` and `not` are selects on words that are `0` or `1`. The expressions are not minimised.

## What is reused and what is new

Reused through Lake path dependencies:

- from `experiments/refined-values`: the properties of one word `RefinedValues.Pred` (`nonzero`, `below n`) with their meaning `Pred.holds`, as the atom `pred`; the environments of named words `RefinedValues.Env` and `Env.set`, as the domain of `Contract.Holds`; and the model of programs whose checks stop (`RefinedValues.Stmt`, `run`), which is not copied: `check_stops_iff_violation` states that its `check` statement stops exactly where the monitor of the same property reports a violation;
- from `experiments/overflow-policy`: the Rust and WGSL ASTs of a checked program (`rustOf`, `wgslOf`, `rustArrayOf`, `wgslArrayOf`) with the theorems that they return what the program returns, and the words `[v, 1]` and `[0, 0]` of a result that may be rejected (`checkedWords`), as the result of enforcement;
- from `experiments/contract-vacuity`: `ContractVacuity.Spec` and `Spec.Sound`, as the universal statement that a monitor does not establish;
- from the evidentc library: the `u32` IR, its check and its lowerings, `Evidentc.Binary32` for the meaning of the binary32 atom, `Evidentc.Sha256` for the hash of the generated text, and `Evidentc.Cost`.

New here: the formula language over several named words (`Term`, `Atom`, `Contract`); the translation to a verdict expression and its agreement theorem; the programs `monitor?`, `monitored?`, `enforced?`; `Outcome`, `judge`, `Policy`, `Plan`; `Context`, `Observation`, `finding`.

Not used, and why: `Evident.Verification.Contract` is a pair of predicates of one 32-bit state from a vocabulary of one predicate, with no relation between input and output; the erasure of checks of `experiments/refined-values` (`erase`) removes a check under evidence, which is the opposite direction and is not needed here; `Evident.Verification.Assurance` has claims with a status and no record of an observation.

## Agreement

- **A verdict expression exists exactly for the fragment.** `Contract.toExpr?` returns an expression if and only if no atom is the binary32 tolerance (`Contract.toExpr?_isSome`).
- **The monitor agrees with the modeled predicate on every input and output.** For every contract and signature for which a monitor is returned, and every list of arguments of the length of the signature, the monitor returns `1` if the contract holds of the named words and `0` if it does not (`monitor?_eval`). So it returns `1` if and only if the contract holds (`monitor?_success_iff`) and `0` if and only if it does not (`monitor?_violation_iff`). The Rust and WGSL ASTs return the same word (`monitor?_targets`).
- **The tolerance is exact.** `within a b tol` holds if and only if the absolute difference of the two natural numbers is at most `tol` (`Atom.within_iff_natAbs`); nothing wraps in the atom itself. Terms wrap: a contract about `a + b` is about the wrapping sum.

## Outcomes

Each outcome is reported exactly under the stated condition (`observe_success_iff`, `observe_violation_iff`, `observe_unsupported_iff`, `observe_unchecked_iff`; `judge_success_iff` and its siblings state the same for any kind of monitor):

| Outcome | Reported if and only if |
|---|---|
| `success` | a monitor was generated, the policy asked for the call, the arguments are those of the signature, and the contract holds of them |
| `violation` | the same, and the contract does not hold of them |
| `unsupported` | no monitor was generated for the contract |
| `unchecked` | a monitor was generated, and the policy did not ask for the call or the arguments are not those of the signature |

- **The generator refuses and does not weaken.** A contract outside the fragment gets no monitor (`monitor?_none_of_unsupported`), no monitored kernel and no enforced kernel (`monitored?_none_of_unsupported`, `enforced?_none_of_unsupported`). A contract that reads a name outside the signature gets no monitor (`monitor?_none_of_unsupported`), and one that reads a name that is neither the output nor a parameter gets no monitored kernel and no enforced kernel (`monitored?_none_of_outside_name`, `enforced?_none_of_outside_name`). Every call of a stand-alone monitor under a contract of either kind is `unsupported` under every policy (`observe_unsupported`). The binary32 form of `near` is the fixed instance (`nearF32_unsupported`).
- **Refused inside the fragment.** The IR check can reject the expression of a contract of the fragment: `0 ≤ y` gets no monitor, because its comparison `y < 0` is always false and the check rejects such a comparison (`trivial_refused`). That outcome is `unsupported` too. Which contracts are rejected this way is not characterised.
- **Why the binary32 tolerance is outside.** With `x = 1 + 2^-23`, `y = -2^-26` and `tol = x`, the exact difference exceeds the tolerance and the rounded binary32 difference has the bits of `tol` (`naive_f32_check_disagrees`): the check a target would run, `abs(x - y) <= tol`, reports a success that the modeled predicate denies.
- **Not checked is not success.** With the policy off, the outcome is `unchecked` for every contract with a monitor and every arguments (`observe_off`, `judge_off`); on `(1, 3, 2)`, where `between` holds, it is `unchecked` with the policy off and `success` with it on (`off_not_success`).

## Policies

| Policy | What it guarantees | Theorem |
|---|---|---|
| a contract the plan does not name | no call is checked: monitoring is opt-in | `Plan.policy_nil` |
| `off` | no call is checked: the outcome is `unchecked` for a contract with a monitor and `unsupported` for one without | `observe_off`, `observe_unsupported_iff` |
| `always` | for a contract with a monitor, a call with the arguments of the signature is `success` if the contract holds of them and `violation` if not | `observe_success_iff`, `observe_violation_iff` |
| `every n` | the call with index `k` is checked if and only if `n ≠ 0` and `k mod n = 0`; for `n > 0`, at least one of every `n` consecutive calls | `Policy.every_checks_iff`, `Policy.every_window` |

Sampling guarantees nothing about a call that it does not check. Of the four calls `(1, 3)`, `(0xFFFFFFFF, 3)`, `(2, 4)`, `(5, 9)` the second violates `between`; under `every 4` the outcomes are `success`, `unchecked`, `unchecked`, `unchecked` (`sampling_misses`). The index of a call is an argument of the policy: who counts calls is the adapter's business and is not modelled.

## Monitoring is not enforcement

- **Monitoring does not change the result.** For a kernel that is one expression of its parameters, the monitored program returns `[v, verdict]` where `v` is the value of the unmonitored kernel on the same arguments, whether the contract holds or not (`monitored?_eval`; for the kernel here `midpointMonitored_eval` with `midpoint_eval`).
- **Enforcement does.** The enforced program returns `[v, 1]` where the contract holds and `[d, 0]` where it does not (`enforced?_eval`); with `d = 0` these are the words of a rejected result (`enforced?_checkedWords`). On `(0xFFFFFFFF, 3)`, `midpoint` returns `1`, `midpoint_monitored` returns `[1, 0]` and `midpoint_enforced` returns `[0, 0]` (`enforcement_changes_result`).
- **A check that stops is enforcement.** In the model of `experiments/refined-values`, `check p x` stops on a word if and only if the monitor of that property returns `0` on it (`check_stops_iff_violation`). The IR has no statement that stops, so no trap is generated; the second word of the enforced result stands for it.

## Observed successes are not universal correctness

- **The universal statement is success on every input.** A contract with a monitor is sound for a function (`ContractVacuity.Spec.Sound`) if and only if the monitor, switched on, reports `success` on every list of arguments (`sound_iff_all_success`).
- **Successes on some inputs are not that.** `between` succeeds on each of the 16 inputs of `samples` (`samples_all_success`) and is violated on `(0xFFFFFFFF, 3)`, which is not among them (`unsampled_violation`); so `between` is not sound for `midpoint` (`between_not_sound`).
- **What holds of every input is a theorem.** `midpoint` satisfies `between` if and only if `a + b < 2^32` (`midpoint_between_iff`). That is a proof with a condition. The 16 successes are sampled observations. This experiment makes no statistical inference from them.
- **A success may be vacuous.** On `(0, 100, 50)` `near` succeeds because its precondition fails, while its postcondition fails too (`near_vacuous_success`).
- **A finding has no universal form.** `finding` returns a refutation if and only if some record bound to the contract and the context is a violation (`finding_refuted_iff`, `finding_refuted`), and otherwise, with no bound violation, the number of bound successes and the number of bound records that are `unchecked` or `unsupported` (`finding_observed`). The type `Finding` has no constructor for "holds on inputs that were not observed" (claim `finding_has_no_universal_form`, assumed: read from the definition).

## Binding observations to an artifact and a context

The finding of a list of records is the finding of its bound records (`finding_filter_bound`), so a record of another contract, artifact, toolchain or target is not counted, whatever its outcome (`finding_cons_unbound`, `finding_examples`).

On the CPU, `monitor_cpu.rs observe` repeats the runs that the generator lists (`lake exe generate calls`, the inputs of the theorems above) with the compiled functions and writes one record a call. What is verified about the binding, and what is only recorded:

| Field | Status |
|---|---|
| `artifact`, the SHA-256 of the emitted Rust file | verified: `check.sh` compares the hash that the generator states (`Evidentc.Sha256`) with `sha256sum` of the file, and `check_observations.py` recomputes it with `hashlib` and compares it with every record; a record with the hash of a changed file is rejected |
| that the adapter ran code compiled from that file | by construction of `check.sh`, which hashes the file, compiles it and passes the hash; the binary does not hash its own code (claim `context_strings_recorded`, assumed) |
| `toolchain`, `target` | recorded: the version `rustc` reports and what `uname` reports. `check_observations.py` compares them only with the same strings that `check.sh` gathered, and rejects a record with another toolchain or another target |
| `policy`, `call`, the inputs, the output, the outcome | tested: equal to the Lean model's and to an independent computation in Python |

## Overhead

`cost.json` (compared with the generator's by `check.sh`) counts the operations written in each emitted function. For one call:

| Function | Operations |
|---|---|
| `midpoint` | 1 add, 1 shift |
| `monitor_between` | 4 comparisons `<`, 3 comparisons `==`, 7 selects |
| `monitor_near` | 8 adds, 4 xors, 4 comparisons `<`, 2 comparisons `==`, 6 selects |
| `midpoint_monitored` | the kernel's 2, and the 14 of `monitor_between` |
| `midpoint_enforced` | the kernel's 2, and 4 `<`, 4 `==`, 8 selects |

These are counts, not times: no benchmark was run (claim `overhead_time`, unknown). A call that the policy does not check calls `midpoint`, at the kernel's count; the cost of deciding the policy and of writing a record is not counted.

## CPU and GPU

- **CPU.** The Rust functions return the verdict as a value; the adapter turns it into an outcome and a record. Tested with the pinned rustc (below).
- **GPU.** WGSL has no trap, no exception and no IO, so the monitor returns the verdict as a word, and a shader stage would write it to an output next to the result. The emitted WESL is validated by naga. It is not run: no GPU run was made, no stage that writes the verdict to a buffer is generated, and no record of a GPU exists (claim `gpu_values`, unknown). A policy can select the monitored or the unmonitored function for a whole dispatch; sampling inside one dispatch would need a branch, which the IR does not have, so a select would evaluate the monitor on every element.

## Theorems

All in `RuntimeMonitor/`; `lake env lean Axioms.lean` lists 68 names, those of this package and the six theorems of `experiments/overflow-policy` that its proofs rely on, and `check.sh` accepts the 68 reports only if none depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound` (so none on `Lean.ofReduceBool`).

| Theorem | Statement |
|---|---|
| `Atom.within_iff_natAbs`, `Contract.imp_holds` | the tolerance atom is the absolute difference of natural numbers; `imp p q` holds if and only if `p` implies `q` |
| `Contract.toExpr?_isSome`, `Contract.toExpr?_eval` | a verdict expression exists exactly for the fragment; its value is `1` where the contract holds and `0` where it does not, in every IR environment that agrees with the named words |
| `monitor?_eval`, `monitor?_success_iff`, `monitor?_violation_iff`, `monitor?_eval_arity`, `monitor?_targets` | agreement of a generated monitor, in the IR and in the Rust and WGSL ASTs; no value on a list of another length |
| `monitor?_none_of_unsupported`, `monitored?_none_of_unsupported`, `enforced?_none_of_unsupported`, `monitored?_none_of_outside_name`, `enforced?_none_of_outside_name` | no program for a contract outside the fragment, or for one that reads a name it was not given |
| `monitored?_eval`, `enforced?_eval`, `enforced?_checkedWords` | the words of the monitored and of the enforced kernel |
| `judge_success_iff`, `judge_violation_iff`, `judge_unsupported_iff`, `judge_unchecked_iff`, `judge_off`, `Outcome.code_injective` | each outcome exactly, for any kind of monitor; the four codes are distinct |
| `observe_success_iff`, `observe_violation_iff`, `observe_unsupported_iff`, `observe_unchecked_iff`, `observe_off`, `observe_unsupported` | the same for a generated monitor |
| `Policy.every_checks_iff`, `Policy.every_window`, `Plan.policy_nil` | the policies |
| `sound_iff_all_success`, `check_stops_iff_violation` | soundness is success on every input; the check of `experiments/refined-values` stops exactly where the monitor reports a violation |
| `finding_refuted`, `finding_refuted_iff`, `finding_observed`, `finding_filter_bound`, `finding_cons_unbound` | the finding from records |
| `generated`, `midpoint_eval`, `monitorBetween_eval`, `monitorNear_eval`, `midpointMonitored_eval`, `midpointEnforced_eval`, `targets`, `midpoint_targets`, `wgsl_noConstArith` | the programs of the kernel exist; their values on every argument, in the IR and in the Rust and WGSL ASTs; the WGSL ASTs contain no arithmetic on const-expressions |
| `midpoint_between_iff` | the kernel satisfies `between` if and only if `a + b < 2^32` |

## Negative controls

Decided by the kernel (`decide` or `decide +kernel`), each with the values it evaluates:

- `weaker_bound_passes`: on `(0xFFFFFFFF, 3)` with the output `1`, the monitor of `y ≤ max(a, b)` reports `success` and that of `between` `violation`.
- `mutated_tolerance_passes`: on `(100, 100)` with the output `117`, the monitor of `near` with the tolerance `17` reports `success` and that of `near` `violation`.
- `off_not_success`, `sampling_misses`, `enforcement_changes_result`, `unsampled_violation`, `near_vacuous_success`, `nearF32_unsupported`, `trivial_refused`, `naive_f32_check_disagrees`, `finding_examples`: the values given above.

`check.sh` adds controls on the tests, each of which must fail at the planted place:

- five vectors with a wrong result (the weaker bound's verdict on `(0xFFFFFFFF, 3, 1)`, the mutated tolerance's verdict on `(100, 100, 117)`, a verdict `1` of the inline monitor on `(0xFFFFFFFF, 3)`, an enforced result that keeps the kernel's value there, and a midpoint without the wrap) must each fail `check_vectors.py` with exactly one mismatch, at the added line;
- nine records (a `success` for a call that the policy `off` did not check, a `success` for the violating call, a `success` for the unsupported contract, a `violation` where the contract holds, a record with the hash of a changed artifact, one with the toolchain `rustc-0.0.0`, one with the target `none-None`, one whose call number is `1` at the start of its run, and one with the output `3` for `(1, 3)`, whose midpoint is `2`) must each fail `check_observations.py` with exactly one mismatch, at the added line and for the planted reason;
- five mutated copies of the emitted Rust (`monitor_between` without the lower bound of its first clause, `monitor_near` with the tolerance `17`, `monitor_near` with the precondition bound `33`, `midpoint_monitored` without the shift, `midpoint_enforced` with the default `1`) must each fail `monitor_cpu.rs` on the vectors of the changed function only;
- the committed cost with one count changed must fail the cost check, and the manifest with one count changed must fail the verification of the tested claims.

No mutant of the emitted Rust is claimed to be undetectable, and no mutant other than these five was run. The adapter `monitor_cpu.rs` was not mutated. Three mutants of it are predicted to survive every check here; these are predictions from reading the code and the runs, not runs: removing `every != 0 &&` from `checks` (no run has the policy `every:0`; with it the mutant would divide by zero); changing the branch of `observe_call` that makes a call of `near` that was not checked `unchecked` (no run has `near` under `off` or under sampling); and changing the `_ =>` branch of `verdict` (the generated monitors return only `0` or `1`, by `monitor?_eval`, so no run reaches it).

## Claims

`lake exe generate manifest` lists every claim with its status, evidence and scope.

| Status | Claims |
|---|---|
| proven | `contract_fragment`, `monitor_agreement_rust`, `monitor_agreement_wesl`, `outcomes_defined`, `unsupported_refused`, `unchecked_not_success`, `policies`, `monitoring_not_enforcement`, `no_universal_claim`, `kernel_programs_rust`, `kernel_programs_wesl`, `records_bound`, `negative_controls_model` |
| tested | `programs_match_model` (the compiled Lean against the model), `reference_matches_python` (the vectors against Python's `int`), `rust_output_parses`, `wesl_output_validates`, `artifact_hash_matches_rust`, `artifact_hash_matches_wesl`, `cpu_matches_vectors`, `cpu_mutants`, `observations_recorded` |
| assumed | `finding_has_no_universal_form` and `context_strings_recorded` (read from the definitions and from `check.sh`, not theorems), `lean_runtime_assumed`, `rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl` |
| unknown | `gpu_values`, `overhead_time`, `f32_monitor`, `not_covered` |

The vectors are: for `midpoint`, `midpoint_monitored` and `midpoint_enforced`, every pair of the 14 edge values `0`, `1`, `2`, `3`, `16`, `17`, `32`, `33`, `100`, `117`, `2^31 - 1`, `2^31`, `2^32 - 2` and `2^32 - 1`, then 300 pseudo-random pairs; for the two monitors, every triple of the edge values, then 600 pseudo-random triples. A test over these inputs says nothing about other inputs; the theorems do.

## Assumptions on the platform

- **Lean.** The theorems are about the definitions as the Lean kernel reads them. The vectors, the calls and the hashes come from the definitions compiled by Lean to native code (`lean_runtime_assumed`); Python and `sha256sum` check its output.
- **Rust and WGSL.** That the evaluators of the Rust and WGSL ASTs agree with rustc and with the WGSL specification on the emitted subset, and that the printers print those ASTs, is assumed (`rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl`).
- **Python.** `check_vectors.py` and `check_observations.py` trust Python's `int` and `hashlib`.
- **SHA-256.** Equal hashes are read as equal texts; a collision is not ruled out.

## Not proven

- **The contract language is home-made.** `Term`, `Atom`, `Contract` and `Holds` are written in this package. Pinned down: the tolerance atom is the absolute difference (`Atom.within_iff_natAbs`), `imp` is implication (`Contract.imp_holds`), and the two contracts of the kernel are the plain statements `Between` and `Near` (`monitorBetween_eval`, `monitorNear_eval`). The language has no subtraction, division or shift, no signed or fixed-point values with a scale, no quantifier over an array and no state across calls. A term wraps, so a contract about `a + b` is about the wrapping sum.
- **The binary32 tolerance has no monitor.** Its meaning is defined and decidable in Lean; no code is generated for it, and nothing here shows that none could be (claim `f32_monitor`).
- **Which contracts of the fragment are refused is not characterised.** The IR check rejects some expressions (`trivial_refused` is one instance). A refused contract is `unsupported`, never weakened; no theorem says which contracts those are.
- **The inline monitor covers a kernel of one expression.** `monitored?_eval` and `enforced?_eval` are about a kernel that is one expression of its parameters with one output. Kernels with statements, loops, arrays or several outputs are not covered.
- **`Outcome`, `Policy` and `finding` are home-made models.** Their theorems state each outcome and each finding exactly; that an adapter implements them is tested for the CPU adapter on 33 calls, and not proven. `check_observations.py` groups records by run; `finding` takes a list. The two are not proven equal.
- **The core is not free of the IR in its import closure.** `check.sh` examines direct imports only. `Outcome.lean` imports nothing and `Record.lean` imports `Outcome.lean` only, so those two depend on Lean core alone. `Contract.lean` imports `RefinedValues.Erase`, which reaches `Conversions` and through it `OverflowPolicy.Policy` and the IR of the evidentc library; no definition of `Contract.lean` uses the IR, and no check establishes that.
- **The context is recorded, not attested.** See the table above. Nothing ties a record to the binary that produced it beyond the script that ran both.
- **No trap.** Enforcement by a panic or a trap on a target is not generated or modelled for the IR; in the reused model of `experiments/refined-values` a check stops.
- **No time, no resource bound.** The overhead is a static count. The monitor has no loop and no allocation; nothing bounds the number of records an adapter writes, and exhaustion of memory or storage by records is not treated.
- **No statistics.** Nothing is inferred about inputs that were not run: no confidence, no coverage of a domain, no sampling distribution.
- **The records are not evidence in the assurance policy.** No claim of `Evident.Verification.Assurance` is derived from a finding.
- **Values on a GPU.** No GPU run was made.

## Searched before writing

- evident-std: `Evident.Verification.Contract` (a pair of predicates of one state, vocabulary `nonzero`), `Contract.Sound`; `Evident.Verification.Assurance` (claims, status, profiles). No relation between input and output, no outcome of an observation, no record.
- The shared evidentc library: `Evidentc.Ir` has expressions, statements, the check and the lowerings (reused; its wrapping `-` is not used, see above), and no formula and no statement that stops; `Evidentc.ContractTarget` maps the predicate `nonzero` to a Rust type; `Evidentc.Sha256`, `Evidentc.Fingerprint` (hashes of layers of a generator; `Sha256.hex` is reused); `Evidentc.Binary32` has `isFinite`, `signedUnits` and `sub` (reused); its comparison `lt` of two values (IEEE 754 compareQuietLess) was added later and does not compare an exact difference with a tolerance.
- The other experiments: `refined-values` (`Pred`, `Env`, `Stmt`, `run`, `Refined.check`: reused as above); `overflow-policy` (`checkedWords` and the lowering theorems: reused); `contract-vacuity` (`Spec`, `Spec.Sound`: reused; its certificates are about vacuity of a specification, not about observed calls); `runtime-interval` computes enclosures at run time (its package requires mathlib) and has no contract language; `bounded-u32` has a `[value, accepted]` result for one operation. No experiment has a formula language over named words, an outcome type, a policy, or an observation record.

## Running

```
bash experiments/runtime-monitor/check.sh
```

`check.sh` builds evident-std, evidentc and this package (no mathlib, every Lean process under a bound of 3 GiB of resident memory, `scripts/lean-mem.py`), prints the axioms, generates `out/` (Rust, WESL, vectors, contracts, calls, hashes, manifest, cost), compares the hashes with `sha256sum` and the vectors with Python, checks the emitted files with rustc and naga, runs `monitor_cpu.rs` on the vectors and on the calls, checks the records with `check_observations.py`, runs the planted controls and the mutants, and verifies the tested claims. It needs the pinned rustc (`RUSTUP_TOOLCHAIN=1.97.1`), naga-cli 30.0.2, python3 and sha256sum. `out/` and `.lake/` are build output and are not committed.
