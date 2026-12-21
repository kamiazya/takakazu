# From a mathematical model to a generated library

This document defines the intended division of responsibilities. A model describes what a result means. A request states what an acceptable implementation must deliver and how to choose among acceptable plans. The compiler records what it chose and the evidence for that choice. A downstream project owns the generated files and releases.

## A running example

Suppose a function returns a value in (0, 1]. The caller wants a binary32 result within four representable steps of a specified rounded reference, then the lowest latency on a particular device. These are separate decisions.

1. Define the domain, reference rounding and distance. A distance between ordered positive finite bit patterns needs a justification for that domain. It gives no rule for NaNs or signed zero.
2. Check the error limit at the requested assurance level. A bound of four is sufficient even if the actual maximum is smaller. A sampled maximum alone cannot establish a universal bound.
3. Among eligible plans compare latency under the requested measurement conditions. An operation count can guide search. It cannot establish which plan has the lowest measured latency.
4. If the device is unavailable, use an alternative only if the request explicitly permits it. Explain which condition failed and which alternative was used.

Encoding the distance in natural numbers does not supply floating-point operations to a backend. Keep the mathematical question, the available code path and the quality of the evidence separate in diagnostics.

## Boundaries

| Owner | Responsibility | Output |
| --- | --- | --- |
| Model author | Define values, relations, domains and observable results in Lean | Model and contract |
| Evident | Express the meaning of realizations, accuracy, quality and assurance | Conditions a realization must satisfy |
| Evidentc | Discover candidates, evaluate plans, check proposed results and lower supported computations | Checked plan, target code and decision record |
| Downstream project | Choose exports, constraints and hand-written integration, pin inputs and manage releases | Library and its public API |

Lean types can describe values independently of the available machine representations. Generation requires a supported interpretation, a calling convention and a lowering that preserves the realization on its domain. This principle does not authorize compiling or running arbitrary Lean programs. The [security model](security-model.md) governs inputs and execution.

## Find and check a plan

A request distinguishes mandatory conditions from ranking objectives. The same metric can serve either purpose. A maximum error can exclude candidates while a latency objective ranks the survivors. Require evidence for each mandatory condition at the point where it can be checked. A later stage must preserve that condition or recheck it.

- Discover standard and user-defined realizations through the same contracts. Allow the caller to restrict candidates and pin the candidate set, dependency versions and decision for replay.
- Consider representation, implementation, execution site and feasible lowering together. Check target capabilities and permitted dependencies, including whether the caller allows a runtime or third-party libraries.
- Let the caller bound search time, memory and trials. Record budget exhaustion separately from exhaustive failure. Reuse a result only while its inputs, scope, assumptions and supporting evidence remain valid.
- Accept proposals from interchangeable search procedures, including external solvers. Check every proposal that will be used. If optimality is required, check a separate justification with an explicit comparison domain. Finding the best candidate visited does not establish global optimality.
- On failure, report unmet conditions and possible alternatives. A suggestion cannot change the request. Automatic retries may use only authorized alternatives, with their order and effective conditions recorded.

### One assurance policy

Carry mandatory obligations and permitted assumptions through candidate evaluation, selection, plan checking and generation. Include both the candidate's own requirements and the caller's additional ones. Default to allowing no assumptions. A profile used for ranking must never drop a mandatory obligation.

Match evidence to the claim, subject, input domain and environment. Preserve applicable counterevidence. Distinguish proof, tests, assumptions, unknowns and refutations. Keep estimates separate from measured values and proved bounds. Report both the allowed assumptions and those actually used. A check of a plan covers the stated obligations only. Lowering, printing, toolchains and execution each need their own evidence.

## Preserve meaning across representations

Choose the representation from the contract unless the caller specifies one. An exact rational result, for example, may require two output words even if a rounded scalar would meet a separate error tolerance. The public type, mathematical value, machine encoding and calling convention each have a distinct role.

Use staged, extensible representations with explicit contracts at their boundaries. Preserve a reduction or state transition until a plan can choose a suitable implementation. Share only the stages justified by concrete paths. Targets retain their own legality checks and proof obligations under the [backend lifecycle](backend-lifecycle-policy.md).

Model state as explicit inputs and outputs. Histories and streams can build on transitions. When optimizing a function, subgraph or library, account for transfers, synchronization, allocation and reuse. Reusing buffers or results must preserve observable state and dependencies. An output language does not determine an execution site. A Rust host can dispatch device work.

Bind the choice at generation, build or runtime as requested. For adaptive dispatch, validate every eligible path and its guard. Changing input size or observed performance can change the ranking only among paths valid in that context.

## Assemble and check the library

Start from logical exports and shared computations. A target projection assigns names, roles and contract enforcement to outputs. Resolve layout defaults and explicit overrides independently of execution placement. Derive internal visibility from dependencies and the items that survive lowering. Check name collisions within the relevant output namespace.

Allow generated and hand-written interfaces to coexist. Callers may constrain public names, types, visibility and error representation. Downstream projects manage historical API compatibility and migrations. A request may still require bitwise agreement with a reference computation.

Compare the intended export-to-file mapping with independently observed output items. A file list alone misses a misplaced item when both files still exist. For example, moving one of two functions from a shared module into a sibling module changes the API even when no path changes. Record unavailable observations as unknown. A successful layout check alone cannot establish that a guard runs before the operation it protects.

## Related contracts

See the [project overview](../README.md), [placement policy](placement-policy.md) and [security model](security-model.md). Changes to these responsibilities follow the applicable placement and review procedures.
