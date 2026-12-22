# From a mathematical model to a generated library

This document states the long-term division of responsibilities. A model describes what a result means. A request states what an acceptable implementation must deliver and how to choose among acceptable plans. The compiler is to record what it chose and the evidence for that choice. A downstream project owns the generated files and releases.

**Status.** This is a target design, not a list of implemented features. It grants no placement, backend stage, trust boundary or public API change; those follow the [placement policy](placement-policy.md), the [backend lifecycle](backend-lifecycle-policy.md) and the [security model](security-model.md). Progress is tracked in issues, not here. Today selection (`selectWith` in `Evidentc.Realization.Select`), the plan check (`Plan.check`) and the Rust and WGSL printers for the `u32` and `f32` IR exist. No product entry connects selection to a plan ([Selection and plan need different claim sets](https://github.com/kamiazya/takakazu/issues/843)). Lowering on the plan path goes only through the `u32` frontend: 32-bit argument words and one returned word (`Code` is a `u32` function), so the `f32` printers are not reachable from a plan. `Plan.check` does not return the assumptions it adopted ([A selection that allows assumptions can choose a plan that `Plan.check` refuses](https://github.com/kamiazya/takakazu/issues/849)). There is no plan search, automatic discovery, budget, dynamic selection or requirement on allowed dependencies. `Evidentc.GenerationRequest` checks a request and generates nothing.

Only what the paragraph above names as existing, and what is stated elsewhere as existing or as true today, is implemented. Every other rule and step in this guide is design intent, whether or not it is marked. Items marked *(target)* are those most easily mistaken for current behaviour.

**First scope.** The first optimization scope is a single function. The first selection time is code generation. Arbitrary side effects are out of scope. Complete coverage of a mathematics library is not a goal, and no universal IR shared by all targets is required.

## A running example

Suppose a function returns a value in (0, 1]. The caller wants a binary32 result within four representable steps of a specified rounded reference, then the lowest latency on a particular device. These are separate decisions.

1. Define the domain, reference rounding and distance. The existing `boundedUlps` relation accepts no NaN pair and treats infinities as ordinary points. A requirement that needs a finite result states finiteness separately.
2. Check the error limit at the requested assurance level. A bound of four is sufficient even if the actual maximum is smaller. A sampled maximum alone cannot establish a universal bound.
3. Among eligible plans compare latency under the requested measurement conditions. An operation count can guide search. It cannot establish which plan has the lowest measured latency.
4. If the device is unavailable, use an alternative only if the request explicitly permits it. An alternative is another plan, checked and legalized for its own target. A program is never lowered under another target's rules. Explain which condition failed and which alternative was used.

*(target)* Report where a request stopped: its statement, encoding, lowering, output or evidence.

## Boundaries

| Owner | Responsibility | Intended output |
| --- | --- | --- |
| Model author | Define values, relations, domains and observable results in Lean | Model and contract |
| Evident | Reusable mathematical definitions, executable algorithms, contracts and assurance with their proofs, including the meaning of realizations, accuracy and quality | Conditions a realization must satisfy |
| Evidentc | Compilation semantics, IR, checked transformations, target lowering and code generation, and the selection, plan check and decision record built on them | Checked plan, target code as text (the caller's generator writes the files) and decision record |
| Downstream project | Choose exports, constraints and hand-written integration, pin inputs and manage releases | Library and its public API |

A model author may contribute models to Evident or keep them downstream. Upstream is responsible for compiler correctness and target conformance ([Adopt a Lean-first Evident / Evidentc architecture](https://github.com/kamiazya/takakazu/issues/604)).

A concept in this guide enters Evident or Evidentc only with a concrete path or consumer that needs it.

Lean types can describe values independently of the available machine representations. Generation requires a supported interpretation, a calling convention and a lowering that preserves the realization on its domain. This principle does not authorize compiling or running arbitrary Lean programs. The [security model](security-model.md) governs inputs and execution.

## Verify against independent meaning

Distinguish the information the compiler derives from the specification that information must meet. A check that reuses the derivation it checks can share its error. So check correspondence against independently defined meaning, requirements and observable results. This applies to selection, planning, lowering, code generation, layout and artifact checks alike.

## Find and check a plan

A request distinguishes mandatory conditions from ranking objectives. The same metric can serve either purpose. A maximum error can exclude candidates while a latency objective ranks the survivors. Require evidence for each mandatory condition at the point where it can be checked. A later stage must preserve that condition or recheck it.

The following are *(target)*:

- Discover standard and user-defined realizations through the same contracts. Allow the caller to restrict candidates and pin the candidate set, dependency versions and decision for replay.
- Representation, implementation, execution site and lowering constrain one another. A plan must satisfy all of them. Check target capabilities and permitted dependencies, including whether the caller allows a runtime or third-party libraries.
- Let the caller bound search time, memory and trials. Record a search that stopped on its budget separately from infeasibility shown over a named candidate domain. Running out of budget never authorizes an alternative or weaker assurance. Reuse a result only while its inputs, scope, assumptions and supporting evidence remain valid.
- Accept proposals from interchangeable search procedures, including external solvers. Running a solver is a dependency under the security model, and its output is untrusted data until checked. Check every proposal that will be used. If optimality is required, check a separate justification with an explicit comparison domain. The best candidate visited is not a global optimum.
- On failure, report unmet conditions and possible alternatives. A suggestion cannot change the request. Automatic retries may use only authorized alternatives, with their order and effective conditions recorded.

### Assurance

The direction is one explicit policy that states which assurance is mandatory and which assumptions each requirement allows. Evaluation, selection, the plan check and generation are to read that same policy. A quality requirement ranks and holds no assurance requirement. A mandatory condition must not be stated only where the plan check does not read it.

Match evidence to the claim, subject, input domain and environment. Preserve applicable counterevidence. Distinguish proof, tests, assumptions, unknowns and refutations. Keep estimates separate from measured values and proved bounds. Report both the allowed assumptions and those actually used *(target)*. A check of a plan covers the stated obligations only. Lowering, printing, toolchains and execution each need their own evidence.

## Preserve meaning across representations

Keep the mathematical value, its numerical realization, the machine representation and the public type distinct. The calling convention relates the last two. Today the caller supplies the convention (`Evidentc.Realization.Convention`). *(target)* By default derive the representation from the contract, and let the caller specify one or register their own. An exact rational result, for example, may require two output words even if a rounded scalar would meet a separate error tolerance.

Use staged, extensible representations with explicit contracts at their boundaries. Preserve a reduction or state transition until a plan can choose a suitable implementation. Share only the stages justified by concrete paths. Targets retain their own legality checks and proof obligations under the [backend lifecycle](backend-lifecycle-policy.md).

Model state as explicit inputs and outputs. Histories and streams can build on transitions. *(target)* Beyond a single function, account for transfers, synchronization, allocation and reuse across a subgraph or library. Reusing buffers or results must preserve observable state and dependencies. An output language does not determine an execution site. A Rust host can dispatch device work.

*(target)* Later steps may bind a choice at build or run time, or by input or measurement, where a request asks for it. Then validate every eligible path and its guard. Changing input size or observed performance can change the ranking only among paths valid in that context.

## Assemble and check the library

Start from logical exports and shared computations. For each target, the request states the emitted names and roles of the outputs, and for each export the glue named to enforce its precondition (`enforcedBy` in `GenerationRequest`). *(target)* Keep logical exports, the execution plan and the layout as separate inputs. A site change must not silently move an item that no input pins. How internal visibility follows from dependencies and the items that survive lowering is an open question (see below). *(target)* Report an unsatisfiable privacy requirement instead of widening access. Check name collisions within the relevant output namespace.

Allow generated and hand-written interfaces to coexist. Callers may constrain public names, types, visibility and error representation. Downstream projects manage historical API compatibility and migrations. A request may require its results to agree with a reference computation, for example bitwise.

*(target)* Compare the intended export-to-file mapping with independently observed output items. A file list alone misses a misplaced item when both files still exist. For example, moving one of two functions from a shared module into a sibling module changes where that function is exported from, although the list of files is the same. Record unavailable observations as unknown. A check of the layout alone, even when it passes, cannot establish that a guard runs before the operation it protects.

## Open questions

These are not settled by this guide.

- Whether a candidate's own requirements, and a caller's assurance profile outside the request, enter selection and reach code ([A selection that allows assumptions can choose a plan that `Plan.check` refuses](https://github.com/kamiazya/takakazu/issues/849); one design in [Design an assurance policy shared by selection, plan and generation](https://github.com/kamiazya/takakazu/pull/856)).
- The default for assumptions. Today `Plan.check` allows none, and an empty selection profile requires nothing. Neither is a decided default ([There is no single assurance policy](https://github.com/kamiazya/takakazu/issues/784)).
- How backend capability assurance levels (`Evidentc.Backend.Capability`) relate to that policy.
- Whether joint search over representation, implementation, site and lowering gives better plans ([Independent realization decisions can conflict](https://github.com/kamiazya/takakazu/issues/317)).
- How a model requests precision and range ([A model cannot request precision and range as capabilities](https://github.com/kamiazya/takakazu/issues/151)).
- Whether exports and layouts stay independent of execution sites, and where a plan must change the exported API ([Investigate whether generated library exports and layouts stay independent of where each computation executes](https://github.com/kamiazya/takakazu/issues/759)).

## Related contracts

See the [project overview](../README.md), the [compiler architecture inventory](compiler-architecture-inventory.md), the [placement policy](placement-policy.md) and the [security model](security-model.md). Changes to these responsibilities follow the applicable placement and review procedures.
