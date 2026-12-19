# Product vision

This document states what takakazu is for, the principles its architecture follows, and how the work is divided between Evident and Evidentc. It is the long-term direction of the product. It does not say which parts exist, and it fixes the scope of no release: what a release supports is decided separately by the maintainer.

takakazu takes a mathematical model, quality requirements and the capabilities that are available, searches for the best way to realize the model that meets the requirements, selects it, and generates code together with the reasons for the choice.

Building a mathematics library of its own is not a goal. Existing mathematics in Lean and mathlib is reused as far as possible.

The IR structure, the optimization methods, the proof methods and the extent of self-application are not decided here. They are research questions, answered by research under [Adopt a Lean-first Evident / Evidentc architecture](https://github.com/kamiazya/takakazu/issues/604).

## Principles

1. **The model is ordinary Lean.** A mathematical model is an ordinary Lean definition wherever that is possible. Its meaning is the logical definition that the Lean kernel handles. No dedicated modelling syntax is required to use a definition as a model.
2. **The user states meaning and requirements.** The algorithm, the number format, where a computation runs and where data is placed are derived from the requirements; deriving all of them is the long-term goal. A user may still fix or constrain any of them explicitly.
3. **Finite meaning is kept.** When the model itself means finite precision or bit operations, that meaning is kept and is not replaced by an idealized one.
4. **Hard constraints and optimization goals are different things.** A hard constraint is met or the request is refused. An optimization goal ranks the candidates that remain. The user sets the priority among goals.
5. **No silent relaxation.** A mandatory requirement is never weakened to make generation succeed. When no candidate meets the requirements, generation is refused, with the reasons and, where possible, the conditions under which it would succeed.
6. **Optimality is relative to what was explored.** "Best" means best among the candidates that were explored. The explored set and the reasons for the selection can be explained.
7. **The realization is named, not inferred.** The final realization is fixed by an explicit, typed plan that names it. It is never decided by implicit type-class search.
8. **Nothing unneeded in the output.** Generated code carries no runtime and no dependency that the requirements do not need. Whether an external dependency is allowed is itself a requirement.
9. **Reference implementation first.** The existing policy that a reference implementation is the centre of what a model means for a target is kept.
10. **Lean is the source of truth.** Models, requirements, realizations and assurance policies live in Lean. Values may be supplied from external configuration or the command line.

## Terms

| Term | Meaning |
| --- | --- |
| model | A Lean definition that states the mathematical meaning of a computation. |
| quality requirement | What a realization of a model must satisfy or should optimize: a subject, metrics, hard constraints, optimization goals with their priority, and references to the guarantees that are required. |
| hard constraint | A condition a realization must meet. A candidate that violates it is excluded. |
| optimization goal | A metric by which the remaining candidates are ranked, in the priority the user gives. |
| capability | Something available for realizing a model: a target feature, an existing library, a hardware feature, or a hand-written implementation. The word is wider here than the per-operation capability record of a backend. |
| realization | One way to compute a model: an implementation with its input domain, its guarantee and where it runs. |
| realization relation | A theorem whose statement names the model and says that a realization computes it, on a stated domain and to a stated guarantee, under readings of the inputs and the result that the use states and the implementer does not choose. It is a different notion from the realization of a type in [type realization](type-realization.md). |
| plan | A typed value that names the model, the requirement and the chosen realization, and records where the computation runs. It names no target package, that is, no generated crate or shader package; the place where a computation runs is not a package. |
| decision time | When a choice is made: at code generation, at build, at initialization or at run time. |

## Models and requirements

A model is written as an ordinary Lean definition. The correspondence between a logical definition and compiled code attached to it (`implemented_by`, `extern`) is never taken for granted: it is an explicit contract, assumption or piece of evidence.

Polymorphic models and models with implicit arguments are within the intended reach of the product.

A realization may use a representation of its own. The boundary between a model and its realizations allows a conversion to the representation each realization needs, and no single intermediate representation is a mandatory path for every realization.

## Quality requirements

Quality requirements are extensible. A third party can add a kind of quality, a way to evaluate it, a way to assure it and a way to realize it.

Selection proceeds in a fixed order:

1. Candidates that violate a hard constraint are excluded.
2. Candidates for which a required guarantee cannot be confirmed are excluded.
3. The remaining candidates are compared by the priority the user specified.
4. If none remains, generation is refused with the reasons.
5. The candidate set and the reasons for the selection are recorded.

Candidate data that is malformed or ambiguous, such as a name used twice or a metric given two values, is refused before the first step and is not repaired.

With accuracy first, an exact realization is preferred. With speed first, a faster realization is preferred within the error the requirements allow. A cost that was not measured is not treated as a measured speed.

Qualities that cannot be compared, ties and missing information are never resolved silently. The conditions under which a selection is determined are stated, and outside them the result says what is missing.

- A tie is refused by default, and the refusal names the tied candidates and the reason. A requirement may state a rule that resolves ties; without one, none is applied.
- The result does not depend on the order in which candidates are listed. Candidates are put in the order of their names before the selection, and two candidates with one name are refused.
- A metric whose way of measuring, unit, environment or comparability is unknown is never preferred. A count computed from an implementation is not a measured cost, and a measured cost refers to the record of its measurement.

A quality requirement is not assurance information. A requirement says what is asked for; assurance says what is known about a claim and on what evidence. A requirement refers to the guarantees it needs and does not redefine how they are evaluated. Where the evidence can be checked for completeness, the complete check is used; where a list of the expected evidence is needed and is missing, the request is refused, and the weaker check is not used in its place.

A requirement can constrain the capabilities and the place of execution that may be used. The plan records the place that was chosen.

How a generated function is called and how its inputs and result are read are managed by the compiler as a set of supported pairs. A requirement selects among them and does not define one, and code generation does not change the pair after the selection.

That a computation can fail at run time is expressible as a requirement. Where a requirement can be checked when the realization is selected, refusing at selection is preferred to failing at run time.

## Capabilities and artifacts

- Decisions can be made at code generation, at build, at initialization and at run time, and the decision time is itself something a requirement can state.
- Existing libraries, hardware-specific features and the user's hand-written implementations can be candidates for a realization.
- Generation covers a function, a library, a package and a workspace. Specifying a logical API, and coexisting with a hand-written API, come first.
- Targets are extensible. Each target states its capabilities and the scope of what it assures. What a target depends on is derived rather than kept in a hand-written table.

## User experience

- Models, requirements, realizations and assurance policies can each be reused and distributed independently, through Lake.
- The command line, the editor and CI use the same analysis information.
- When a definition is refused, the diagnostic gives the kind of refusal, the position of the declaration, the refused sub-term, and what would resolve it where that is known. A position that is not known exactly is not guessed.
- Proof automation and the reuse of existing results are preferred to new proof machinery.
- Proof assistance by an AI is an optional external facility. The compiler never depends on it.

## Evident and Evidentc

| | Evident | Evidentc |
| --- | --- | --- |
| Role | States specifications, requirements and realization relations, and proves them | Analyses, searches, selects and generates |
| Holds | The basis for writing models; definitions of quality requirements, of constraints and priorities, of realization relations, of guarantees and evidence; theorems | Model analysis; search for candidate realizations; evaluation of requirements and selection; optimization; execution plans; code generation; diagnostics and analysis |

Evident alone is enough to state a specification, its requirements and a realization relation, and to prove them. Nothing in that path needs Evidentc.

The implementation is centred on Lean. In the long term takakazu is applied to itself: parts of the compiler are generated as a Rust library, and the command line and other tools are built around it.

## Authority

The maintainer decides this vision and every change to it. The scope of a release, a new public API, a change of an assurance level, a new external dependency and a breaking change are the maintainer's decisions and do not follow from this document. Where code is placed is decided under [the placement policy](placement-policy.md), and the stage of a backend under [the backend lifecycle policy](backend-lifecycle-policy.md); this document changes neither.

## Negative cases

- A realization chosen because an instance happened to be found by type-class search is not a selection under this vision.
- A candidate with a missing metric value is not treated as meeting a constraint on that metric.
- A plan that names a target package is not a plan in the sense above.
- A requirement that could not be met is not replaced by a weaker one without the user stating the weaker one.
- A statement that a realization is the best one, without the explored candidate set, is not supported by this vision.

## Relation to other documents

- [Adopt a Lean-first Evident / Evidentc architecture](https://github.com/kamiazya/takakazu/issues/604) decides the Lean-first architecture and the research workflow. This document states the product direction that architecture serves.
- [the placement policy](placement-policy.md) and [the backend lifecycle policy](backend-lifecycle-policy.md) keep their authority over placement and backend stages.
- The README describes the project to a new reader. Where the README and this document differ on direction, the difference is resolved by the maintainer and not by either text silently.
