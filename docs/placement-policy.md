# Placement policy

The experiments under `experiments/`, incubation branches, external research repositories and the test suites under `tests/` produce results: proven lemmas, IR features, generated kernels, test harnesses, error bounds, counterexamples. This policy decides where such a result may go once it exists, and what it must show to get there. It is the single normative source for that decision. `AGENTS.md` and `experiments/README.md` refer to it; the same policy as Lean data is `governance/Governance/Policy.lean`, and the tables below are checked against that data (see [Machine form](#machine-form)).

The policy assesses results; it does not move them. A move is an ordinary pull request that cites an assessment and an approval.

Whether a target backend, or a fragment of one, is admitted, supported or certified for production is decided by the [backend lifecycle policy](backend-lifecycle-policy.md), not by this policy. A placement under this policy puts code in a place; it admits nothing under that policy, and an admission under that policy places no code. Each policy has its own approvals and its own delegation.

## Principles

1. **Destinations are alternatives, not a ladder.** A model that stays a model, a test harness that stays a test harness, and a negative result that is retained are placements, not failures to be promoted. No destination is the goal of every result.
2. **Eligibility, approval and placement are separate.** The policy computes whether a result meets the mandatory requirements of a destination (eligibility). An authorized person decides whether to place it there (approval); before the first release 0.1, the maintainer delegates that decision to agents under the conditions of [Before 0.1](#before-01). A pull request places it (admission). Each of the three can hold without the next.
3. **Requirements are gates, not scores.** A result is eligible when every mandatory requirement of the destination is met. There is no weighted total, and an objective that is not mandatory never decides eligibility. A report lists every unmet requirement; the overall outcome never replaces that list.
4. **The policy decides applicability.** Whether a criterion applies to a destination is fixed by the policy, with the reason, and never by the person or agent who submits the result. Not applicable is distinct from unknown.
5. **Claims keep their honest status.** The statuses are those of Evident (`Evident.Verification.Assurance.Status`, in the package `evident`): proven, tested, assumed, unknown, refuted, ordered by strength, with tested and assumed incomparable. A requirement for proven is not met by tested, however many inputs were tried.
6. **Agents propose, people decide.** An agent may assess, report gaps, propose work and prepare a move. Only an authorized person approves a placement, and an approval binds to exactly what was assessed. The one exception is the delegation of [Before 0.1](#before-01), which ends at the first release.
7. **The existing boundaries stay.** Evidentc depends on Lean core and `evident` only; `evident` on Lean core only; mathlib is used only in packages that depend on it. The licensing of `AGENTS.md` and `OUTPUT-EXCEPTION.md` applies to whatever is moved.

## Result units

A result is the unit that is assessed and placed. An experiment may hold several independent results (a reusable lemma, a kernel, a counterexample), and each is assessed on its own. A result has:

- a **stable identifier**, `<group>/<name>`: for a result of an experiment, `<experiment>/<name>` (for example `prefix-xor/composition`); it does not change when the result moves;
- a **revision**: the commit at which it is assessed, and optionally a digest of its files at that commit;
- its **owner**, the maintained place that holds it: a module of `Evident` (in `std/`) or of `Evidentc`, written as the module or a module prefix (`Evident.Verification`, `Evidentc.Ir.Params`); a test suite `tests/<suite>`; while the result is still in an experiment, `experiments/<experiment>`, a transitional form that ends when `experiments/` does; or `archive`, for a record moved out of the repository ([Moved to an external research repository](#moved-to-an-external-research-repository)) or archived in it at a pinned commit ([Archived in this repository](#archived-in-this-repository)). The unit names it in its key `owner`; without the key, the owner is `experiments/<experiment>`, or `archive` for an external unit. A result of an experiment also keeps its **parent experiment**. A unit without one is read with the evidence of its owner, which is collected for a test suite and for the two libraries: a unit owned by `tests/<suite>` is read with the CI evidence that the job of that suite uploads, the artifact `placement-evidence-tests-<suite>` in the form of an experiment's (an `envelope.json` that names the suite as `suite`, with the commit and the outcome of `tests/<suite>/check.sh`); a unit owned by a module of `Evident` or `Evidentc` (a result moved into a library, version 5) is read in that library's package (`std/` for `Evident`, the repository root for `Evidentc`) and with the evidence of the library suite `tests/library`, which the job `library` uploads as `placement-evidence-tests-library` in the same form, with the axiom report of every theorem of both libraries (`tests/library/axioms.txt`, which its `check.sh` publishes at that commit only after the committed per-module shards in `tests/library/axioms/` equal the axioms Lean reports and the whole-library axiom check accepts it) read by the names it prints; every other unit has an experiment;
- its **source paths**;
- its **specification**: the definitions and the theorem statements or tested properties that say what it is;
- its **claims**, each with a status and evidence;
- its **dependencies** (Lake, Cargo and source imports) and its **consumers** (what requires, imports or cites it);
- its **proposed responsibility**: what it is for, in one sentence, and where that responsibility ends.

## Destinations

| Destination | What belongs there | Admission |
| --- | --- | --- |
| `evidentc-core` | Shared compilation semantics, the checked IR, generic transformations and lowerings, target ASTs and printers: what every model's generated code relies on. It is the library `Evidentc`. | Incubation |
| `evident-std-core` | Contract and assurance semantics that do not depend on a generator: the vocabulary a model uses to state what it guarantees. It is the library `Evident`, in the package `evident`. | Incubation |
| `shared-math` | Reusable mathematical definitions, laws and proofs that use mathlib, required by models as a path dependency: part of `Evident`, in a package of its own where it needs mathlib. `experiments/binary32-real` is such a library that does not qualify as it stands: it also requires evidentc, which `math.dependency-closure` excludes (it allows evident). | Incubation |
| `model-kernel` | One mathematical problem and its computational realization, with its claims and generated code. A generated crate under `crates/` is a model kernel's output. Its maintained place is the downstream project that consumes it; this repository keeps only the reference definitions and proofs that such a project imports. | Direct or incubation |
| `test-infrastructure` | A reusable verification or checking responsibility: a conformance runner, a fuzzer, a mutation harness, a grammar check. It is a suite under `tests/`. | Direct or incubation |
| `external-integration` | A capability that an upstream project already provides, used through a documented adapter instead of being rebuilt here. | Direct or incubation |
| `retain` | A record of research that is not moved: the question, the result or counterexample, and why it stays. It ends as an archived record at a pinned commit. | Direct |

**Incubation** means that a result is first tried where nothing builds on it, and is placed only once eligible and approved, by the same `approve` and `admit` as any incubated result, in a later pull request, not in the draft pull request or the repository where it was tried. It is tried by a route of [Incubation](#incubation): an experiment, an external research repository, or a branch of this repository with a draft pull request, and the trial is shown by an experiment or by an incubation record ([Incubation](#incubation)). **Direct admission** means that a result is placed in its destination by the pull request that creates it; it is allowed only for the destinations marked so, only when every mandatory requirement is already met at that revision, and only with a maintainer's approval bound to that assessment and revision, under the event `admit directly` of [Lifecycle and authority](#lifecycle-and-authority). The shared cores (`evidentc-core`, `evident-std-core`, `shared-math`) admit by incubation only: what everything else builds on is tried first where nothing builds on it. A small addition to a shared core counts as incubated when experiments already use a workaround for it. Small means exactly one new operation, or definitions on what the core already has, and nothing else in the same pull request. Its assessment names the experiments that use the workaround and the workaround, as the incubation evidence; under [Before 0.1](#before-01), the independent reviewer of condition 2 must confirm both (that the addition is small in this sense, and that the named experiments use the named workaround), and the review comment says so. When every experiment that uses the workaround requires a package that the destination's closure criterion forbids (for `evidentc-core`, mathlib under `core.dependency-closure`), a unit of the addition declared in one of them cannot meet that criterion; the unit may then be declared in an experiment that requires only the destination's own package and uses the addition, with the experiments and the workaround named in the unit's scope, as for `posterize-f32/floor`. That experiment's use of the addition and its unit may come in the same pull request as the addition. This changes no criterion: the closure is still computed, and the named workaround is still the incubation evidence. It is then placed by `approve` and `admit` like any incubated result. The machine form does not check this evidence: that a result was incubated is an input to it (a result in the state researching), as the rest of the incubation is ([Incubation](#incubation)). Before the first release 0.1, [Before 0.1](#before-01) changes who approves a placement and lets it be made with gaps that the pull request states; the admission modes stay.

## Incubation

The shared cores admit a result by incubation only ([Destinations](#destinations)). Incubation keeps one purpose: what everything else builds on is first tried where nothing builds on it, and that trial is checked and reviewed before the result is placed. Where the trial runs is a route, not a requirement. What is required is a trial, and a record of it that a reviewer can check.

**What version 7 changes.** Version 7 loosens the precondition of incubation, and states what replaces each part it removes:

- Version 6 said that an incubated result "is assessed there", where it is tried. That is removed. Every assessment that decides a placement is made at the revision that places the result, in this repository, as before. A trial is shown by its record and its review, not by an assessment where it ran.
- For the branch route, version 6 required a draft pull request that "adds the result's unit and has a `placement report` for its head", with the result kept in an experiment of that branch. That is removed. A route 3 draft pull request names the destination and the units it proposes. Its trial is shown by the record and the review, and the unit is added, and its `placement report` made, by the pull request that places it.
- For the shared cores, version 6 said that the result is tried "in an experiment". That is replaced by a trial by any route below, with its record.

Nothing else is loosened: a later pull request still places the result, every criterion keeps its requirement, and the evaluator reads the same evidence.

**Trial.** A trial is a run of the result, or of an earlier version of it that the record maps to the result placed, at one pinned commit that nothing on `main` builds on. In a trial, code outside the result's own modules uses the result and checks what it states, and the outcome is recorded and reviewed. Fixtures and negative controls inside the result's own modules are part of the result: they do not make a trial on their own. The code that uses the result in a trial is not placed by the pull request that places the result. A trial whose hypothesis was refuted, or which was inconclusive, is still a trial: its findings change the result or are written into its boundaries (`common.boundaries`).

**Routes.** A trial runs by one of these routes, and a result may have trials by more than one:

1. **An experiment** under `experiments/<name>/`, on `main` or on a branch of this repository, with its unit. The experiment is the code that uses the result, and the `placement report` reads its evidence.
2. **An external research repository**: a public repository on the host of this repository, at a full commit SHA. The commit should carry a tag or a release of that repository. Its CI and its evidence are its own: the collector reads nothing of it, and nothing in this repository requires it.
3. **A branch of this repository with a draft pull request.** The result may be developed at its destination path (a module of `Evident` or `Evidentc`). The code that uses it is an experiment or a research directory, on that branch or on another branch with a draft pull request. The commit of the trial must stay reachable: it carries a tag of this repository, or it is an ancestor of the final head of a draft pull request. A force-push that drops the commit from the branch removes the trial unless a tag holds it. A branch with neither a draft pull request nor a tag is not a route.

**Incubation record.** A result moved from an experiment of route 1 needs no record beyond what a move already shows (items 5 and 7 of the [Review checklist](#review-checklist)). Any other incubated result needs one. The record of one feature is the file `docs/incubation/<feature>.md`. It is added by the first pull request that places a unit of the feature and kept afterwards. For each trial it holds:

| Item | What it holds |
| --- | --- |
| Location | the route; the repository as `<owner>/<name>`; the full commit SHA of the trial; the tag, or for route 3 the draft pull request, that keeps the commit reachable; the path of the trial in that commit |
| Results | the question the trial asked, what it found with the status of each claim, and its negative results |
| Reproduction | the command that runs the trial's check from a clean checkout of that commit, and the pinned toolchain and dependencies it uses (`lean-toolchain`, `lake-manifest.json`, `Cargo.lock` where used) |
| Independent review | a link to a review of the trial: a review or comment by a reviewer that did not write the trial, which names the commit and its finding and can be read by anyone who can read this repository. A summary by the trial's author does not count, and neither does a record that is not publicly readable |
| Mapping | for each module and theorem of each unit placed, the declaration of the trial it corresponds to, and whether its statement is the same, changed (and how) or new; and what the trial tried that is not placed, and why |
| Licence and provenance | the licence of the trial's code and that of the destination; whether the placed code was copied, adapted or written anew from the trial; its authors and any third-party code; the agreement to relicense where the licences differ (item 7 of the [Review checklist](#review-checklist)). Passing through a research repository never by itself makes code available under a more permissive licence |

For the feature, the record lists its units in the order they are placed, and the pull requests that place them.

The record that a unit's placement relies on is the file as it is at the commit of the pull request that places that unit, and the review of that pull request binds to it there. A later change to a record is made by a pull request with an independent review. Such a change may add trials or the units placed later. It may not remove, or change, a trial that backs a unit already placed, unless it says so, names that unit and gives the reason. The unit's placement still rests on the record at its own placing commit.

**When incubation holds.** The incubation of a unit holds when its record has at least one trial with every item above. The independent reviewer of the pull request that places it (condition 2 of [Before 0.1](#before-01)) confirms that:

- the commit exists in the named repository, is kept reachable as its route requires, and holds the trial at the path;
- the review linked names that commit;
- the mapping covers every module and theorem of the unit;
- each theorem marked changed or new stays within the responsibility that a trial tried; where it does not, a further trial is due before the unit is placed.

The review comment says what was confirmed. These are recorded process rules: as for the rest of incubation, no check enforces them.

**What a record is not.** A record shows incubation and nothing else. It meets no criterion: evidence is bound to the revision it is about ([Validity](#validity)), and the evidence of a trial is about the trial's commit. Every criterion of the destination is assessed at the revision of this repository that places the unit, from the evidence of this repository, as for any result: the dependency closure is computed there, and the theorems and their axioms are read from the library suite there. A proof or a test in a trial does not stand for one here.

**No second trial in this repository.** A result incubated by route 2 or 3 is not also re-created as an experiment of this repository in order to be placed. Its record is its incubation, and the pull request that places it brings its code to its destination directly. That pull request is not the draft pull request of a trial. Code copied or adapted from a trial becomes code of this repository in that pull request, under the destination's licence. Nothing in this repository requires the repository of a trial; for the shared cores, the closure criteria compute this.

**A feature with several units.** Each unit has one responsibility (`common.responsibility`) and one owner that holds all of its modules ([Result units](#result-units)). A feature with modules in both `Evident` and `Evidentc`, or with more than one responsibility, therefore has several units. It is placed in these steps:

1. The feature has one record, which lists all its units and the order they are placed in. One trial may cover several units.
2. The units of `Evident` are placed first, and then the units of `Evidentc` that use them, since `Evident` never depends on `Evidentc` (principle 7).
3. Each unit is placed by its own pull request, in that order. That pull request adds the one unit and its modules, has its own assessment, review and approval, and names the record and the units already placed. The draft pull request of route 3 may stay open as the integration branch, updated from `main` after each placement, and the units are split off from it.
4. A pull request that adds more than one unit is outside the delegation of [Before 0.1](#before-01) (condition 5), and needs the maintainer's own approval, as before.
5. If a feature stops after some of its units were placed, each placed unit stays as it was assessed, on its own. The maintainer decides whether it stays or is withdrawn, and the record says which.

The rule for a small addition to a shared core ([Destinations](#destinations)) is unchanged.

## Criteria

Every criterion has a stable identifier. A later version of the policy may add, retire or reword criteria, but never reuses an identifier for a different requirement. This is version 7 of the policy (`V7.policy` in the machine form); version 1 reworded `core.dependency-closure` and `std.dependency-closure`; version 2 added [Before 0.1](#before-01) and the rule for a small addition to a shared core of [Destinations](#destinations), and reworded no criterion; version 3 rewords `core.dependency-closure` and `std.dependency-closure` for the package's new name `evident` (formerly `evident-std`), adds incubation on a branch and the owner of a result (with the evidence of a result owned by a test suite, and the change of its own unit's owner by a pull request that places it), and changes no requirement and no applicability; version 4 changes the requirement `math.dependency-closure` to allow `evident` as well as mathlib, and changes no applicability; version 5 lets a result moved into `Evident` or `Evidentc` be read without its experiment, with the evidence of the library suite ([Result units](#result-units)), lets the pull request that moves it rename its unit's modules and theorems ([Before 0.1](#before-01), condition 5), and lets an experiment with such a unit be archived ([Archived in this repository](#archived-in-this-repository)); it changes no requirement and no applicability; version 6 narrows the delegation of [Before 0.1](#before-01): it no longer covers a pull request that puts the target-specific implementation of a new backend on `main`, which needs the maintainer's own approval, and the narrowing covers pull requests that are not placements as well (an experiment under `experiments/`, a test suite under `tests/`); it changes no requirement and no applicability; version 7 loosens the precondition of incubation: a result may be tried in an external research repository or on a branch at its destination path, shown by an incubation record and its review instead of an experiment and an assessment where it was tried ([Incubation](#incubation), What version 7 changes); it states how a feature with several units is placed, and lets the result of an external unit be placed elsewhere without being tried again in an experiment of this repository; it changes no criterion, requirement, applicability, kind, assurance or check logic; under [Before 0.1](#before-01) a placing pull request for a shared core shows the experiment the result moves from or its incubation record, with the independent reviewer's confirmation of the incubation, and no other condition of the delegation changes.

| Criterion | Statement |
| --- | --- |
| `common.mission` | Serves the mission of the destination |
| `common.responsibility` | Has one responsibility and a stated boundary |
| `common.semantic-assurance` | Its claims have the assurance the destination requires |
| `common.generality` | Is independent of one model or generator |
| `common.composition` | Composes with what is already there, without a parallel copy |
| `common.prior-work` | Prior work and upstream equivalents were checked |
| `common.boundaries` | Its scope, assumptions and failure modes are stated |
| `common.reproducible` | Builds and checks from a clean checkout |
| `common.ownership` | Has a maintainer who accepts it |
| `core.dependency-closure` | Depends on Lean core, evident and evidentc only |
| `std.dependency-closure` | Depends on Lean core and evident only |
| `math.dependency-closure` | Depends on Lean core, mathlib and evident only |
| `model.claim-scope` | Every claim names its domain and target |
| `model.conformance` | Generated code is checked against the model |
| `test.negative-controls` | Has negative controls that it must reject |
| `test.limits` | States what it does not detect |
| `external.upstream-fit` | The upstream capability covers the need |
| `external.adapter` | The adapter and its version pin are documented |
| `retain.record` | The question, the result and why it stays are recorded |

What each criterion asks in practice:

- `common.mission`: the result does what the destination exists for (the table above), not something that merely fits there technically.
- `common.responsibility`: the result can be described in one sentence, and the description says where it stops. A result with two responsibilities is split into two results first.
- `common.semantic-assurance`: the claims that state what the result does have at least the status the destination requires (below). Claims about other things (performance, a platform) are scoped and do not count toward it.
- `common.generality`: nothing in the result is specific to one model, one generator or one target, unless the destination is about exactly that.
- `common.composition`: the result uses the definitions already in its destination rather than restating them, and the destination does not end up with two ways of saying the same thing.
- `common.prior-work`: mathlib, Lean core (Std, Batteries) and the relevant upstream projects were searched, and the search is written down (`AGENTS.md`).
- `common.boundaries`: the scope, the assumptions and what is outside the result are written where a user will read them.
- `common.reproducible`: the checks of the result run from a clean checkout with the pinned tools, in CI or with a recorded command.
- `common.ownership`: someone who maintains the destination has agreed to maintain the result there.
- The dependency closures are computed over the transitive Lake requirements and the source imports of the result at its revision, not read from a declaration.
- `core.dependency-closure` and `std.dependency-closure` allow the destination's own package (evidentc, evident): a result for a shared core is incubated by a route of [Incubation](#incubation) (an experiment or a branch whose package requires that package, an external research repository, or a branch at its destination path), its closure is computed where it is placed, and once admitted it is part of that package. Allowing a package does not allow what it requires: the closure is still computed through it, so the boundaries of principle 7 hold for whatever it reaches. Version 0 of the policy did not allow the own package, so no incubated result could meet either criterion.
- `math.dependency-closure` allows `evident` as well as mathlib (version 4): a mathematical library may use the lightweight shared library, as a shared core may. It does not allow `evidentc`, also when it would be reached through another package, so shared mathematics never depends on the compiler.

The decision of a maintainer is not a criterion. Eligibility is computed before any decision and does not depend on one; the decision is the guard of the transitions `approve` and `admit` of [Lifecycle and authority](#lifecycle-and-authority), and of `retain`.

## Applicability

`R` is a mandatory requirement; `n/a` does not apply. Every criterion is classified for every destination, exactly once.

| Criterion | evidentc-core | evident-std-core | shared-math | model-kernel | test-infrastructure | external-integration | retain |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `common.mission` | R | R | R | R | R | R | n/a |
| `common.responsibility` | R | R | R | R | R | R | n/a |
| `common.semantic-assurance` | R | R | R | R | R | R | n/a |
| `common.generality` | R | R | R | n/a | R | n/a | n/a |
| `common.composition` | R | R | R | R | R | R | n/a |
| `common.prior-work` | R | R | R | R | R | R | n/a |
| `common.boundaries` | R | R | R | R | R | R | n/a |
| `common.reproducible` | R | R | R | R | R | R | n/a |
| `common.ownership` | R | R | R | R | R | R | n/a |
| `core.dependency-closure` | R | n/a | n/a | n/a | n/a | n/a | n/a |
| `std.dependency-closure` | n/a | R | n/a | n/a | n/a | n/a | n/a |
| `math.dependency-closure` | n/a | n/a | R | n/a | n/a | n/a | n/a |
| `model.claim-scope` | n/a | n/a | n/a | R | n/a | n/a | n/a |
| `model.conformance` | n/a | n/a | n/a | R | n/a | n/a | n/a |
| `test.negative-controls` | n/a | n/a | n/a | n/a | R | n/a | n/a |
| `test.limits` | n/a | n/a | n/a | n/a | R | n/a | n/a |
| `external.upstream-fit` | n/a | n/a | n/a | n/a | n/a | R | n/a |
| `external.adapter` | n/a | n/a | n/a | n/a | n/a | R | n/a |
| `retain.record` | n/a | n/a | n/a | n/a | n/a | n/a | R |

The reasons for `n/a`:

- A destination-specific criterion does not apply to the other destinations.
- `common.generality` does not apply to `model-kernel`, which solves one problem by design, nor to `external-integration`, whose generality is the upstream's.
- At `retain`, only `retain.record` applies: nothing enters a maintained location, so nothing about maintaining it is required.

## Requirements and evidence

### Evidence classes

Evidence is kept in three classes, because they establish different things:

- **Mechanical**: a fact computed from the repository at a revision: a dependency closure, a build, a proof checked by Lean (with its axioms), a content hash.
- **Empirical**: something observed on a stated scope: a test with its tools, platform and counts (as `AGENTS.md` requires of a tested claim), a benchmark, an observed consumer.
- **Attestation**: an authenticated decision of an authorized person. It establishes that the person approved a proposition, not that the proposition is a theorem, and it counts as the status `assumed`.

### How a requirement is met

Each mandatory requirement names the proposition it asks for, the evidence classes it accepts, and the statuses that meet it. A piece of evidence meets a requirement when it is valid, of an accepted class, supports the proposition, and its status is at least one of the listed statuses. The requirements are of four kinds:

- **Judged** (`common.mission`, `common.responsibility`, `common.generality`, `common.composition`, `common.prior-work`, `common.boundaries`, `common.ownership`, `test.limits`, `external.upstream-fit`, `external.adapter`): accepts any class; met by `assumed` or stronger, which an attestation gives.
- **Computed** (`core.dependency-closure`, `std.dependency-closure`, `math.dependency-closure`, `model.claim-scope`, `retain.record`): accepts mechanical evidence only; met by `proven`, a fact computed and checked at the revision.
- **Observed** (`common.reproducible`, `model.conformance`, `test.negative-controls`): accepts mechanical or empirical evidence; met by `tested` or stronger.
- **Semantic assurance** (`common.semantic-assurance`): accepts any class; met by the statuses of the next table.

| Destination | Assurance that meets `common.semantic-assurance` |
| --- | --- |
| `evidentc-core` | proven |
| `evident-std-core` | proven |
| `shared-math` | proven |
| `model-kernel` | tested |
| `test-infrastructure` | tested |
| `external-integration` | tested, assumed |

`retain` has no assurance requirement. For `external-integration`, the upstream's own guarantee is usually an assumption about the upstream, and a test of the adapter is tested; either meets it.

### Validity

A piece of evidence counts only when it is valid:

- it is bound to the result, the revision and the claim it is about, and a change to any of them makes it stale;
- it was checked against its source (the theorem exists and its axioms are reported; the check ran and recorded its observations; the approval is by an authorized person);
- its scope is stated, and evidence on another scope is neither support nor opposition;
- an agent's statement alone, or a reference that was not checked, is not valid support.

Evidence that was checked and found not to hold (a proof that does not compile, a check that did not run) is invalid, not a refutation of the claim.

## Assessment

An assessment is of one result, at one revision, for one destination, under one policy version and one snapshot of the evidence. For each mandatory requirement it records the support state from the valid evidence about it: whether some valid evidence supports it and whether some opposes it.

| Supports | Opposes | State | Requirement |
| --- | --- | --- | --- |
| no | no | unknown | gap: unknown |
| yes | no | supported | met if some supporting evidence has an accepted class and status, otherwise gap: insufficient |
| no | yes | refuted | gap: refuted |
| yes | yes | conflicting | gap: conflicting |

Evidence that is invalid, or bound to another result, revision or claim, makes its requirement a gap of its own reason, invalid evidence, so that a broken input is never mistaken for missing work. Structural problems of the input (a duplicate identifier, an unknown criterion, an unknown destination, a malformed policy) are reported separately.

The outcome of an assessment follows the gaps, in this order of precedence: **invalid** (a structural problem or invalid evidence) over **conflicting** over **refuted** over **insufficient** (unknown or insufficient) over **eligible** (no gap). Observations that are not requirements (objectives, measurements) are reported and never change the outcome.

## Lifecycle and authority

| State | Meaning |
| --- | --- |
| researching | The result is being developed or tried by a route of [Incubation](#incubation): in an experiment, in an external research repository or on an incubation branch. |
| evaluated | It has an assessment for a destination, with gaps. |
| eligible | It has an assessment with no gap, under the current policy and evidence. |
| approved | An authorized person approved the placement, bound to that assessment. |
| admitted | A merged pull request placed it in the destination. |
| needs revalidation | It was admitted, and the policy, the evidence or the result changed since. |
| retained | It stays where it is, with a retain record. |
| withdrawn | It was removed from consideration or from its destination, by decision. |

| From | Event | To | Guard |
| --- | --- | --- | --- |
| researching, evaluated, eligible, retained | assess | evaluated or eligible | The assessment's outcome. |
| eligible | approve | approved | An approval record by an authorized person, bound to the eligible assessment and to the revision it assessed, for a pull request that changes neither the policy nor the evaluator nor the evidence of another result. Before 0.1, from eligible or evaluated, the conditions of [Before 0.1](#before-01) may stand in for the authorized person and the eligibility, except for the destination `retain`, for a result that has a retain record, and for a pull request that puts target-specific implementation of a new backend on `main` (version 6). |
| eligible | invalidate | evaluated | The revision, the policy version or the evidence changed since the assessment. |
| approved | admit | admitted | The approval record is current, or, before 0.1, the conditions of [Before 0.1](#before-01) hold in its place; and the pull request places exactly the approved revision. |
| (none) | admit directly | admitted | The destination allows direct admission; the pull request that creates the result has an assessment at its head revision; and either that assessment has no gap and a maintainer's approval is bound to it and to that revision, or, before 0.1, for a destination other than `retain` and a pull request that puts no target-specific implementation of a new backend on `main`, the conditions of [Before 0.1](#before-01) hold for that assessment, which may then have the gaps they allow; and the pull request changes neither the policy nor the evaluator nor the evidence of another result. |
| approved | invalidate | evaluated | The revision, the policy version or the evidence changed before admission. |
| admitted | invalidate | needs revalidation | The policy version, the evidence or the result changed. |
| needs revalidation | assess | admitted or evaluated | Still eligible: stays admitted under the new assessment; otherwise evaluated, and a decision to keep, fix or withdraw is due. |
| any but admitted | retain | retained | A retain record and a decision. |
| any | withdraw | withdrawn | A decision. |

Who may do what:

- **Anyone, including an agent**, may assess a result, report its gaps, propose work and prepare a pull request that moves it.
- **A maintainer** (the owner of the repository, or a reviewer the owner has named for a destination) approves or rejects a placement. An approval record names the result, the revision, the destination, the policy version and digest, the evidence snapshot, the actor and the decision, and is stale when any of them changes.
- An approval, for `approve` or `admit directly`, is not valid for a pull request that also changes the policy (`docs/placement-policy.md`, `governance/`, the placement rule of `AGENTS.md`), the evaluator (`governance/check.sh` and `governance/checks/`, and what defines the required checks of CI and the evidence they produce: `.github/workflows/`, `scripts/experiments-matrix.py`, `scripts/placement-collect.py`, `scripts/tested-claims.py`, `scripts/check-axioms.py`) or the evidence of another result: a result must not become eligible through a rule changed alongside it. A policy change is approved on its own first, and results are then reassessed under it; the one exception is the unit of the placed result that condition 5 of [Before 0.1](#before-01) lets a delegated pull request add to `governance/units/`. The pull request that creates a result may carry that result's own evidence, which is how a result placed directly meets its requirements.
- An agent never approves, except under the delegation of [Before 0.1](#before-01), and never counts as the authorized person of an attestation.

The module `Governance.Lifecycle` models this table, with the delegation of [Before 0.1](#before-01), as a transition function that rejects every event whose guard fails, and proves for every finite trace that an admitted result has an approval record bound to the assessment it was admitted on, at the revision and under the policy version and digest of its latest assessment, and that the record was a maintainer's approval current for an eligible assessment, or the step that admitted it was before the first release and its pull request met the conditions of the delegation (`Lifecycle.admitted_safe`); that, in worlds after the first release, a result is validated again only through a fresh eligible assessment (`Lifecycle.validated_requires_assess`), and, before it, also through a delegated `approve` of an evaluated result on its present, current assessment (`Lifecycle.step_validated_early`; this one has no trace form, as the assessment approved may predate the trace); that a result with a retain record, or placed into `retain`, was approved and placed only by a maintainer (`Lifecycle.retained_by_maintainer`, `Lifecycle.retain_placed_by_maintainer`); and that the transitions the table does not allow, and those whose guard fails, are rejected (`Lifecycle.step_admitted_from`, `Lifecycle.step_approved_from` and the theorems `Lifecycle.*_rejected*`; for the delegation, `Lifecycle.delegates_iff`, the theorems `Lifecycle.*_rejected_of_not_delegated`, `Lifecycle.*_rejected_of_retained`, `Lifecycle.revalidate_not_admitted_of_delegated` and the concrete traces `Lifecycle.Example.delegated_*`; for the unit a delegated pull request may add, `Lifecycle.units_of_clean`, the theorems `Lifecycle.not_clean_of_*` and `Lifecycle.approve_rejected_of_*unit*`, `Lifecycle.Example.delegated_admits_with_own_unit` and `Lifecycle.Example.maintainer_rejected_of_own_unit`; for target-specific implementation of a new backend (version 6), `Lifecycle.not_delegates_of_newTargetCode`, `Lifecycle.approve_rejected_of_newTargetCode`, `Lifecycle.admitDirectly_rejected_of_newTargetCode`, `Lifecycle.Example.delegated_rejected_of_new_target` and `Lifecycle.Example.maintainer_admits_new_target`). The model takes as given what a pull request reports about itself: who wrote and reviewed it and at which revision, and whether the assessment it carries is the one CI produced, which units of `governance/units/` it adds or changes, and whether it puts target-specific implementation of a new backend on `main` (one Boolean: the model does not define a new target, a backend or what is target-specific, and does not tell an experiment or a test suite on `main` from a destination; it models only placement events, not other pull requests that add code to `main`). The Boolean is the pull request's explicit statement, confirmed by the independent reviewer; its default `false` is never a basis for approving a pull request that states nothing, and the theorems hold for the stated value, not for a classification of the real diff. An automatic check connected to it later would have to tell "not checked" from "explicitly none"; this version adds no such check. Where the table leaves room, the model takes the stricter reading and states it; for one, a result that needs revalidation stays admitted only when its new assessment is eligible at the same revision and under the same policy as its approval record, and is otherwise eligible or evaluated, to be approved and admitted again. The model has one set of authorized actors for every destination, so it holds only for actors with authority over every destination; authority for some destinations only is not modeled.

## Before 0.1

Until the first release 0.1, the API may change and only the maintainers are affected by a change, so placing a result is made light: the maintainer delegates the approval of placements to agents, under the conditions below. This section is the whole of the exception; every other rule of this policy applies before 0.1 as after it.

**When it ends.** The delegation is in force while the repository has no tag `v0.1.0`, the first release 0.1. A pull request merged once that tag exists follows the full rules, whatever it was prepared under, and an approval made under this section does not admit after it. A result placed under this section stays placed at the release; once it needs revalidation after the release, it stays admitted only with a maintainer's approval.

**What is delegated.** The approval of the events `approve`, `admit` and `admit directly` of [Lifecycle and authority](#lifecycle-and-authority), for every destination but `retain`, the shared cores included. An agent may approve a placement, and merge the pull request that makes it, when all of these hold:

1. the required checks of CI pass at the head of the pull request;
2. an independent reviewer, one that did not write the change, reviewed the head revision of the pull request and found no blocking problem, and the review is recorded on the pull request as a review comment that names the head commit and its finding. A separate agent run without the author's working context counts, such as a reviewer given only the diff; the agent run that wrote the change does not. All pull requests come from one account, so GitHub cannot tell the author from the reviewer: this condition is a recorded process rule, not one that a check enforces;
3. the assessment is the one that the `placement report` job of CI made for the current head of the pull request, for the result and destination placed, in a run whose evidence covers the result (a run that selected the experiment the result's unit is read with, or, for a unit owned by a test suite, a run of that suite's job, and for a unit owned by a module of `Evident` or `Evidentc` without an experiment, a run of the job `library`, [Result units](#result-units)). On a pull request, CI checks out and assesses the merge commit of that head into the base branch, not the head itself ([Trust boundaries](#trust-boundaries)); the run counts when it ran for the current head, and a run for an earlier head does not. The pull request cites that run by its link and quotes the assessment's outcome and gaps unchanged (each unmet or unknown criterion, with its reason). An assessment that the author made or edited does not count: evidence must not be left out to turn a refutation into a gap that is merely unknown;
4. the outcome of that assessment is eligible or insufficient: a result with invalid evidence, a conflict or a refutation is not placed under this section;
5. the pull request changes neither the policy, nor the evaluator, nor the evidence of another result, as for every approval ([Lifecycle and authority](#lifecycle-and-authority)): in particular not `docs/placement-policy.md`, `governance/` (the evaluator's checks `governance/check.sh` and `governance/checks/` among them), the workflows under `.github/workflows/` (`experiments.yml` among them), `scripts/experiments-matrix.py`, `scripts/placement-collect.py`, `scripts/tested-claims.py` and `scripts/check-axioms.py` (which verify the evidence of every experiment's tested claims and axioms), or the placement rule of `AGENTS.md`, which together define the policy, the required checks and the evidence the assessment is made from. The one exception is `governance/units/`: the pull request may add exactly one new unit there, as the one new file `governance/units/<group>/<name>.json` of the unit of the result it places (with its owner, its experiment where it has one, its modules or theorems as applicable, its destinations and its scope), since the `placement report` assesses only a result that has a unit. When the result it places already has a unit, it may instead change that one file in one way: its owner becomes the owner of the destination (for example `experiments/ir-fuzz` becomes `tests/ir-fuzz`), and its key `experiment` is removed when the pull request also removes that experiment. When the result moves into `Evident` or `Evidentc`, the same change may also set its `modules` to the modules of the library that now hold the result and its `theorems` to the names of the same theorems there, one for one with the same statements (only their module or namespace changes), and must remove its key `manifests`, which a unit without an experiment does not have. It may not otherwise change or remove an existing unit (any other file of `governance/units/`, or any other key of its own), add a second unit or the unit of another result, nor change anything else under `governance/` or another file of this condition. The independent reviewer of condition 2 confirms that the added unit describes the result placed (its scope and its modules or theorems), or that the changed unit changes only its owner and experiment, and its modules, theorems and manifests as above (each theorem renamed with its statement unchanged, and declared under its full name in the unit's modules: the collector matches only the last component of a name, and the library suite reports every theorem of both libraries), and that it is the only change to those files, and the review comment says so; the assessment of condition 3 is the one CI made of that unit at the head. No check tells an added unit from a changed one (`scripts/placement-collect.py` reads the units at the revision, not how they changed), though an added unit is an added file and a changed one a modified file in the diff: this too is a recorded process rule, not one that a check enforces. A maintainer's approval does not extend to such a unit: outside this section and [Archived in this repository](#archived-in-this-repository), a unit is added or changed by a change to the policy approved on its own.

The admission modes of [Destinations](#destinations) stay: a shared core still admits by incubation only.

**What is not delegated.**

- Evidence and claims keep their rules. The assessment is computed as always, an agent's statement alone is not valid support ([Validity](#validity)), and a gap stays a gap: the delegation changes who may approve a placement, not whether a requirement is met.
- An agent never attests on the maintainer's behalf. For a judged criterion, the agent may write its own reading in the pull request; that reading is listed with the gaps, is not recorded as an attestation, and leaves the criterion unknown.
- A change to this policy or its evaluator (the files of condition 5), apart from the one unit that condition 5 allows, needs the maintainer's own approval. The one other exception is the pull request that archives an experiment of a list the maintainer decided, whose approval is that decision ([Archived in this repository](#archived-in-this-repository)).
- **New targets stay with the maintainer** (version 6). The delegation does not cover a pull request that puts the target-specific implementation of a new backend on `main`, whether in a destination or elsewhere in the repository (an experiment under `experiments/`, a test suite under `tests/`). An agent never merges such a pull request, before 0.1 or after it: placing that code on `main` needs the maintainer's own approval, under [Lifecycle and authority](#lifecycle-and-authority) for a placement and in every other pull request too. A *target* is an output language or format that a backend emits: a source language (Rust, WGSL, Go), a binary or intermediate format (SPIR-V, WebAssembly), an instruction set (RISC-V). A *new target* is one that no existing backend emits. A target that is not a member of `Evidentc.Backend.Target` (`Evidentc/Backend/Split.lean`) on the base branch of the pull request (today `rust` and `wgsl`) is always new; a printer for another language placed under an existing member is new as well. A *backend* is what the [backend lifecycle policy](backend-lifecycle-policy.md) calls one: the printer, lowering, legality check and adapter for one target, with its target AST and its stated semantics. The *target-specific implementation of a new backend* is its target AST, printer, lowering, legality check or adapter, a new member of `Backend.Target`, an `OpenAdapter` (`Evidentc/Backend/Open.lean`) presented as a backend of the project for it, and anything else only the new target uses (its runtime library files, tests, claims and capability declarations): code is target-specific when only the new target uses it. When a pull request involves a new target, code it presents as shared IR or shared infrastructure counts as shared only when an existing backend uses it in the same pull request; otherwise it is target-specific code of the new backend. The independent reviewer of condition 2 confirms that such a use is real: an existing backend that only refuses the code, for example by listing its operations as `Capability.unsupported`, does not use it. These stay within the delegation, under its conditions: a probe of a new target on a research branch, with a draft pull request that is not merged; work on the shared IR and its contracts, and shared infrastructure, in a pull request that involves no new target; in a pull request that involves one, such work that an existing backend uses in the same pull request, even when the new target motivated it; and any change within an existing target. The maintainer's approval of such code places it only: it admits neither the backend nor any fragment of it, which the backend lifecycle policy decides on its own. The pull request that places a result under this section states that it puts no target-specific implementation of a new backend on `main`, and the independent reviewer of condition 2 confirms it, and the review comment says so; no check enforces this, and it is a recorded process rule. That the evaluator does not check this rule is never a basis for authority: a pull request that passes every check is not thereby approved.
- The decisions `retain` and `withdraw` stay the maintainer's. So does placing a result into the destination `retain`, and moving a result that has a retain record: once the maintainer retained a result, only the maintainer's approval places it, even after it was reassessed.

**Reversal.** The maintainer may reverse a placement made under this section at any time, by reverting its pull request.

**What the pull request shows.** Items 1, 2 and 5 to 8 of the [Review checklist](#review-checklist); in place of items 3 and 4, the assessment with every gap and its reason, the agent's reading of each judged criterion marked as a reading, the link to the CI run for the current head and its `placement report`, the review comment (its reviewer, the head commit it names and its finding), for a shared core, the experiment the result moves from or its incubation record, with the reviewer's confirmation of [Incubation](#incubation); and a statement that the placement is made under [Before 0.1](#before-01) of policy version 7 and puts no target-specific implementation of a new backend on `main`.

## Retained results

A retained result keeps a record next to its experiment (its README, or a record file in the experiment's directory) with: the question; what was tried; the result or counterexample, with its claims and their statuses; why it stays rather than moves; and what would change that. A negative result (a refutation, a bound that does not carry over, an approach that failed) is retained with the same care as a positive one; it is not deleted because it did not succeed.

### Moved to an external research repository

A result whose unit has the destination `retain` may move, with the evidence pinned to it, out of `experiments/` into an external research repository. Its unit then becomes an **external unit**: the file `governance/units/<experiment>/<name>.json` stays, with its `unit`, `experiment`, `destinations` and `scope` unchanged, and gains the field `external`, which says where the result now is:

| Field | What it holds |
| --- | --- |
| `repository` | the external research repository, as `<owner>/<name>` on the host of this repository |
| `commit` | the commit of that repository that holds the result, as its full commit SHA (40 lowercase hexadecimal digits) |
| `path` | the directory of the result in that commit, relative to the root of that repository |
| `last-revision` | the last revision of this repository at which the result was checked: a commit of `main` at which the experiment's `check.sh` passed in the `experiments` workflow, and from which its files were copied, as its full commit SHA |

The unit's `unit` field is the original unit identifier, and it stays stable ([Result units](#result-units)): the unit keeps its file, whose path names it, and is neither renamed nor removed. Wherever this repository refers to a moved result (a consumer, a record, an issue), it names the repository, the full commit SHA and the path of its external unit, with its identifier; a branch, a tag or a shortened SHA does not identify it.

The rules of `retain` stay:

- **Only the maintainer moves a result out.** As for placing a result into `retain` and moving a result that has a retain record ([Before 0.1](#before-01)), the move is the maintainer's decision. The pull request that makes it changes an existing unit of `governance/units/`, which condition 5 of [Before 0.1](#before-01) does not allow a delegated pull request, so it needs the maintainer's own approval, or, for an experiment archived in this repository, the maintainer's decision on a list ([Archived in this repository](#archived-in-this-repository)).
- **The record is kept, not re-evaluated.** An external unit keeps the status and the evidence its record had at `last-revision`: its retain record ([Retained results](#retained-results)), with its claims and their statuses, moves with it unchanged, and is then found at `path` in `commit`. The event `assess` of [Lifecycle and authority](#lifecycle-and-authority) is not applied to it. The `placement report` still lists the unit; as its experiment is gone, it reads no evidence of it from this repository, and the gaps it lists say what this repository holds, not a new assessment of the result. Placing the result in any other destination starts again from incubation by any route of [Incubation](#incubation), of which the moved record may be a trial; the result is assessed at the revision of this repository that places it, like any result.
- **Its evidence is about the external commit.** Evidence is tied to a revision ([Validity](#validity)), and that rule is unchanged. After the move, the evidence that went with the result is evidence about `commit` of `repository`, not about a revision of this repository: it binds to no revision here, `last-revision` included, so no assessment made at a revision of this repository counts it as support, and no later revision of this repository makes it current. What this repository checked ends at `last-revision`. A later commit of the external repository is another result, not the one the external unit refers to.

The pull request that moves a result removes `experiments/<experiment>/`, adds the field `external` to the unit of every result of that experiment, and updates the consumers of the experiment in this repository, in that one change. It shows the CI run at `last-revision`, and that the files at `path` in `commit` are those of `experiments/<experiment>/` at `last-revision`, or lists each difference. `scripts/placement-collect.py` stops on an `external` field that does not have exactly the four fields above, a `commit` or `last-revision` that is not a full commit SHA, a `repository` that is not `<owner>/<name>`, a `path` that is absolute or has an empty, `.` or `..` component, and an external unit with a destination other than `retain` that is not in the form of [Archived in this repository](#archived-in-this-repository); `scripts/lint-experiments.py` reports `E-unit` for an external unit whose experiment is still under `experiments/`, as it does for any other unit whose experiment has no directory. That `commit` exists in `repository` and holds the result at `path`, and that `last-revision` is a commit of `main` at which the check passed, are not checked, since neither is in this repository at the revision: the reviewer of the pull request confirms them, and this is a recorded process rule. The machine form does not model external units: in `Governance.Lifecycle`, `assess` is allowed from retained, and the rule that it is not applied to an external unit is prose.

## Archived in this repository

An experiment that has no consumer outside this repository may be archived in this repository itself, as the maintainer decided for the retirement of `experiments/` ([Adopt a Lean-first Evident / Evidentc architecture](https://github.com/kamiazya/takakazu/issues/604)). Its consumers inside this repository (another experiment, a test suite, a module of `Evident` or `Evidentc`, a script, a workflow or a document that uses its files or names it) are updated in the same pull request, so that nothing maintained here needs its files afterwards. Its units keep their destinations, whatever they are, and become external units ([Moved to an external research repository](#moved-to-an-external-research-repository)) in one form:

- `repository` is this repository;
- `commit` and `last-revision` are the same commit: the last commit of `main` before the pull request at which the experiment's `check.sh` passed in the `experiments` workflow;
- `path` is `experiments/<experiment>`.

The record is then the experiment as it is at that commit, reproducible from it. The pull request that archives the experiment removes `experiments/<experiment>/`, adds the field `external` to the unit of every result of that experiment, and updates the consumers in this repository, in that one change. It shows the CI run at `commit`, and that the files of `experiments/<experiment>/` that it removes are those at `commit`, or lists each difference with the commit that made it. The record is kept, not re-evaluated, and its evidence is about `commit`, as for any external unit: the unit keeps the status and the evidence its experiment had at `commit` (its manifests and their claims, and for a unit with the destination `retain` its retain record), found at `path` in `commit`. Its experiment's package is gone, so its dependency closure is not read either: for a destination with a dependency-closure criterion (`evidentc-core`, `evident-std-core`, `shared-math`), that criterion gets no evidence and stays unknown, never met, and the unit is archived like any other.

An experiment may also have a unit whose owner is not the experiment itself (a result of it already placed in `Evident`, `Evidentc` or a test suite). Such a unit is not archived: the result is maintained where it is placed. The pull request that archives the experiment removes only that unit's key `experiment` (and its key `manifests`), so that it is read with the evidence of its owner from then on ([Result units](#result-units)), and adds `external` to the experiment's other units as above. Its modules and theorems do not change, and the owner must already hold them: a unit whose modules are still in the experiment's own package is not of this kind.

**Approval.** Archiving is the maintainer's decision, as moving a result out is. The maintainer may decide it for a list of experiments at once, recorded on an issue. For a pull request that archives one experiment of such a list, that decision takes the place of the maintainer's own approval that [Moved to an external research repository](#moved-to-an-external-research-repository) and [Before 0.1](#before-01) otherwise require for a change to an existing unit. The pull request merges after CI passes and after a review by an independent reviewer as in condition 2 of [Before 0.1](#before-01). The reviewer confirms these four things, and the review comment says so:
- the four fields above, `commit` among them as the last commit at which the check passed;
- that the experiment is on the list;
- that it has no consumer outside this repository, and that the pull request updates those inside;
- that its units change only by the added field `external`, and a unit owned elsewhere only by the removed keys `experiment` and `manifests`.

An experiment that is not on such a list needs the maintainer's own approval, as in the section above.

`scripts/placement-collect.py` stops on an external unit whose destinations are other than the one destination `retain`, when its `commit` is not its `last-revision` or its `path` is not `experiments/<experiment>`. The collector does not check three things: that `repository` names this repository, that the experiment has no consumer, and that `commit` is the last commit of `main` at which its check passed. The reviewer confirms them, and this is a recorded process rule.

## Review checklist

A pull request that moves a result, or places one directly, shows:

1. the result's identifier and the revision assessed;
2. the destination and whether the admission is direct or by incubation, and for incubation the experiment the result moves from or its incubation record ([Incubation](#incubation));
3. the assessment under the current policy version, with no gap, and the evidence snapshot it used;
4. the approval record, current for that revision, destination, policy and evidence;
5. that the moved files are those of the approved revision, and that consumers are updated in the same pull request;
6. that the destination's dependency boundary still holds after the move (computed, not declared);
7. the license of the moved files, relicensed where the destination's license differs (for example MIT OR Apache-2.0 in `Evident`), with the author's agreement;
8. what stays behind: the experiment, a retain record, or nothing.

A pull request that changes this policy shows the criteria it adds, retires or rewords, and which current assessments change under it.

## Trust boundaries

The policy is only as good as its inputs. The machine form decides eligibility from the facts it is given; it does not establish that those facts are true of the repository. What collectors, tools, CI and people report is trusted to the extent stated:

- a mechanical fact is trusted as far as the tool that computed it (Lean's kernel and the reported axioms for a proof; the collector for a dependency closure);
- an empirical fact is trusted as far as its record of tools, platform and counts;
- an attestation is trusted as far as the identity and authority of the person, which GitHub's review and permissions establish.

A result is never trusted because it is in a destination: admitted results are reassessed when the policy or their evidence changes.

The collector (`scripts/placement-collect.py`) is where repository facts and CI facts enter the machine form. It never decides a placement; every verdict comes from `assess`. What it can get wrong is what it reads, so every reading that is incomplete or out of date is reported as a problem and turns into an incomplete closure or invalid evidence, never into the absence of an edge or of a claim:

| Input | What is read | Trusted as far as | Reported as a problem |
| --- | --- | --- | --- |
| Revision | `git rev-parse HEAD` | git | a change in the working tree to any input file |
| `lakefile.toml` | name, targets, requires (path or git), libraries, executables | the file, at the revision | any other key, a `lakefile.lean` |
| `lake-manifest.json` | the locked direct and inherited packages | agreement with `lakefile.toml` | a manifest that disagrees (stale) or is missing; the package then leaves every graph |
| Lean imports | the header of every module reachable from a library or executable root, or from a module that a library's `globs` select (every file under the library's directory) | the file, at the revision | an import of no known package, of a package not required, or of a module with no file |
| Git packages (mathlib and its dependencies) | nothing: they are not in the repository | the manifest | none; the package that requires one is taken to reach every inherited git package, which can only add edges |
| `Cargo.toml`, `Cargo.lock` | normal, dev and build dependencies, kept apart | the files, at the revision | a missing lock, or a lock without a direct dependency |
| CI evidence | the outcome of each `check.sh`, its axiom reports and its claim manifests, from the `experiments` workflow (for a unit owned by a test suite, from the job of that suite; for a unit owned by a module of a library without an experiment, from the job `library`, whose axiom report is read by the names it prints) | the workflow at the commit it names | evidence from another commit (it then does not bind), missing or mismatched axiom reports (for the library suite, a report of no theorem or of one theorem twice, or a theorem of the unit with no report), a missing manifest |
| Claim manifests in the repository | the claims of a manifest that a unit names outside `out/`; a proven claim whose evidence mentions an axiom, `Lean.ofReduceBool`, `sorryAx` or `Lean.trustCompiler` is read as unknown | the file, at the revision; the axioms only as far as its evidence text names them, since a manifest has no field for them | a manifest that is missing or has no list of claims |
| `tested-claims.txt` | `record` lines and passthroughs (`@<experiment>`) | the file, at the revision | none: a line of another form adds no edge. These edges are evidence records and passthroughs, read by no closure rule and turned into no evidence |
| `ci.json` | the `lake-dependencies` of each experiment | the file, at the revision | a file that is not JSON. These edges are CI caches, read by no closure rule |
| `governance/units/` | the units, one file `governance/units/<group>/<name>.json` per unit `<group>/<name>`, read in the order of their names: their owners, destinations, modules, theorems and manifests, and the provenance of an external unit ([Moved to an external research repository](#moved-to-an-external-research-repository), [Archived in this repository](#archived-in-this-repository)); a module is read in the one package that holds it, the experiment's package or a package it requires directly by path | the files, at the revision | a module that none of these packages holds, or more than one; a theorem not declared in its modules. A unit owned by a module of `Evident` or `Evidentc` without an experiment is read in that library's package instead, and its closure includes that package. An owner that is none of the forms of [Result units](#result-units) (a module or module directory of `Evident` or `Evidentc` that holds every module of the unit, a test suite `tests/<suite>` with its `check.sh`, the unit's own experiment, or `archive` exactly for an external unit), a unit without an experiment whose owner is neither a test suite nor a module of `Evident` or `Evidentc`, and such a unit owned by a module that has the key `manifests`, or when `tests/library/check.sh` is missing, stop the collector. A file that does not parse, is not in the format `json.dumps(unit, indent=1, ensure_ascii=False)` with a final newline, or is not the file of the unit it holds, anything else under `governance/units/`, a `governance/units.json`, a unit with unknown keys, and an external unit whose provenance is malformed stop the collector |
| Approvals | fenced `placement-approval` blocks in reviews and comments | GitHub's record of the author and the commit | an author who is not an owner, member or collaborator; a review on another commit. Not wired into CI: on a pull request the revision is the merge commit, not the head a review approves, so the workflow passes no approvals |

Edges have kinds: Lake requires (path and git) and Lean imports are dependencies; Cargo edges are recorded but read by no closure rule; evidence records, passthroughs of tested claims and CI caches are not dependencies. The units that can be placed, and the destinations each is assessed for, are listed in `governance/units/`; those destinations are proposals of where to assess a unit, not assessments and not decisions; the closure of a unit that is a set of modules starts from their imports, from the packages other than the experiment's package that hold them and from the Lake requirements of its experiment's package.

## Machine form

The package `governance/` holds the policy as Lean data (`Governance.Policy`) and its vocabulary as types (`Governance.Model`). It depends on Lean core and `evident` only, and neither evidentc nor `evident` depends on it. Its well-formedness (unique criterion identifiers, a mandatory requirement and an accepted status for every requirement, every criterion classified exactly once for every destination) is a theorem proven by `decide` (`V7.policy_wellFormed`).

`governance/check.sh` builds the package and compares these parts of this document with the data:

- the Admission column of the table of [Destinations](#destinations);
- the table of [Criteria](#criteria): every identifier and its statement;
- the table of [Applicability](#applicability): every cell;
- the list of [How a requirement is met](#how-a-requirement-is-met): which criteria are of which kind. A requirement is of a kind only when it accepts exactly the classes and statuses of that kind, and a requirement of no kind fails the check. Those classes and statuses are transcribed from the list into `kind` in `governance/PolicyTable.lean`; the check compares the membership of each kind, not the sentence that defines it;
- the assurance table after that list: the statuses for every destination.

Changing one of these without the data, or the data without them, fails the check. The rest of this document (the explanations, the definitions of the kinds, the reasons for `n/a`, evidence validity, the assessment rules, the lifecycle) is prose that the check does not read.

The checker is `Governance.Evaluate`: a total Boolean computation that, given the policy, a request (the result, its revision, the destination, the scope, the evidence snapshot and the evidence) and the approvals, computes each requirement's state, the gaps with the evidence that bears on them, the structural problems and the outcome. What these mean is stated separately as propositions (`Governance.Spec`), and the checker is proven against them, without `sorry` and with no axioms beyond Lean's `propext`, `Classical.choice` and `Quot.sound` (`check.sh` prints them for every theorem):

| Property | Theorems |
| --- | --- |
| Soundness and completeness: eligible exactly when the request is well posed and every mandatory requirement is satisfied | `Request.outcome_eligible_iff`, `Request.structural_eq_nil_iff` |
| The reason of every gap is the one of [Assessment](#assessment) | `Request.judge_none_iff`, `Request.judge_invalidEvidence_iff`, `Request.judge_unknown_iff`, `Request.judge_refuted_iff`, `Request.judge_conflicting_iff`, `Request.judge_insufficient_iff` |
| The precedence of the outcome | `Request.outcomeOf_invalid_iff`, `Request.outcomeOf_conflicting_iff`, `Request.outcomeOf_refuted_iff`, `Request.outcomeOf_insufficient_iff` |
| Gap exactness: a gap per unmet requirement, with exactly the evidence that bears on it | `Request.mem_gapsOf`, `Request.mem_gapEvidence_invalid`, `Request.mem_gapEvidence_valid` |
| Non-compensation and conflict safety: one unmet requirement prevents eligibility, conflicting or stale evidence is never resolved by other evidence | `Request.not_eligible_of_unsatisfied`, `Request.outcome_of_conflicting`, `Request.outcome_of_stale` |
| Determinism: the assessment does not depend on the order of the evidence, and observations never change it | `Request.assess_reorder`, `Request.outcome_observations`, `Request.gaps_observations` |
| Composition by conjunction, and no vacuous admission | `Request.gapsOf_append`, `Request.requirementsIn_ne_nil_of_eligible` |
| Version binding: an eligible result rests on evidence about this result and revision, and an approval is current only for exactly what was assessed | `Request.fresh_of_eligible`, `Request.currentFor_iff`, `Request.not_currentFor_of_revision`, `Request.not_currentFor_of_policy`, `Request.not_currentFor_of_not_eligible` |
| The dependency closure: the check passes exactly when every package reachable from the roots is listed and allowed, and it terminates on every graph, cycles included | `Closure.check_ok_iff`, `Closure.mem_closure`, `Closure.closure_isSome`, `Closure.check_ne_failure` |
| The closure rules of the shared cores: an experiment that requires only the destination's own package is allowed; mathlib, another experiment, the other core's package, or a requirement of the own package beyond the boundary is forbidden. Shared mathematics allows mathlib and `evident`, and forbids `evidentc`, also when `evident` would reach it | `Closure.Example.evidentcCore_allows_evidentc`, `Closure.Example.evidentcCore_forbids_mathlib`, `Closure.Example.evidentcCore_forbids_experiment`, `Closure.Example.evidentcCore_forbids_through_evidentc`, `Closure.Example.evidentStdCore_allows_evident`, `Closure.Example.evidentStdCore_forbids_evidentc`, `Closure.Example.sharedMath_allows_mathlib_and_evident`, `Closure.Example.sharedMath_forbids_evidentc`, `Closure.Example.sharedMath_forbids_through_evident` |

The command `lake exe assess [--summary] FILE` (in `governance/`, `-` for standard input) evaluates one JSON document against the compiled policy, never a policy read from its input, and writes its report as canonical JSON (object keys in order, no whitespace, lists in a fixed order), or a human summary with `--summary`. It reads nothing else and changes nothing. The document's `schema` field selects what it is:

- `takakazu.placement.assessment-request/1`: the result, its revision, the destination, the scope, the evidence snapshot, the evidence (each with its identifier, subject, revision, claim, class, direction, status, scope, source and validation), and optionally observations, approval records and the authorized actors. The report, `takakazu.placement.assessment/1`, gives the policy version and digest, the evidence with its sources, each criterion with its state, the gaps, the structural problems, the observations, whether each approval is current, and the outcome.
- `takakazu.placement.dependency-graph/1`: the destination, the roots and every package with what it requires. The report, `takakazu.placement.dependency-closure/1`, gives the verdict (allowed, forbidden, or incomplete when a reachable package has no entry) and the packages that cause it.

An approval is current, in the report, when it is bound to the eligible assessment as [Lifecycle and authority](#lifecycle-and-authority) requires. What else the pull request that carries it changes (the policy, the evaluator, the evidence of another result) is not an input of the command; the review of that pull request checks it. Nor are the conditions of [Before 0.1](#before-01) (CI, the review, the stated gaps): the command reports an approval by an agent as not current, and the review of the pull request checks those conditions against the gaps of the report.

An unknown schema, an unknown field and an unknown value fail closed. The exit status is 0 when the result is eligible (or the closure allowed), 1 for a valid assessment with gaps (or a forbidden closure), and 2 for invalid input, an invalid assessment, an incomplete graph or any other failure. A report of the whole repository lists gaps without failing a pull request that does not move a result.

The `experiments` workflow uploads the evidence of every experiment's check, and its `placement-report` job runs `scripts/placement-collect.py report` on that evidence: it assesses every unit of `governance/units/` for each of its destinations and checks the dependency closure of every experiment package for each destination with a closure rule. The report (`report.json` and `report.md`, also in the job summary and the job log) lists gaps without failing, and the job is not a required check, so a pull request that moves no result is never blocked by it.

`check.sh` runs the command on the results assessed by hand in `governance/records/` (the fixtures in `governance/checks/fixtures/`) and requires the same state for every criterion and the same outcome, and runs negative controls that must each fail for their intended reason: missing evidence, tested where proven is required, refutation, conflict, a scope or revision mismatch, unverified evidence, duplicate identifiers, an unknown claim, stale or unauthorized approvals, unknown schemas and fields, dependency cycles, an incomplete graph, mathlib or another experiment beside the own package of a shared core, `evidentc` for shared mathematics (directly or through `evident`), and policies with an empty, duplicated or unsatisfiable destination; an experiment that requires only the own package of a shared core, or mathlib and `evident` for shared mathematics, must be allowed. It also runs the collector on the repository, requiring every package to be read completely and the closures of the hand assessments to come out the same, and on small repositories built for each case, with negative controls that must each be caught: a stale manifest, a changed input (which makes every closure through its package incomplete), an unresolved import, an incomplete package required by another, an inherited git package that the destination does not allow, an import of a package not required, a module of a unit that neither its experiment's package nor a package that package requires directly by path holds, or that two of them hold, an owner that does not hold the unit (another experiment, an unknown form, a module with no file or not holding the unit's modules, a test suite without `check.sh`, `archive` for a unit that was not moved out) or a unit with no experiment and an owner that is neither a test suite nor a module of a library, an envelope of a test suite's evidence that names another suite or no suite, missing evidence of a test suite, for a unit owned by a module of a library without an experiment (which must be read in that library's package, with its closure, a test of its check and a proof from the library suite's axiom report) missing or other evidence of the library suite, a failed check, an axiom report without the unit's theorem or with a theorem twice, `Lean.ofReduceBool` in its report, the key `manifests` and a missing `tests/library/check.sh`, an unknown lakefile key, a `lakefile.lean`, a missing `Cargo.lock`, CI evidence from another commit or of a failed check, an axiom outside the allowed set (`Lean.ofReduceBool` among them), missing axiom reports or manifests, axiom reports of no theorem, approvals from an outside author or on another commit, and failures of the collection itself.
