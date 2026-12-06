# Experiment acceptance policy

Version 0.3.0

This is the single normative policy for research acceptance: which changes to `experiments/` may be accepted on `main` by a decision that CI computes, and what that decision requires. The hypotheses, the baseline and the threats T1 to T13 that it refers to are in the [plan](experiment-acceptance-plan.md); the replay of the classifier is in the [replay report](experiment-acceptance-replay.md). Rationale is in section 10 only.

**Version 0.3.0 is report-only.** Its decision blocks nothing and merges nothing, and no check, ruleset or permission depends on it; every change merges under the existing rules. Making the decision required, or letting it merge, is a separately authorized configuration change (section 9). The policy does not claim to be sound: that is what hypotheses H3, H4 and H4b of the plan test.

## 1. Terms

- **Change**: the difference between the base and the head of a pull request. **Head**: the head commit. **Base**: the unique merge base of the target branch and the head. A change with no merge base, or with more than one, has no base and is class X.
- **Experiment**: a directory `experiments/<name>/`. **New**: no directory of that name exists at the base. **Existing**: one does.
- **Unit**: the object that one file of the registry `governance/units/` holds: the unit `<experiment>/<name>` is the file `governance/units/<experiment>/<name>.json`.
- **Trusted side**: code and configuration read from the base, which reads the head as data and does not execute it. **Untrusted run**: any execution of code of the head (`check.sh`, generators, build scripts, Lean elaboration of the head's sources), and every file, log, artifact, status and exit code it produces.
- **Unknown**: a fact that the trusted side could not establish, whatever the cause (missing, unreadable, malformed, ambiguous, not yet implemented).
- **Separate authorization**: the route every change takes today: review and merge by a person entitled to it, under the rules of the repository. An agent does not authorize its own change.

## 2. Decision

A change is **eligible** when its class is N or R (section 3) and every requirement of section 5 that applies to it (section 6) is met. In every other case it is **not eligible** and needs separate authorization. In particular:

1. Unknown is unmet. A requirement whose fact is unknown is not met, and an applicability that is unknown means the requirement applies.
2. No compensation. No requirement is offset by another, by a count of met requirements, or by a statement of the author.
3. No self-attestation. A success flag, an artifact, a label, a commit message or the exit status of `check.sh` is an output of the untrusted run. It is evidence only where a requirement names it, and then only together with the fact that the trusted side establishes.
4. A positive research outcome is not a requirement. A supported, a refuted and an inconclusive hypothesis are equally eligible. A failed required check, a missing mandatory observation and a claim that cannot be verified are not research outcomes; they are unmet requirements.
5. Not eligible is not a verdict on the research. It says that this route does not decide the change.

Acceptance is not placement. An eligible change enters `experiments/` on `main` and nothing else follows from it: no result moves to a destination, no unit is assessed, approved or admitted, and the [placement policy](placement-policy.md) and its approvals apply unchanged. The destinations that a unit names are proposals of where to assess it.

## 3. Change classes and the classifier

Every change has exactly one class.

| Class | Change | Route |
|---|---|---|
| N | One new experiment, its package unit, and units of sets of its modules | Eligible when the requirements are met |
| R | One added unit of an existing experiment, and nothing else | Eligible when the requirements are met |
| S | An evidence-strengthening edit of one existing experiment | Not defined in this version: no change has class S (section 3.4) |
| X | Anything else, and anything that could not be read | Separate authorization, always |

### 3.1 Input and output

The classifier reads these things, as data, and nothing else:

1. the merge bases of the target and the head (all of them);
2. the list of changed paths between the base and the head with rename detection, each with its status (added, modified, removed, renamed, copied, type changed) and its file modes before and after;
3. the names of the directories under `experiments/` at the base, and the `ci.json` and `lakefile.toml` directly in each;
4. the bytes, at the head, of each file that the change adds under `governance/units/`;
5. the bytes of this policy at the base, for its digest only.

It reads them from git objects. Its result holds for a repository whose objects and history are the real ones, and it excludes what would make them differ: every git command runs without the caller's `GIT_*` variables and without user or system configuration, replace references are ignored, and a shallow repository or one with a grafts file is class X. The configuration and the object store of the evaluating clone itself belong to the trusted side (section 4).

It prints one JSON object with the class, the reason, every rule that fired, for class N or R the experiment and the added units, the base, the head and the digest of the policy at the base (null when the base has no policy; a decision of section 5 needs a digest, a classification does not). Its exit status is 0 when it classified the change, whatever the class; 1 on an error inside the classifier, with a JSON object of class X and reason `X-input`; 2 on a usage error, with no JSON. A caller treats everything other than status 0 with a JSON object it can parse as class X.

### 3.2 Protected experiments

An experiment is **protected** when something outside its directory depends on its content, so that its path does not isolate it. A change to a path under a protected experiment, a unit of one, and a new experiment under the name of one are class X. Two sets are protected:

1. **Required experiments, computed from the base.** Every experiment that an experiment of the base names in `lake-dependencies` of its `ci.json`, or in the `path` of a `require` of its `lakefile.toml`. If one of those files cannot be read, the class is X.
2. **Listed experiments**, protected for a reason that those files do not show (plan, section 2.3): they are the evaluator of the placement policy, write or feed a released crate, hold committed records that are evidence for others, or are read by another experiment's check:

`placement-policy`, `evident-kernels`, `integer-prng`, `chip-word`, `xoshiro128-output`, `xoshiro128-state`, `bounded-u32`, `crc16`, `gpu-conformance`, `reference-realization`, `exp-f32`.

The list is part of this policy; changing it is a change of the policy. The maintainer confirmed the list and the computed set as they stand for version 0.2.0. A dependency of the second kind that arises later (a check that reads another experiment's files) is not seen by the first set and needs the list to be extended.

### 3.3 Procedure

Apply every rule below to the input. Each rule that fires is reported. If one or more X rules fired, the class is X and the reason is the first of them in the order of the table. If none fired, the class is N or R by the last three rows. If the input could not be read, or no rule recognizes the change, the class is X.

**The allowed edit of the registry `governance/units/`.** A change to the registry only adds files: every changed path under `governance/units/` is added, as a regular file of mode 100644, and no file of the registry that exists at the base is modified, removed, renamed or changes mode. Each added file holds one JSON object, the added unit; a key given twice, a number that is not an integer (`1.5`, `1e999`, `NaN`), text that is not UTF-8 or a value that is not an object makes the file malformed. Each added file is in the format of the repository: the text is exactly `json.dumps(value, indent=1, ensure_ascii=False)` of Python and a final newline. The path of the file is `governance/units/<unit>.json`, where `<unit>` is the value of its member `unit`, so that two units never share a file and no added unit has the name of a unit of the base or of another added unit. Together these mean that the change of the registry is the added units and nothing else. No string of an added object, key or value, has a control, format, surrogate or line-separator character (Unicode categories Cc, Cf, Cs, Zl, Zp). Each added object has:

| Member | Required | Value |
|---|---|---|
| `experiment` | yes | the name of the experiment |
| `unit` | yes | `<experiment>/package` when there is no `modules`; `<experiment>/<name>` with another name when there is; the file that holds the object is `governance/units/<unit>.json` |
| `destinations` | yes | a non-empty list of distinct names among `evidentc-core`, `evident-std-core`, `shared-math`, `model-kernel`, `test-infrastructure`, `external-integration`, `retain` |
| `scope` | yes | text, not blank, at most 2000 characters (one line, by the rule on characters) |
| `manifests` | no | a list of distinct paths of the form `out/<...>.json`, inside the experiment |
| `modules`, `theorems` | no, together | non-empty lists of distinct Lean names |

No other member is allowed. Which added objects a class allows:

- **Class N.** Exactly one *package unit* of the new experiment: `experiment` is the new experiment, `unit` is `<experiment>/package`, no `modules` and no `theorems`. Besides it, zero or more *module units* of the same new experiment: `experiment` is the new experiment, `unit` is `<experiment>/<name>` with a name other than `package`, and `modules` and `theorems` present. Every added object is one of these, each has the shape of the table and is in its own file. A module unit of any other experiment, existing or not, a second package unit, a module unit without the package unit, and a malformed one make the change class X.
- **Class R.** Exactly one added object, a unit of an existing experiment that is not protected: its package unit when it has none, or a set of modules.

**Rules.**

| Rule | Fires when | Class |
|---|---|---|
| `X-input` | A revision, the diff or a tree could not be read; there is no merge base or more than one; the repository is shallow or has a grafts file; an error inside the classifier; or no rule recognizes the change | X |
| `X-empty` | No path changed | X |
| `X-status-unknown` | A status is none of added, modified, removed, renamed, copied, type changed | X |
| `X-type-changed` | The type of a path changed | X |
| `X-submodule` | A path is a submodule, before or after | X |
| `X-symlink` | A path is a symbolic link, before or after | X |
| `X-mode` | A path is not a regular file (mode other than 100644 and 100755) | X |
| `X-renamed` | A path is renamed or copied (both of its paths are also located by the rules below) | X |
| `X-removed` | A path is removed | X |
| `X-path-workflow` | A path under `.github/` | X |
| `X-path-scripts` | A path under `scripts/` | X |
| `X-path-crates` | A path under `crates/` | X |
| `X-path-core` | A path under `Evidentc/` or `std/`, or `Evidentc.lean` | X |
| `X-path-governance` | A path under `governance/` outside `governance/units/` (`governance/units.json` among them) | X |
| `X-path-other` | Any other path that is not under `experiments/<name>/`: the root files, `docs/` (this policy and the placement policy among them), a file directly under `experiments/` | X |
| `X-base-dependencies` | A `ci.json` or `lakefile.toml` of an experiment of the base could not be read for the required experiments | X |
| `X-protected` | A path under a protected experiment, or under a new directory with the name of one | X |
| `X-existing` | A path under an existing experiment, whatever its status | X |
| `X-path-form` | Under a new experiment: a name that is not lowercase letters and digits in groups joined by single hyphens; a path component outside `[A-Za-z0-9_][A-Za-z0-9._+-]*` other than `.gitignore`; a component `out` or `target` | X |
| `X-many-experiments` | Paths under more than one new experiment | X |
| `X-units-status` | A file is added under `governance/units/` with a mode other than 100644 | X |
| `X-units-malformed` | A file added under `governance/units/` could not be read or is malformed | X |
| `X-units-format` | A file added under `governance/units/` is not in the format of the repository | X |
| `X-units-other-unit` | A path under `governance/units/` that is not added: a unit of the base is changed (the order of its members included), removed, renamed or changes mode | X |
| `X-units-many` | More than one unit is added and no new experiment is added (only class N adds more than one) | X |
| `X-units-field` | An added unit has a member or a value that the table above does not allow, or its file is not `governance/units/<unit>.json` | X |
| `X-units-protected` | An added unit is of a protected experiment | X |
| `X-units-unknown-experiment` | No new experiment, and the added unit is of no experiment of the base | X |
| `X-units-mismatch` | A new experiment, and an added unit is of another experiment, or the added units do not include exactly one without `modules` | X |
| `X-new-unregistered` | A new experiment, and no path under `governance/units/` changes | X |
| `X-new-incomplete` | The new experiment adds no `check.sh` or no `README.md` directly in its directory | X |
| `N-new-experiment` | No X rule fired, and every changed path other than the registry is added under one new experiment | N |
| `N-registration` | Reported with `N-new-experiment`: the added units are its package unit and units of sets of its modules | N |
| `R-registration` | No X rule fired, the added file of the registry is the only changed path, and its unit is of an existing experiment | R |

So class N is: regular files added under one new directory `experiments/<name>/`, a `check.sh` and a `README.md` among them, the one added package unit of `<name>` and any added units of sets of modules of `<name>`, each in its own file; no path modified, removed, renamed or linked anywhere.

### 3.4 Class S is not defined in this version

The plan proposed class S for an edit of one existing experiment that removes no theorem, claim, control or check. This version defines no such class: every change under an existing experiment is `X-existing`.

The reason is that no definition over the classifier's input is both safe and useful. A modified file cannot be judged from its path. Restricting S to added files admits almost nothing, because an added file has no effect until an existing file imports or runs it. Restricting S to added lines is unsafe: one added line can end a `check.sh` early, add an axiom, shadow a definition, widen an allowance of the axiom check or mark a claim as unrecorded. Deciding that an edited statement is not weaker is T3, which is not decidable. A later version may define S on facts that the trusted side compares between the base and the head (for example: every file that holds a listed theorem is unchanged byte for byte, and the lists of theorems, claims, controls and check steps of the head contain those of the base); that needs an evaluator of those facts, and its own controls.

A consequence: an evidence-strengthening edit, which the question lists as a change that the route should accept, is not accepted by this version. It takes separate authorization like every class X. Accepting that for this version, or requiring S before the route is used, is the maintainer's decision.

Until S is defined, every path under an existing experiment is class X whether the experiment is protected or not. Protection adds two things: a unit of a protected experiment cannot be registered by class R, and a new experiment cannot take a name that existing code already requires. A version that defines S must revisit both sets of section 3.2.

### 3.5 What the classifier does not establish

The classifier reads paths, statuses, modes and the JSON files that the change adds under `governance/units/`. It reads no Lean source, no `check.sh`, no claim, no manifest and no `ci.json`; it runs nothing; it reads no result of a check. A class N says where a change is and that the registry edit has the allowed shape. It does not say that the experiment verifies anything, that its units name what the experiment contains (the classifier does not check that the `modules` and `theorems` of a module unit exist; module names are resolved inside `experiments/<name>/`, and whether they exist and are stated is for A-binding and the placement collector), that it has no dependency outside its directory, or that its content is honest. Those are requirements of section 5.

## 4. Where the deciding code runs

The classifier, the evaluator of the requirements, this policy and every configuration they read are taken from the base, never from the head. They read the head as data (through git objects or the platform's API) and never check out, import, source or execute it in the context that decides or that holds a credential. Checks that must execute code of the head run as an untrusted run, with no secret and no write permission, under limits that the base defines; what they produce is untrusted input to the trusted side. The trusted side restores no cache that an untrusted run wrote. A change to the classifier, the evaluator, this policy or their configuration is class X by section 3 and takes effect for later changes only after it is on the base.

This section is a requirement on any implementation. The classifier is run from a checkout of the base and is not a step of any `check.sh`, because a `check.sh` is run from the head.

## 5. Mandatory requirements

"Established by" says who must establish the fact: **T**, the trusted side from the base, reading data; **T+P**, the trusted side reading the platform's record of runs; **T(U)**, the trusted side by checking the output of an untrusted run against something the run could not choose (a base-defined step, a recomputation, a second run). The exit status or word of an untrusted run alone establishes nothing. In every row, unknown is unmet.

| Id | Fact required | Established by | Threat |
|---|---|---|---|
| A-class | The class is N or R, computed by the classifier of the base | T | T8 |
| A-revision | The decision names the base and the head by commit; the head is unchanged since; the target branch tip at merge is the base that was evaluated, or the candidate that merges is itself evaluated | T+P | T12, T13 |
| A-checks | Every run that the base's workflow defines for this head concluded with success: none failed, was skipped, cancelled, timed out or is missing; the job of the new experiment exists among them (N) | T+P | T10 |
| A-run | The experiment's check was started by a base-defined step, with base-defined time limit, and the shared steps that apply (axiom check, verification of tested claims and its negative control, comparison of generated files) are present in `check.sh` as the base's lint reads it | T, for the structure only | T1, T2 |
| A-axioms | Each theorem that a unit or a proven claim names exists, and its axiom report, produced by a base-defined step with base-defined allowances, lists only allowed axioms; `sorryAx` never; native evaluation only for theorems the base's rules allow | T(U) | T5 |
| A-binding | Every claim of status `proven` names a theorem that A-axioms covers; every claim has one of the statuses proven, tested, assumed, unknown, refuted, a scope and evidence; a tested claim has a rule and a recorded observation | T(U) | T4, structure only |
| A-observed | Each value that a tested claim states (tool version, platform, count of inputs, mutants, mismatches) equals what a base-defined step observed in this run; the negative control of the verification fails as it must | T(U) | T6, re-observable part |
| A-reproducible | Two runs of the check from a clean checkout of the head, with the pinned toolchains of the base, produce the same manifests and the same generated files | T(U) | T6 |
| A-oracle | Each generated target has an oracle that does not come from the generator under test (a compiler or validator, vectors from an independent reference) and a negative control that the check shows to fail (a mutant, a changed count) | T, for presence; T(U), for the outcome | T1 |
| A-generated | Every committed file that a generator writes equals the generator's output; no file under `crates/` or of another experiment is written | T (by class), T(U) | T9 |
| A-closure | The dependency closure of the experiment, read by the base's collector, is complete and inside: the root package, `std/`, experiments of the base, and external packages at the revisions that the base's manifests already pin. An input the collector could not read, a dependency added at run time and a new external package are unmet | T | T7 |
| A-license | Files that are copied into or linked with generated output carry the license identifier that `AGENTS.md` requires; no file of third-party origin and no new third-party dependency is added | T | — |
| A-existing | No existing file changes (by class), and the checks of every other experiment pass on the evaluated revision | T, T+P | T2, T9 |
| A-resources | `ci.json` has only keys and tools that the base knows; `timeout-minutes` at most 60; no `exhaustive-args` and no `cache-lake-packages`; at most 64 files and 1 MiB in the experiment; one job | T | T11 |
| A-record | `README.md` exists; the research question, the result as supported, refuted or inconclusive, the scope and the limitations are recorded; a refuted or inconclusive result is recorded as such, not removed | T, for presence only; whether the record is honest is not decided (section 8) | — |
| A-environment | Every tested claim is scoped to the environment its record names. No claim of status `tested` rests on an observation that the run did not make and that the trusted side cannot repeat (section 8) | T(U) | T6 |

A-resources fixes the bounds of this version; the maintainer confirmed them for version 0.2.0 as the starting values. They are not raised to admit an existing experiment that exceeds them; the baseline over the existing experiments (H4 of the plan) records those.

**Research plan and result records.** A change may add, inside its experiment: a plan written before the result (question, hypotheses, what would support or refute each, method), and the record of the result (`README.md`, claims manifests produced by the run, `tested-claims.txt`, a counterexample, a statement that the result is inconclusive and why). A plan outside the experiment (under `docs/`) is class X. A record of a run that left no machine-checked observation gives its claim the status `unknown`, as `AGENTS.md` requires. No record of approval, assessment or placement is added by an eligible change (`governance/records/` is class X).

**Decision record.** A decision states: this policy's version and digest; the digest of the classifier and evaluator that computed it; the base and head commits; the class with every rule that fired; each requirement as met, unmet, unknown or not applicable, with its reason; the conclusions of the runs read; and the identity of the evidence read. The digest of the policy is the SHA-256 of the bytes of `docs/experiment-acceptance-policy.md` at the base, written `sha256:<hex>` (`git show <base>:docs/experiment-acceptance-policy.md | sha256sum`); the working tree and the head are never its source. A base without this policy gives no digest, and then no decision. The version is the line `Version` at the top; any change of normative text changes the version.

## 6. Applicability by kind of experiment

The kind is a set, computed by the trusted side from the files of the experiment at the head, the added units and the claims of the run's manifests. An author's label, a title or a description does not determine it. A kind whose determining fact is unknown applies.

| Kind | Applies when any of these holds | Requirements added |
|---|---|---|
| Mathematical proof | The experiment has an `Axioms.lean`; an added unit has `theorems`; a claim has status `proven` | A-axioms, A-binding |
| Code generation | The experiment has a `cost.json` or `cost-*.json`; it has a file `*.rs`, `*.wgsl`, `*.wesl` or `Cargo.toml`; a manifest of the run lists an emitted file or a target other than the Lean model; an added unit has `manifests` | A-oracle, A-generated, A-license, A-observed |
| Assurance | A manifest of the run carries a requirement profile or a build profile of claims; the experiment requires `std/` and not the root package | A-binding, A-observed; a refutation fails closed as evident-std defines |
| Performance | A claim or a record of the run states a measured quantity (time, rate, memory, energy); a recorded value differs between the two runs of A-reproducible | A-environment |
| Hardware observation | The experiment commits a record of a run that CI does not make; `tested-claims.txt` has a `record` rule naming a committed file; a claim names a device, driver or adapter | A-environment |

A-class, A-revision, A-checks, A-run, A-closure, A-existing, A-resources and A-record apply to every change of class N. A-reproducible and A-observed apply whenever the experiment has a tested claim. An experiment of several kinds gets the union of their requirements; no kind exempts from a requirement of another. An experiment with a Lean package and none of the facts of the first row (an executable only) has no proof requirement, and then no claim of status `proven`.

For class R only A-class, A-revision, A-checks and, when the unit has `theorems`, A-axioms and A-binding apply; the unit's `modules` and `theorems` must exist in the experiment at the base.

The members of a manifest that these rows read (profiles, targets, emitted files) are those of the manifest format of the base. A row whose fact cannot be read is unknown, and applies.

The static operation count of `cost.json` is a property of the emitted text, not a measurement, and does not make an experiment of the performance kind.

## 7. Dependencies, existing consumers and generated artifacts

- **Closure.** A new experiment may require the root package, `std/` and other experiments of the base, protected ones included, without changing them. It may not add an external package, a revision or a registry that the base's manifests do not already pin, fetch at run time anything that a base-defined step does not fetch, or read a path that it constructs outside its directory in a way the collector does not see. Each of these is unmet under A-closure.
- **Existing consumers.** Classes N and R change no existing file, so nothing that an existing experiment, `crates/`, `Evidentc/` or `std/` reads is changed. A new experiment that existing code would start to depend on needs a change to that code, which is class X.
- **Generated and released artifacts.** `crates/` is class X whoever writes it. The experiments that generate or feed a released, attested crate, the evaluator of the placement policy, and the experiments whose committed records are evidence for others are protected (section 3.2). An eligible change commits no build output.
- **The registry.** An eligible change adds the units its class allows, one file each (section 3.3), and changes no other. Adding a unit proposes destinations to assess; it decides nothing.

## 8. Outside the automatic envelope

These cannot be decided reliably. Where one arises, the change is not eligible; it is never presumed safe.

- **Whether a changed statement is weaker (T3).** Any change to an existing theorem, claim, contract, control or check is class X (section 3.4).
- **Whether a statement means what its claim says (T4).** A-binding establishes only that a proven claim names a theorem that exists and whose axioms are allowed. Acceptance says nothing about the meaning, and nothing may cite an acceptance decision as evidence of it. A unit is assessed for a destination only under the placement policy.
- **Whether an observation is authentic (T6).** An observation that the run did not make and the trusted side cannot repeat (a device, a driver, a measurement on a machine) cannot support a claim of status `tested` in an eligible change. Such a result is recorded with status `unknown` and its record, or takes separate authorization. The maintainer confirmed this for version 0.2.0: such a claim stays outside the automatic route.
- **Whether a script does what it states (T1).** A-run establishes structure. A check that passes while verifying nothing is detected only through A-axioms, A-observed and A-oracle, for the facts those name.
- **Dependencies the collector cannot see (T7)**, and a compromise of the runner inside a job (T11).

What a decision does not certify, in any case: novelty, importance, the author's intent, the truth of a claim of status `assumed` or `unknown`, and behaviour on a target that was not observed.

## 9. Changes to this policy, exceptions and stopping

A change to this policy, the classifier, the evaluator, the protected list or any file they read is class X. An exception for one change is a separate authorization by a person entitled to it and is recorded with the decision; an agent may propose one and never grants it. The maintainer can stop the route at any time by a configuration that the route cannot change. One false acceptance, a change found eligible that this policy should have refused, refutes the version in use: the route stops until a new version is authorized.

Versions:

- **0.1.0**: the first version.
- **0.2.0**: by the maintainer's decision, class N may also insert module units of the new experiment beside its package unit (section 3.3); before, it inserted the package unit only, and a change that registered module units with a new experiment was class X. The maintainer also confirmed, with no change of rule: the protected list and the computed set of section 3.2; that a claim of status `tested` resting on a hardware record or a measurement that CI cannot repeat stays outside the automatic route (sections 6 and 8); and the bounds of A-resources (`timeout-minutes` at most 60, at most 64 files and 1 MiB, no `exhaustive-args`) as the starting values.
- **0.3.0**: the registry is the directory `governance/units/`, one file per unit, instead of the list of `governance/units.json`, so that changes that each add a unit change different files (section 3.3). What a change may do to the registry is unchanged: add the units its class allows, of the shape of the table, and change no other. The rules about the list itself are gone with it, because the layout leaves nothing for them to find: `X-units-base` and `X-units-schema` (the base is not read, and a file of one unit has no schema), `X-units-none` (a change of the registry that adds no file changes a file of the base, `X-units-other-unit`) and `X-units-duplicate` (a unit's name is the path of its file, so a second unit of one name changes the file of the first, `X-units-other-unit`, or is in a file of another name, `X-units-field`).

## 10. Rationale

- Every mechanism that decides today's required check is supplied by the pull request (plan, section 2.2, main finding). Hence section 4 and the column "Established by".
- Classes over paths answer T2, T8 and T9 without judging content (plan, section 3, and H2). Class X for the experiments of plan section 2.3 follows from their not being isolated by path.
- The registry edit is addition only, of the units of one experiment, because every other edit changes what the placement report assesses for another result (plan, row 9 of section 2.2; `AGENTS.md` forbids a pull request from changing another result's evidence).
- S is undefined because the plan's refutation condition for it holds on the classifier's input (H2: "if S cannot be defined without deciding T3").
- Requirements name facts and who establishes them because the governance model takes facts as given (plan, section 2.4); the same separation lets this policy be stated as data beside the placement policy (H3).
- T3, T4 and T6 are outside because the plan marks them undecidable (section 3, column "Outside"; section 4, last paragraph).
- Acceptance is kept apart from placement as in the plan, section 1.
