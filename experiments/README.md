# Experiments

An experiment is where a result of takakazu is developed before anyone knows where it belongs: a model and its generated code, a lemma about binary32, an IR feature, a test harness, a counterexample. Each experiment is a directory `experiments/<name>/` with its own README, model, claims and reproduction steps, and a `check.sh` that CI runs on every pull request (`AGENTS.md`, Adding an experiment, gives the mechanics).

## Where results go

Experiments are not a waiting room for Evidentc. A result has a destination, and the destinations are alternatives, not a ladder:

- **evidentc-core**: shared compilation semantics, the checked IR, generic lowerings and target ASTs;
- **evident-std-core**: contract and assurance semantics that do not depend on a generator;
- **shared-math**: reusable definitions and proofs that use mathlib, required by models as a path dependency (`binary32-real` is a candidate, which does not qualify while it also requires evidentc);
- **model-kernel**: one problem and its computational realization, whose generated code may ship in `crates/`;
- **test-infrastructure**: a reusable checking responsibility, such as a conformance runner or a fuzzer;
- **external-integration**: a capability an upstream project provides, used through an adapter;
- **retain**: the result stays here, with a record of the question, the answer and why it stays.

Which destination fits, what a result must show to get there, and who decides are set by the [placement policy](../docs/placement-policy.md). In short: a result is assessed against the mandatory requirements of one destination, at one revision; an assessment with no gap makes it eligible; a maintainer approves the placement; a pull request moves it, with its consumers. An agent may assess and propose, never approve, except before the first release 0.1, when the maintainer delegates approval to agents under the conditions of the policy (Before 0.1), for every destination but `retain`.

## Results inside an experiment

An experiment may hold several results that go to different places: `binary32-real`, for example, holds the standard model of rounding for binary32, which other models require, and the error bound of the IR's `exp` against `Real.exp`, which need not share its destination. A result is named `<experiment>/<unit>` and keeps that name when it moves.

Negative results are results. A refuted claim, a counterexample, an error bound that does not carry over or an approach that failed stays in its experiment with a retain record, and is not deleted because it did not succeed.

## Dependencies between experiments

An experiment may require another as a Lake path dependency (`lake-dependencies` in its `ci.json`). Such a dependency is a sign that the required result is shared, and a candidate for assessment toward a shared destination; until it is placed, the dependency is between experiments, and Evidentc and evident-std never depend on an experiment.
