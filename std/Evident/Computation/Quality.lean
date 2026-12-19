-- SPDX-License-Identifier: MIT OR Apache-2.0

/-!
# Quality requirements over candidates

A quality requirement says which candidates are admissible by their measured or computed
values, which of the admissible ones is preferred, and what to do when two are equally
preferred. It is the target-independent statement of what is asked. It names no numeric
type, no strategy of an operation and no target: mapping it to an implementation, evaluating
it on candidates and recording the reasons is the consumer's (for the compiler,
`Evidentc.Realization.Selection`). This module defines the data, and no evaluation:

* `Quality.Metric`, a named measure with its direction. Metrics are data, so a consumer adds
  one without changing this module;
* `Quality.Bound`, a hard constraint on one metric, with `Quality.Bound.admits`;
* `Quality.TieRule`, what is asked when the objectives do not separate the best candidates:
  `refuse`, the default, or `leastName`;
* `Quality.Requirement`: hard constraints, objectives in priority order, and the tie rule.

A quality requirement is not an assurance requirement, and holds none. The numeric accuracy
a use requires, the level of the evidence and the
assumptions it may rest on (`Evident.Verification.Assurance`), and the objectives stated here
are separate statements: whether the evidence for a candidate meets what is required is
decided by the assurance model alone, and this module has no field for a claim or a profile.

A metric is its name together with its direction: two metrics with one name and opposite
directions are different metrics.
-/

namespace Evident.Computation.Quality

/-- A named measure of a candidate. The values are natural numbers. -/
structure Metric where
  name : String
  /-- Whether a smaller value is preferred (an error, a count of operations) or a larger one. -/
  lowerIsBetter : Bool
  deriving DecidableEq, Repr

/-- A hard constraint: the value of `metric` is at most `limit` when lower is better, and at
least `limit` otherwise. -/
structure Bound where
  metric : Metric
  limit : Nat
  deriving DecidableEq, Repr

/-- The value `v` is within the bound. -/
def Bound.admits (b : Bound) (v : Nat) : Bool :=
  if b.metric.lowerIsBetter then v ≤ b.limit else b.limit ≤ v

/-- What is asked when the best candidates are equal on every objective. -/
inductive TieRule where
  /-- No candidate is chosen. -/
  | refuse
  /-- The tied candidate whose name is least is chosen. -/
  | leastName
  deriving DecidableEq, Repr

/-- A quality requirement. -/
structure Requirement where
  /-- The hard constraints: a candidate outside one of them is excluded. -/
  hard : List Bound
  /-- The objectives, the most important first. -/
  objectives : List Metric
  /-- What to do with a tie. A tie is refused unless the requirement states a rule. -/
  tie : TieRule := .refuse
  deriving DecidableEq, Repr

end Evident.Computation.Quality
