-- SPDX-License-Identifier: MIT OR Apache-2.0
import Evident.Verification.Assurance

/-!
# Quality requirements over candidates

A quality requirement says which candidates are admissible and which of the admissible ones
is preferred. It is not assurance information: it holds an assurance profile by reference
(`Evident.Verification.Assurance.Profile`), and whoever evaluates the requirement calls
`Evident.Verification.Assurance.check` for it. This module defines the data, and no
evaluation:

* `Quality.Metric`, a named measure with its direction. Metrics are data, so a consumer adds
  one without changing this module;
* `Quality.Bound`, a hard constraint on one metric, with `Quality.Bound.admits`;
* `Quality.Requirement`: hard constraints, objectives in priority order, required guarantees;
* `Quality.Facts`, what is known of one candidate: its values and its claims, with
  `Quality.Facts.value?` and `Quality.Facts.Meets`;
* `Quality.Exclusion`, `Quality.Step`, `Quality.Decision` and `Quality.Record`, the result of
  a selection: the candidates that were considered, each excluded candidate with its reasons,
  the comparison of the others objective by objective, and the decision.

A value that is absent is never read as passing a bound, and never as `0`. `Facts.value?`
reads the first entry of a metric; a selection that must not depend on the order of the
entries excludes a candidate that lists a metric twice (`Exclusion.ambiguousValue`). A metric
is its name together with its direction: two metrics with one name and opposite directions are
different metrics, and a candidate may list both.
-/

namespace Evident.Computation.Quality

open Evident.Verification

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

/-- A quality requirement. -/
structure Requirement where
  /-- What the requirement is about, for reports. -/
  subject : String
  /-- The hard constraints: a candidate outside one of them is excluded. -/
  hard : List Bound
  /-- The objectives, the most important first. -/
  objectives : List Metric
  /-- The assurance each candidate's claims must meet, by reference. -/
  guarantees : Assurance.Profile
  deriving Repr

/-- What is known of one candidate. -/
structure Facts where
  name : String
  /-- The known values, one entry for a metric. -/
  values : List (Metric × Nat)
  claims : List Assurance.Claim
  deriving Repr

/-- The value of the metric, when it is known: that of its first entry. -/
def Facts.value? (c : Facts) (m : Metric) : Option Nat :=
  (c.values.find? (·.1 == m)).map (·.2)

/-- The candidate has a value for the bound's metric, and the value is within the bound. -/
def Facts.Meets (c : Facts) (b : Bound) : Prop :=
  ∃ v, c.value? b.metric = some v ∧ b.admits v = true

/-- Why a candidate was excluded. -/
inductive Exclusion where
  /-- Its values list the metric `m` twice, so its value would depend on their order. -/
  | ambiguousValue (m : Metric)
  /-- Its value `actual` is outside the bound. -/
  | violates (b : Bound) (actual : Nat)
  /-- It has no value for a bounded metric. -/
  | missing (m : Metric)
  /-- Its claims do not meet a required guarantee. -/
  | unmetGuarantee (r : Assurance.Requirement)
  deriving DecidableEq, Repr

/-- One step of the comparison: the objective that was consulted, the best value among the
candidates still compared, and the names of those that have it. The candidates compared at
this step and not in `kept` were dropped here. -/
structure Step where
  metric : Metric
  best : Nat
  kept : List String
  deriving DecidableEq, Repr

/-- The outcome of a selection. -/
inductive Decision where
  /-- One candidate, and the objective that separated it from the others (`none` when it was
  the only admissible candidate). -/
  | chosen (name : String) (decidedBy : Option Metric)
  /-- These candidates are equal on every objective. -/
  | tie (names : List String)
  /-- The objective `m` had to be consulted, and one of these candidates has no value for it. -/
  | undetermined (names : List String) (m : Metric)
  /-- These names are each the name of two candidates or more, so a name would not say which
  candidate is meant. -/
  | duplicateNames (names : List String)
  /-- No candidate is admissible. -/
  | refused
  deriving DecidableEq, Repr

/-- The record of a selection: the subject of the requirement, the names of every candidate
that was considered, each excluded candidate with its reasons, the steps of the comparison of
the others in the order they were taken, and the decision. -/
structure Record where
  subject : String
  considered : List String
  excluded : List (String × List Exclusion)
  comparison : List Step
  decision : Decision
  deriving DecidableEq, Repr

end Evident.Computation.Quality
