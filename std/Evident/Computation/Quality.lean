-- SPDX-License-Identifier: MIT OR Apache-2.0
import Evident.Verification.Assurance

/-!
# Quality requirements over candidates

A quality requirement says which candidates are admissible and which of the admissible ones
is preferred. It is not assurance information: it holds an assurance profile by reference
(`Evident.Verification.Assurance.Profile`), and whoever evaluates the requirement calls
`Evident.Verification.Assurance.check` for it. This module defines the data:

* `Metric`, a named measure with its direction. Metrics are data, so a consumer adds one
  without changing this module;
* `Bound`, a hard constraint on one metric, with `Bound.admits`;
* `QualityRequirement`: hard constraints, objectives in priority order, required guarantees;
* `Facts`, what is known of one candidate: its values and its claims, with `Facts.value?` and
  `Facts.Meets`;
* `Exclusion`, `Decision` and `Record`, the result of a selection: every candidate that was
  considered, each excluded candidate with its reasons, and the decision.

A value that is absent is never read as passing a bound, and never as `0`.
-/

namespace Evident.Computation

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
structure QualityRequirement where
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
  /-- The known values. The first entry of a metric is its value. -/
  values : List (Metric × Nat)
  claims : List Assurance.Claim
  deriving Repr

/-- The value of the metric, when it is known. -/
def Facts.value? (c : Facts) (m : Metric) : Option Nat :=
  (c.values.find? (·.1 == m)).map (·.2)

/-- The candidate has a value for the bound's metric, and the value is within the bound. -/
def Facts.Meets (c : Facts) (b : Bound) : Prop :=
  ∃ v, c.value? b.metric = some v ∧ b.admits v = true

/-- Why a candidate was excluded. -/
inductive Exclusion where
  /-- Its value `actual` is outside the bound. -/
  | violates (b : Bound) (actual : Nat)
  /-- It has no value for a bounded metric. -/
  | missing (m : Metric)
  /-- Its claims do not meet a required guarantee. -/
  | unmetGuarantee (r : Assurance.Requirement)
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
  /-- No candidate is chosen and none is preferred. -/
  | refused
  deriving DecidableEq, Repr

/-- The record of a selection: the names of every candidate that was considered, each excluded
candidate with its reasons, and the decision. -/
structure Record where
  considered : List String
  excluded : List (String × List Exclusion)
  decision : Decision
  deriving DecidableEq, Repr

end Evident.Computation
