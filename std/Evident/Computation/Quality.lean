-- SPDX-License-Identifier: MIT OR Apache-2.0

/-!
# Quality requirements over candidates

A quality requirement says which candidates are admissible by their measured or computed
values, which of the admissible ones is preferred, and what to do when two are equally
preferred. It is the target-independent statement of what is asked. It names no numeric
type, no strategy of an operation and no target: mapping it to an implementation, evaluating
it on candidates and recording the reasons is the consumer's (for the compiler,
`Evidentc.Realization.Selection`). This module defines the data and the meaning of a
bound, and evaluates no candidate:

* `Quality.Metric`, a named measure with its direction. Metrics are data, so a consumer adds
  one without changing this module. `Quality.Metric.NoWorse` is the order its direction
  gives on values, a total preorder (`NoWorse.refl`, `NoWorse.trans`, `noWorse_total`);
* `Quality.Bound`, a hard constraint on one metric, with `Quality.Bound.admits`. A bound
  admits exactly the values no worse than its limit on its metric (`Bound.admits_iff`), so it
  admits its limit and keeps admitting a value replaced by one that is no worse
  (`Bound.admits_of_noWorse`): an upper limit when lower is better, a lower one otherwise;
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

/-- `v` is no worse than `w` on the metric `m`: not larger when lower is better, not smaller
otherwise. -/
def Metric.NoWorse (m : Metric) (v w : Nat) : Prop :=
  if m.lowerIsBetter then v ≤ w else w ≤ v

instance (m : Metric) (v w : Nat) : Decidable (m.NoWorse v w) := by
  unfold Metric.NoWorse; infer_instance

theorem Metric.NoWorse.refl (m : Metric) (v : Nat) : m.NoWorse v v := by
  unfold Metric.NoWorse; split <;> exact Nat.le_refl v

theorem Metric.NoWorse.trans {m : Metric} {u v w : Nat} (huv : m.NoWorse u v)
    (hvw : m.NoWorse v w) : m.NoWorse u w := by
  unfold Metric.NoWorse at *
  split <;> rename_i h <;> simp only [h, ite_true, ite_false, Bool.false_eq_true] at huv hvw <;>
    omega

/-- Any two values are comparable on a metric. -/
theorem Metric.noWorse_total (m : Metric) (v w : Nat) : m.NoWorse v w ∨ m.NoWorse w v := by
  unfold Metric.NoWorse
  split <;> omega

/-- **The meaning of a bound**: it admits exactly the values no worse than its limit on its
metric. -/
theorem Bound.admits_iff (b : Bound) (v : Nat) :
    b.admits v = true ↔ b.metric.NoWorse v b.limit := by
  unfold Bound.admits Metric.NoWorse
  split <;> simp

/-- **A value replaced by one no worse stays admitted**: an upper limit when lower is better
and a lower limit otherwise, and the limit itself (`NoWorse.refl`) is admitted. -/
theorem Bound.admits_of_noWorse {b : Bound} {v w : Nat} (hw : b.admits w = true)
    (hvw : b.metric.NoWorse v w) : b.admits v = true :=
  (b.admits_iff v).2 (hvw.trans ((b.admits_iff w).1 hw))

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
