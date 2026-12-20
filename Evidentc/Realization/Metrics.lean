import Evident.Computation.Quality

/-!
# The compiler's metrics of a realization

The metrics under which the compiler states the values of a candidate realization, defined
once here. `Evident.Computation.Quality.Metric` is the general notion (a name and a
direction), and this module only names two of its values:

* `Metrics.maxError`: the bound of the error that a realization's accuracy states, as a
  natural number in the unit of the model's value. Lower is better.
* `Metrics.divisions`: a static count of the division and remainder operations written in an
  implementation. It is a count, not a measurement of speed. Lower is better.

The values themselves are given elsewhere: `Evidentc.Realization.Offer` computes them from a
realization (`errorBound` of its accuracy, and `StaticCost.divisions` of its checked program),
and the examples of `Evidentc.Realization.Select` write them by hand. The other static counts
(`Metrics.selections`, `Metrics.loops`, `Metrics.operations`) are defined in
`Evidentc.Realization.Offer`, their only user.
-/

namespace Evidentc.Realization.Metrics

open Evident.Computation.Quality (Metric)

/-- The bound of the error that a realization's accuracy states: `0` when exact, `t` when the
result is within `t` of the model's value, in the unit of that value. A proved bound, the
accuracy of a candidate as a metric. Lower is better. -/
def maxError : Metric := { name := "maxError", lowerIsBetter := true }

/-- A static count of the division and remainder operations written in an implementation
(for a derived candidate, `StaticCost.divisions` of its checked program). A count, not a
measurement of speed. Lower is better. -/
def divisions : Metric := { name := "divisions", lowerIsBetter := true }

-- The names and directions are the ones the selection reads and records.
#guard maxError == { name := "maxError", lowerIsBetter := true }
#guard divisions == { name := "divisions", lowerIsBetter := true }

end Evidentc.Realization.Metrics
