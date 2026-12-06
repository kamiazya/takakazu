import StatefulLifecycle.Model
import HeatGrid.Kernel

/-!
# Submitted, completed and committed are distinct points

A concrete sequence on the shipped parameters of heat-grid (`HeatGrid.defaultParams`: 8 cells,
`p = 64`, `s = 8`, held ends), decided by the kernel: the next version is not observable after
the step is submitted, nor after it completed, and only after it is committed. The state it then
returns is `HeatGrid.next` of the initial cells, written out.
-/

namespace StatefulLifecycle

open HeatGrid

/-- A spike of 256 in cell 3. -/
def spike : Cells := [0, 0, 0, 256, 0, 0, 0, 0]

/-- Create, submit, query the next version, complete, query it, commit, query it. -/
def threePoints : List Op :=
  [.init spike, .submit 0, .query 0 1, .complete 0 0 true, .query 0 1, .commit 0 0, .query 0 1]

theorem three_points_distinct :
    results defaultParams Comp.empty threePoints =
      [.ok (.created 0), .ok (.submitted 0), .error .notCommitted, .ok (.completed 0),
        .error .notCommitted, .ok (.committed 1), .ok (.state 1 [0, 0, 64, 128, 64, 0, 0, 0])] := by
  rfl

end StatefulLifecycle
