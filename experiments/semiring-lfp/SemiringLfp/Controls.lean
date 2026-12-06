import SemiringLfp.Lfp

/-!
# Negative controls (section 7 of the pre-registration)

Each is one concrete instance decided by the kernel (`decide +kernel`), with the values in the
statement. A control shows that a condition or an index is used on one instance, not how often it
matters.

1. `off_by_one`: neither `iter k` nor `iter (k + 2)` can replace `iter (k + 1)`.
2. `out_of_range_edge`: without `EdgesIn`, the two sides differ at a vertex at or above `n`.
3. `before_lfp`: `k = n - 2` is not the least fixed point.
4. `source_out_of_range`: with `s ≥ n`, the two sides differ.
-/

namespace SemiringLfp.Controls

open CertifyingBfs (Graph)
open SemiringGraph (boolSR atMost boolAdj EdgesIn)
open ReachabilityLfp (single iter lfp)

/-- The path `0 → 1 → 2`. -/
def path3 : Graph := ⟨3, [(0, 1), (1, 2)]⟩

/-- Control 1: at `k = 1` the entry of `1` is `true` and `iter 1` is `false` there; the entry of
`2` is `false` and `iter 3` is `true` there. -/
theorem off_by_one :
    atMost boolSR 3 (boolAdj path3) 1 0 1 = true ∧ iter (lfpGraph path3) (single 0) 1 1 = false ∧
      atMost boolSR 3 (boolAdj path3) 1 0 2 = false ∧
      iter (lfpGraph path3) (single 0) 3 2 = true := by decide +kernel

/-- `n = 3` and the single edge `(0, 5)`. -/
def outEdge : Graph := ⟨3, [(0, 5)]⟩

theorem outEdge_not_edgesIn : ¬ EdgesIn outEdge := fun h => by
  have := (h (0, 5) (by simp [outEdge])).2; simp [outEdge] at this

/-- Control 2: the at-most-`1` entry of `5` is `true`, `iter 2` at `5` is `false`. -/
theorem out_of_range_edge :
    atMost boolSR 3 (boolAdj outEdge) 1 0 5 = true ∧
      iter (lfpGraph outEdge) (single 0) 2 5 = false := by decide +kernel

/-- Control 3: on the path, the at-most-`1` entry of `2` is `false`, the least fixed point holds
`2`. -/
theorem before_lfp :
    atMost boolSR 3 (boolAdj path3) 1 0 2 = false ∧
      lfp (lfpGraph path3) (single 0) 2 = true := by decide +kernel

/-- `n = 3` and no edges. -/
def empty3 : Graph := ⟨3, []⟩

/-- Control 4: with `s = 5`, the at-most-`0` entry `ident 5 5` is `true`, `iter 1` at `5` is
`false`. -/
theorem source_out_of_range :
    atMost boolSR 3 (boolAdj empty3) 0 5 5 = true ∧
      iter (lfpGraph empty3) (single 5) 1 5 = false := by decide +kernel

end SemiringLfp.Controls
