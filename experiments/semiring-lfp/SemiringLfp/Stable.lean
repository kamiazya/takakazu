import SemiringLfp.Lfp
import SemiringGraph.Stable

/-!
# H5: the stabilization of semiring-graph, derived again from the least fixed point

`stable_of_lfp` has the hypotheses and the conclusion of `SemiringGraph.bool_stable` and is proven
from H4 (hence from `iter_of_le` of reachability-lfp), without `bool_stable` or `minPlus_stable`.
The two `example`s check that each theorem proves the other's statement. This compares two
derivations; it adds no new fact.
-/

namespace SemiringLfp

open CertifyingBfs (Graph)
open SemiringGraph (boolSR atMost boolAdj EdgesIn)

/-- H5: for `k ≥ n - 1` the at-most-`k` entry equals the at-most-`(n - 1)` one. -/
theorem stable_of_lfp {g : Graph} (hE : EdgesIn g) {s v k : Nat} (hs : s < g.n) (_hv : v < g.n)
    (hk : g.n - 1 ≤ k) :
    atMost boolSR g.n (boolAdj g) k s v = atMost boolSR g.n (boolAdj g) (g.n - 1) s v := by
  rw [atMost_eq_lfp_of_le hE hs hk, atMost_eq_lfp hE hs]

example : type_of% @SemiringGraph.bool_stable := @stable_of_lfp
example : type_of% @stable_of_lfp := @SemiringGraph.bool_stable

end SemiringLfp
