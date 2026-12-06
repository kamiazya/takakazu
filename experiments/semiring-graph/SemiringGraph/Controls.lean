import SemiringGraph.Precision
import SemiringGraph.Traversal

/-!
# Negative controls (section 7 of the pre-registration)

Each is one concrete instance, decided by the kernel (`decide +kernel`) unless it is a statement
about walks, with the values it evaluates to in the statement. A control shows that one condition
or term is used on one instance, not how often it matters.

1. `wrap_breaks`, `wrap_not_lawful`: the wrapping sum makes an unreachable vertex distance `0`,
   and breaks the annihilation by zero.
2. `saturation_beyond_bound`: a walk of weight `2^32` is reported by `sat32` as unreachable.
3. `xor_loses_reachability`: `xorSR` (lawful, `xorSR_lawful`) cancels two walks of two edges.
4. `bad_zero`: with the zero `fin 0`, a pair without any walk gets the distance `0`.
5. `out_of_range_edge`: a walk through a vertex at or above `n` is not seen by the matrix.
6. `inPlace_not_edge_bound`: one in-place Bellman-Ford round reaches a vertex two edges away.
7. `repeated_dropped`: keeping only the first of two repeated edges changes the min-plus entry, not
   the Boolean one.
-/

namespace SemiringGraph.Controls

open CertifyingBfs (Graph Path)

/-- `n = 3`, the single edge `(2, 1, 1)`. -/
def gWrap : WGraph := ⟨3, [(2, 1, 1)]⟩

/-- Control 1: one product from the unit vector of `0`: `wrap32` gives vertex `1` the word `0`
(`satMax + 1` wraps), `sat32` gives `satMax` and `minPlus` gives `inf`. -/
theorem wrap_breaks :
    vmul wrap32 3 (unit wrap32 0) (satAdj gWrap) 1 = 0 ∧
      vmul sat32 3 (unit sat32 0) (satAdj gWrap) 1 = satMax ∧
      vmul minPlus 3 (unit minPlus 0) (wAdj gWrap) 1 = .inf := by decide +kernel

/-- Control 1: `wrap32` is not lawful: `satMax ⊗ 1 = 0`, not `satMax`. -/
theorem wrap_not_lawful : ¬ wrap32.Lawful := fun h => by
  have := h.zero_mul 1
  revert this; decide +kernel

/-- `n = 3`, the path `0 → 1 → 2` with both weights `2^31`. -/
def gSat : WGraph := ⟨3, [(0, 1, 2 ^ 31), (1, 2, 2 ^ 31)]⟩

/-- Control 2: the exact distance to `2` in two edges is `2^32`; `sat32` gives `satMax`, which
decodes to `inf`. -/
theorem saturation_beyond_bound :
    mpow minPlus 3 (wAdj gSat) 2 0 2 = .fin (2 ^ 32) ∧
      mpow sat32 3 (satAdj gSat) 2 0 2 = satMax ∧
      decode (mpow sat32 3 (satAdj gSat) 2 0 2) = .inf := by decide +kernel

/-- The diamond `0 → 1 → 3`, `0 → 2 → 3`. -/
def gDiamond : Graph := ⟨4, [(0, 1), (0, 2), (1, 3), (2, 3)]⟩

/-- Control 3: with `xor` the two walks of two edges to `3` cancel; with `||` they do not. -/
theorem xor_loses_reachability :
    mpow xorSR 4 (boolAdj gDiamond) 2 0 3 = false ∧
      mpow boolSR 4 (boolAdj gDiamond) 2 0 3 = true := by decide +kernel

theorem diamond_path : Path gDiamond 0 3 2 := .step (u := 1) (.step .nil (by decide)) (by decide)

/-- Two vertices, no edge. -/
def gEmpty : WGraph := ⟨2, []⟩

/-- Control 4: with the zero `fin 0`, the entry `(0, 1)` of the first power is `fin 0`; with
`inf` it is `inf`. -/
theorem bad_zero :
    mpow minPlusBadZero 2 (toDense minPlusBadZero gEmpty.entries) 1 0 1 = .fin 0 ∧
      mpow minPlus 2 (wAdj gEmpty) 1 0 1 = .inf := by decide +kernel

theorem bad_zero_no_walk : ∀ w, ¬ WWalk gEmpty 0 1 1 w := by
  intro w h
  obtain ⟨_, _, _, _, he, _⟩ := wwalk_succ.mp h
  cases he

/-- `n = 3`, the edges `(0, 5)` and `(5, 1)`. -/
def gOut : Graph := ⟨3, [(0, 5), (5, 1)]⟩

/-- Control 5: there is a walk of two edges from `0` to `1`, through vertex `5`, but the entry of
the second power is `false`. -/
theorem out_of_range_edge :
    Path gOut 0 1 2 ∧ mpow boolSR 3 (boolAdj gOut) 2 0 1 = false :=
  ⟨.step (u := 5) (.step .nil (by decide)) (by decide), by decide +kernel⟩

/-- The path `0 → 1 → 2`, weights `1`, edges in that order. -/
def gLine : WGraph := ⟨3, [(0, 1, 1), (1, 2, 1)]⟩

/-- Control 6: after one in-place round vertex `2` has `fin 2`; the at-most-one row and one Jacobi
round give `inf`. -/
theorem inPlace_not_edge_bound :
    bfInPlace gLine 0 1 2 = .fin 2 ∧ atMost minPlus 3 (wAdj gLine) 1 0 2 = .inf ∧
      bfJacobi gLine 0 1 2 = .inf := by decide +kernel

/-- A sparse builder that keeps only the first entry at each position. -/
def dedupFirst {α : Type} (es : List (Nat × Nat × α)) : List (Nat × Nat × α) :=
  es.foldl (fun acc e => if acc.any (fun f => f.1 == e.1 && f.2.1 == e.2.1) then acc else acc ++ [e]) []

/-- Two vertices, the edge `(0, 1)` twice, of weights `5` and `2`. -/
def gRep : WGraph := ⟨2, [(0, 1, 5), (0, 1, 2)]⟩

/-- Control 7: dropping the second edge gives `fin 5` instead of `fin 2`; on the Boolean side both
are `true`. -/
theorem repeated_dropped :
    toDense minPlus (dedupFirst gRep.entries) 0 1 = .fin 5 ∧ wAdj gRep 0 1 = .fin 2 ∧
      toDense boolSR (dedupFirst (gRep.unweighted.edges.map fun e => (e.1, e.2, true))) 0 1 = true ∧
      boolAdj gRep.unweighted 0 1 = true := by decide +kernel

end SemiringGraph.Controls
