import FiniteGraphs.Relate
import FiniteGraphs.Relabel

/-!
# Negative controls of the executable package (PREREGISTRATION.md, section 7)

Each is one concrete instance, decided by the kernel (`decide +kernel`) unless it is a statement
about every map or every length, which is proven from a decided value and a law. Controls 1, 2, 6
and 7 have a second half in `finite-graphs-mathlib`, where the same graphs are mapped to mathlib.

1. `loop_*`: a loop is an edge here (`uadj`, a walk of one edge from `0` to `0`), and the graph is
   not simple.
2. `multi_*`: one edge `{0, 1}` and two copies of it are not equivalent, and the counts of walks of
   one edge differ (`1`, `2`).
3. `invalid_*`: the raw input with `n = 2` and the edge `(0, 2)` is refused; the certifying-bfs
   graph with the same fields has a path from `0` to `2` although `2` is not a vertex.
4. `collapse_*`: the map `0 ↦ 0, 1 ↦ 2, 2 ↦ 2` turns the simple edge `{1, 2}` into a loop at `2`,
   the image is not simple, and no map is a left inverse of it (stronger than the 27 tables of
   the pre-registration).
5. `asym_*`: the directed edge `(0, 1)` alone is not symmetric, is refused as undirected, and no
   walk of any length goes from `1` to `0`, while the undirected edge `{0, 1}` has one.
6. `weight_*`: weights `1` and `2` on `(0, 1)` give different `minAdj` and the same `uadj`; a walk
   through an edge without weight has no weight, and `toW?` refuses the graph.
7. Direction: the directed half is control 5 (`asym_no_reach`).
8. `order_*`: two lists that differ by a swap are equivalent and agree on every pair; dropping
   one copy of a repeated edge changes the walk count.
-/

namespace FiniteGraphs

/-! ## 1. A loop -/

def loopG : UGraph 1 := ⟨[(UPair.mk 0 0, none)]⟩

theorem loop_uadj : uadj loopG 0 0 = true := by decide +kernel
theorem loop_walk : UReach loopG 0 0 1 := (UReach.one_iff loopG 0 0).mpr loop_uadj
theorem loop_not_simple : ¬ loopG.IsSimple := by decide +kernel

/-! ## 2. A repeated edge -/

def multi1 : UGraph 2 := ⟨[(UPair.mk 0 1, none)]⟩
def multi2 : UGraph 2 := ⟨[(UPair.mk 0 1, none), (UPair.mk 0 1, none)]⟩

theorem multi_not_equiv : ¬ multi1.Equiv multi2 := by
  unfold UGraph.Equiv; decide +kernel
theorem multi_counts :
    walkCount multi1.orient 0 1 1 = 1 ∧ walkCount multi2.orient 0 1 1 = 2 := by decide +kernel
theorem multi_same_uadj : ∀ a b : Fin 2, uadj multi1 a b = uadj multi2 a b := by decide +kernel

/-! ## 3. An invalid vertex index -/

def invalidRaw : Raw := ⟨2, [(0, 2, none)]⟩

theorem invalid_refused : invalidRaw.validB = false ∧ invalidRaw.toD? = none := by decide +kernel
theorem invalid_path : CertifyingBfs.Path ⟨2, [(0, 2)]⟩ 0 2 1 := .step .nil (by decide)

/-! ## 4. A map that is not a bijection -/

def collapse : Fin 3 → Fin 3 := fun x => if x = 0 then 0 else 2

def collapseG : UGraph 3 := ⟨[(UPair.mk 1 2, none)]⟩

theorem collapse_simple : collapseG.IsSimple := by decide +kernel
theorem collapse_loop : uadj (renameU collapse collapseG) 2 2 = true ∧ uadj collapseG 1 1 = false := by
  decide +kernel
theorem collapse_not_simple : ¬ (renameU collapse collapseG).IsSimple := by decide +kernel
theorem collapse_no_inverse : ¬ ∃ h : Fin 3 → Fin 3, ∀ x, h (collapse x) = x := by
  rintro ⟨h, hh⟩
  have h1 := hh 1
  have h2 := hh 2
  have : collapse 1 = collapse 2 := by decide
  rw [this] at h1
  exact absurd (h1.symm.trans h2) (by decide)

/-! ## 5. Asymmetric input read as undirected -/

def asymG : DGraph 2 := ⟨[(0, 1, none)]⟩

theorem asym_refused : asymG.symmetricB = false ∧ ofSymmetric? asymG = none := by decide +kernel
theorem asym_no_reach : ¬ ∃ d, DReach asymG 1 0 d := by
  rw [← reachB_iff]; decide +kernel
theorem asym_undirected_reach : UReach multi1 1 0 1 :=
  (UReach.one_iff multi1 1 0).mpr (by decide +kernel)

/-! ## 6. Weights -/

def weight1 : DGraph 2 := ⟨[(0, 1, some 1)]⟩
def weight2 : DGraph 2 := ⟨[(0, 1, some 2)]⟩
def weightU1 : UGraph 2 := ⟨[(UPair.mk 0 1, some 1)]⟩
def weightU2 : UGraph 2 := ⟨[(UPair.mk 0 1, some 2)]⟩
def partialG : DGraph 2 := ⟨[(0, 1, some 1), (1, 0, none)]⟩

theorem weight_minAdj : minAdj weight1 0 1 = some 1 ∧ minAdj weight2 0 1 = some 2 := by decide +kernel
theorem weight_same_uadj : ∀ a b : Fin 2, uadj weightU1 a b = uadj weightU2 a b := by decide +kernel
theorem weight_partial :
    walkEnd partialG 0 [0, 1] = some 0 ∧ walkWeight partialG [0, 1] = none ∧ toW? partialG = none := by
  decide +kernel

/-! ## 8. Edge order and edge identity -/

def orderA : DGraph 2 := ⟨[(0, 1, none), (1, 1, some 3)]⟩
def orderB : DGraph 2 := ⟨[(1, 1, some 3), (0, 1, none)]⟩
def twice : DGraph 2 := ⟨[(0, 1, none), (0, 1, none)]⟩
def once : DGraph 2 := ⟨[(0, 1, none)]⟩

theorem order_equiv : orderA.Equiv orderB := by unfold DGraph.Equiv; decide +kernel
theorem order_agree : ∀ a b : Fin 2, adj orderA a b = adj orderB a b ∧
    reachB orderA a b = reachB orderB a b ∧ minAdj orderA a b = minAdj orderB a b ∧
    walkCount orderA a b 2 = walkCount orderB a b 2 := by decide +kernel
theorem order_drop : ¬ twice.Equiv once ∧ walkCount twice 0 1 1 = 2 ∧ walkCount once 0 1 1 = 1 := by
  unfold DGraph.Equiv; decide +kernel

end FiniteGraphs
