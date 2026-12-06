import GraphGenerators.Generators

/-!
# Malformed inputs, generated apart

Five kinds, counted separately from the families and never classified: `0` no vertex and no
edge; `1` no vertex and one to four edges; `2` an edge whose tail is out of range; `3` an edge
whose head is out of range; `4` an edge with both ends out of range. In kinds `2`–`4` the bad
edge sits at a drawn position among well-formed edges. Every graph of the generator is
malformed (`malformed_not_wellFormed`), so the validator `Graph.wellFormedB` rejects it.
-/

namespace GraphGenerators

open Graph

/-- The out-of-range edge of kinds `2`–`4` on `n` vertices, from two draws `a`, `b`. -/
def badEdge (kind n a b : Nat) : Nat × Nat :=
  if kind == 2 then (n + a, b % n)
  else if kind == 3 then (a % n, n + b)
  else (n + a, n + b)

def malformed (kind : Nat) (cs : List Nat) : Graph :=
  if kind == 0 then ⟨0, []⟩
  else if kind == 1 then
    let m := draw 4 cs
    ⟨0, (drawEdges 8 (m.1 + 1) m.2).1⟩
  else
    let n := draw 8 cs
    let n := n.1 + 1
    let k := draw 4 (draw 8 cs).2
    let pre := drawEdges n k.1 k.2
    let a := draw 4 pre.2
    let b := draw 64 a.2
    let j := draw 4 b.2
    let post := drawEdges n j.1 j.2
    ⟨n, pre.1 ++ badEdge kind n a.1 b.1 :: post.1⟩

theorem malformed_not_wellFormed (kind : Nat) (cs : List Nat) :
    ¬ (malformed kind cs).WellFormed := by
  unfold malformed
  dsimp only
  split
  · exact fun h => Nat.lt_irrefl 0 h.1
  · split
    · exact fun h => Nat.lt_irrefl 0 h.1
    · intro h
      have := h.2 _ (List.mem_append_right _ (List.mem_cons_self ..))
      unfold badEdge at this
      dsimp only at this
      split at this
      · omega
      · split at this <;> omega

theorem malformed_rejected (kind : Nat) (cs : List Nat) : (malformed kind cs).wellFormedB = false := by
  rw [Bool.eq_false_iff]
  exact fun h => malformed_not_wellFormed kind cs ((wellFormedB_iff _).mp h)

end GraphGenerators
