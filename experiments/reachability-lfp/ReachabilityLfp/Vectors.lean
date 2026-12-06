import ReachabilityLfp.Model

/-!
# Edge-list graphs and the test vectors

`edgeGraph n edges` is the graph of an edge list (repeated edges and self-loops allowed; an edge
with an endpoint at or above `n` is ignored, as every edge is in `Graph`), and `setOf` the
source set of a list of vertices.

The generator evaluates the iterates with `iterList`, which keeps each iterate as a list of `n`
Booleans so that the next one reads it instead of recomputing it (`iter` as written recomputes
every iterate below for each vertex). `iterList_getD` proves that it gives the iterates of
`iter`, so the column of the vectors that the generator prints as the least fixed point is
`lfp` (`iter n`), by this theorem and not by testing.

The families of graphs are listed in `vectorGraphs`, state labelled (not up to isomorphism).

This module depends on Lean core only.
-/

namespace ReachabilityLfp

/-- The graph of an edge list on the vertices `0, …, n - 1`. -/
def edgeGraph (n : Nat) (edges : List (Nat × Nat)) : Graph := ⟨n, fun u v => edges.contains (u, v)⟩

/-- The set of the vertices of a list. -/
def setOf (l : List Nat) : VSet := fun v => l.contains v

/-- One application of `op` to the set that `prev` lists, as the list of its first `n` values. -/
def stepList (op : VSet → VSet) (n : Nat) (prev : List Bool) : List Bool :=
  (List.range n).map fun v => op (fun u => prev.getD u false) v

/-- The iterates of `op` from the empty set, each as the list of its first `n` values. -/
def iterList (op : VSet → VSet) (n : Nat) : Nat → List Bool
  | 0 => List.replicate n false
  | k + 1 => stepList op n (iterList op n k)

/-- `iterList` of `F` gives the iterates of `iter`. -/
theorem iterList_getD (g : Graph) (S : VSet) :
    ∀ k v, (iterList (F g S) g.n k).getD v false = iter g S k v
  | 0, v => by
    simp only [iterList, iter, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  | k + 1, v => by
    simp only [iterList, stepList, List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases hv : v < g.n
    · rw [List.getElem?_range hv]
      simp only [Option.map_some', Option.getD_some]
      have : (fun u => (iterList (F g S) g.n k)[u]?.getD false) = iter g S k := by
        funext u
        have := iterList_getD g S k u
        simpa [List.getD_eq_getElem?_getD] using this
      rw [this]
      rfl
    · rw [List.getElem?_eq_none (by simp; omega)]
      show false = F g S (iter g S k) v
      simp [F, hv]

/-- The least fixed point, as the list of its first `n` values. -/
def lfpList (g : Graph) (S : VSet) : List Bool := iterList (F g S) g.n g.n

theorem lfpList_getD (g : Graph) (S : VSet) (v : Nat) : (lfpList g S).getD v false = lfp g S v :=
  iterList_getD g S g.n v

/-! ## Families -/

/-- A test graph: a family name, the number of vertices, the sources and the edges. -/
structure TestGraph where
  family : String
  n : Nat
  sources : List Nat
  edges : List (Nat × Nat)

/-- Every edge relation on `n` vertices (self-loops included), with every source set: the edge
`(u, v)` is in relation `r` when bit `u * n + v` of `r` is set, and vertex `v` is a source of set
`s` when bit `v` of `s` is set. -/
def exhaustive (n : Nat) : List TestGraph :=
  (List.range (2 ^ (n * n))).flatMap fun r =>
    let edges := (List.range n).flatMap fun u =>
      ((List.range n).filter fun v => (r >>> (u * n + v)) % 2 == 1).map fun v => (u, v)
    (List.range (2 ^ n)).map fun s =>
      ⟨s!"exhaustive{n}", n, (List.range n).filter fun v => (s >>> v) % 2 == 1, edges⟩

def pathEdges (n : Nat) : List (Nat × Nat) := (List.range (n - 1)).map fun u => (u, u + 1)

def cycleEdges (n : Nat) : List (Nat × Nat) := (List.range n).map fun u => (u, (u + 1) % n)

def completeEdges (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun u => (List.range n).map fun v => (u, v)

/-- A 64-bit linear congruential generator, used only to spread the pseudo-random graphs. -/
def lcg (x : Nat) : Nat := (x * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- `count` pseudo-random edges on `n` vertices from the state `x`, and the next state. -/
def randomEdges (n : Nat) : Nat → Nat → List (Nat × Nat) × Nat
  | 0, x => ([], x)
  | c + 1, x =>
    let a := lcg x
    let b := lcg a
    let (rest, y) := randomEdges n c b
    ((((a >>> 33) % n), ((b >>> 33) % n)) :: rest, y)

/-- A pseudo-random permutation of `0, …, n - 1` (a Fisher–Yates shuffle) from the state `x`. -/
def shuffle (n : Nat) (x : Nat) : List Nat :=
  let rec go : Nat → List Nat → Nat → List Nat
    | 0, acc, _ => acc
    | k + 1, acc, y =>
      let y' := lcg y
      let j := (y' >>> 33) % (k + 1)
      let a := acc.getD j 0
      let b := acc.getD k 0
      go k ((acc.set j b).set k a) y'
  go n (List.range n) x

/-- Pseudo-random graphs: sparse (`n` edges) and dense (`n * n / 2` edges), ten of each for each
size, with one to three sources; and graphs of a random Hamiltonian path (depth `n - 1` from its
first vertex) with `n` random extra edges that point back along the path. -/
def randomGraphs : List TestGraph :=
  let sizes := [5, 10, 17, 24, 31, 32]
  let one (fam : String) (n m : Nat) (i : Nat) : TestGraph :=
    let x := lcg (n * 1000 + m * 7 + i)
    let (edges, y) := randomEdges n m x
    let ns := 1 + (y >>> 33) % 3
    let (srcs, _) := randomEdges n ns y
    ⟨fam, n, srcs.map (·.1), edges⟩
  let deep (n i : Nat) : TestGraph :=
    let p := shuffle n (lcg (n * 31 + i))
    let path := (List.range (n - 1)).map fun k => (p.getD k 0, p.getD (k + 1) 0)
    let (extra, _) := randomEdges n n (lcg (n * 77 + i))
    -- an extra edge (a, b) is kept only if it points back along the path
    let back := extra.filter fun (a, b) => p.idxOf b ≤ p.idxOf a
    ⟨"random-deep", n, [p.getD 0 0], path ++ back⟩
  (sizes.flatMap fun n => (List.range 10).flatMap fun i =>
      [one "random-sparse" n n i, one "random-dense" n (n * n / 2) i]) ++
    ([16, 31, 32].flatMap fun n => (List.range 10).map fun i => deep n i)

/-- Families of named shapes. -/
def shapeGraphs : List TestGraph :=
  ((List.range 32).map fun k => ⟨"path", k + 1, [0], pathEdges (k + 1)⟩) ++
  ((List.range 32).map fun k => ⟨"cycle", k + 1, [0], cycleEdges (k + 1)⟩) ++
  ([1, 2, 5, 16, 32].map fun n => ⟨"complete", n, [0], completeEdges n⟩) ++
  ([2, 8, 32].map fun n => ⟨"star-out", n, [0], (List.range (n - 1)).map fun i => (0, i + 1)⟩) ++
  ([2, 8, 32].map fun n => ⟨"star-in", n, [0], (List.range (n - 1)).map fun i => (i + 1, 0)⟩) ++
  ([4, 16, 32].map fun n => ⟨"two-paths", n, [0],
    pathEdges (n / 2) ++ (pathEdges (n / 2)).map fun (u, v) => (u + n / 2, v + n / 2)⟩) ++
  ([8, 32].map fun n => ⟨"self-loops", n, [0], (List.range n).map fun u => (u, u)⟩) ++
  [⟨"repeated-edges", 8, [0], (pathEdges 8).flatMap fun e => [e, e, e]⟩,
   ⟨"isolated-source", 32, [0], (cycleEdges 31).map fun (u, v) => (u + 1, v + 1)⟩,
   ⟨"empty", 32, [0], []⟩,
   ⟨"empty-all-sources", 32, List.range 32, []⟩,
   ⟨"no-source", 32, [], completeEdges 32⟩,
   ⟨"reverse-path", 32, [0], (pathEdges 32).map fun (u, v) => (v, u)⟩,
   ⟨"reverse-path-last", 32, [31], (pathEdges 32).map fun (u, v) => (v, u)⟩,
   ⟨"out-of-range", 8, [0], pathEdges 8 ++ [(7, 8), (8, 0), (3, 40), (40, 41)]⟩,
   ⟨"source-out-of-range", 8, [9, 2], pathEdges 8⟩]

/-- All test graphs, in order. -/
def vectorGraphs : List TestGraph :=
  exhaustive 0 ++ exhaustive 1 ++ exhaustive 2 ++ exhaustive 3 ++ shapeGraphs ++ randomGraphs

end ReachabilityLfp
