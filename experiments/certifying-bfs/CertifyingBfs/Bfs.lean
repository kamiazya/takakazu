import CertifyingBfs.Checker

/-!
# An ordinary breadth-first search that returns a certificate (unproven)

`bfs g s` is a plain BFS with a queue, written without any proof: nothing about it is trusted.
Its certificates are accepted or rejected by `check`, whose soundness is proven
(`CertifyingBfs.Soundness`). The generator (`Main.lean`) uses it to make the honest certificates
of the vectors, and the negative controls below to make wrong ones.

The adjacency lists keep the order of the edge list, and the queue visits the vertices in the
order they are reached, so the parent of a vertex is the first reached vertex, in queue order,
with an edge to it.
-/

namespace CertifyingBfs

/-- The labels and parents of a BFS from the vertex `s < n`. Edges with an end out of range are
skipped (the checker rejects such a graph anyway). -/
def bfsArrays (g : Graph) (s : Nat) : Array (Option Nat) × Array (Option Nat) := Id.run do
  let mut adj : Array (Array Nat) := Array.replicate g.n #[]
  for e in g.edges do
    if decide (e.1 < g.n) && decide (e.2 < g.n) then
      adj := adj.modify e.1 (·.push e.2)
  let mut dist : Array (Option Nat) := (Array.replicate g.n none).set! s (some 0)
  let mut parent : Array (Option Nat) := Array.replicate g.n none
  let mut queue : Array Nat := #[s]
  -- Every vertex enters the queue at most once, so n rounds take every entry.
  for i in [0:g.n] do
    if let some u := queue[i]? then
      let du := (dist[u]?.getD none).getD 0
      for v in adj[u]?.getD #[] do
        if (dist[v]?.getD none).isNone then
          dist := dist.set! v (some (du + 1))
          parent := parent.set! v (some u)
          queue := queue.push v
  return (dist, parent)

/-- BFS from `s`, with the binding digest; `none` when `s` is not a vertex (in particular when
`n = 0`). -/
def bfs (g : Graph) (s : Nat) : Option Cert :=
  if s < g.n then
    let r := bfsArrays g s
    some { dist := r.1, parent := r.2, digest := bindingDigest g s }
  else none

/-- The labels and parents of a search from `s < n` that takes the vertices from a stack instead
of a queue: every label is its parent's plus one along an edge, but a label may exceed the
distance. It makes wrong certificates for the control `longer-tree`. -/
def stackSearchArrays (g : Graph) (s : Nat) : Array (Option Nat) × Array (Option Nat) := Id.run do
  let mut adj : Array (Array Nat) := Array.replicate g.n #[]
  for e in g.edges do
    if decide (e.1 < g.n) && decide (e.2 < g.n) then
      adj := adj.modify e.1 (·.push e.2)
  let mut dist : Array (Option Nat) := (Array.replicate g.n none).set! s (some 0)
  let mut parent : Array (Option Nat) := Array.replicate g.n none
  let mut stack : Array Nat := #[s]
  -- Every vertex is pushed at most once, so n rounds pop every entry.
  for _ in [0:g.n] do
    if let some u := stack.back? then
      stack := stack.pop
      let du := (dist[u]?.getD none).getD 0
      for v in adj[u]?.getD #[] do
        if (dist[v]?.getD none).isNone then
          dist := dist.set! v (some (du + 1))
          parent := parent.set! v (some u)
          stack := stack.push v
  return (dist, parent)

/-! ## Negative controls (PREREGISTRATION.md, section 6, and two added later: README.md)

Each takes a graph, its source, its honest certificate and a vertex chosen by the generator
among the candidates, and returns the graph and the certificate to present to the checker. The
structural controls recompute the digest for the graph presented, so that only conditions 1 to
6 can catch them. -/

/-- The vertices `v ≠ s` that the certificate labels. -/
def reachedOthers (g : Graph) (s : Nat) (c : Cert) : List Nat :=
  (List.range g.n).filter fun v => v ≠ s ∧ (distAt c v).isSome

/-- The vertices that the certificate does not label. -/
def unreached (g : Graph) (c : Cert) : List Nat :=
  (List.range g.n).filter fun v => (distAt c v).isNone

/-- dist shifted: `dist[v]` increased by one. -/
def ctlShift (g : Graph) (_s : Nat) (c : Cert) (v : Nat) : Graph × Cert :=
  (g, { c with dist := c.dist.set! v ((distAt c v).map (· + 1)) })

/-- parent not an edge: every copy of the parent edge `(parent[v], v)` removed from the graph,
the digest recomputed for the graph presented. -/
def ctlParentNotEdge (g : Graph) (s : Nat) (c : Cert) (v : Nat) : Graph × Cert :=
  let u := (parentAt c v).getD 0
  let g' := { g with edges := g.edges.filter (· ≠ (u, v)) }
  (g', { c with digest := bindingDigest g' s })

/-- unreachable claimed reachable: an unreached `v` labelled 1 with parent `s`. -/
def ctlUnreachableClaimed (g : Graph) (s : Nat) (c : Cert) (v : Nat) : Graph × Cert :=
  (g, { c with dist := c.dist.set! v (some 1), parent := c.parent.set! v (some s) })

/-- reachable claimed unreachable: a reached `v ≠ s` without label and parent. -/
def ctlReachableClaimed (g : Graph) (_s : Nat) (c : Cert) (v : Nat) : Graph × Cert :=
  (g, { c with dist := c.dist.set! v none, parent := c.parent.set! v none })

/-- dist too small: a reached `v ≠ s` labelled one less than its distance (added after the
pre-registration). -/
def ctlTooSmall (g : Graph) (_s : Nat) (c : Cert) (v : Nat) : Graph × Cert :=
  (g, { c with dist := c.dist.set! v ((distAt c v).map (· - 1)) })

/-- longer tree: the labels and parents of the stack-order search, a tree of walks that are not
all shortest (added after the pre-registration; applies where its labels differ from the
BFS's). -/
def ctlLongerTree (g : Graph) (s : Nat) (c : Cert) : Graph × Cert :=
  let r := stackSearchArrays g s
  (g, { c with dist := r.1, parent := r.2 })

/-- bound to another graph: the honest certificate presented with the graph that has one more
edge, a copy of the edge at `k` (a self-loop at `s` when there is no edge), digest unchanged. -/
def ctlOtherGraph (g : Graph) (s : Nat) (c : Cert) (k : Nat) : Graph × Cert :=
  let e := g.edges[k]?.getD (s, s)
  ({ g with edges := g.edges ++ [e] }, c)

end CertifyingBfs
