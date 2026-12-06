import GraphRepresentations.Kernel
import GraphRepresentations.Dense
import GraphGenerators.Malformed

/-!
# Test vectors and the malformed storage

The families of PREREGISTRATION.md, section 8: every edge list with at most 2 vertices, at most 3
edges and weights in `{0, 1}` (`exhaustive`, 601 lists); edge lists of graph-generators'
unconstrained generator (`GraphGenerators.genAny`) with weights drawn from the same choice
sequence; named families; malformed edge lists of `GraphGenerators.malformed` (kinds 2–4);
mutants of valid CSRs (`Csr.mutate`, six kinds, each proven to make an invalid CSR:
`Csr.mutate_invalid`); dense matrices of the wrong size (`Dense.resized_invalid`); and, for the
shapes of the IR functions, arrays for the validator and edge lists for the builder.
-/

namespace GraphRepresentations

/-- All lists of exactly `k` elements of `xs`. -/
def lists {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => xs.flatMap fun x => (lists xs k).map (x :: ·)

def allEdges (n : Nat) : List Edge :=
  (List.range n).flatMap fun u => (List.range n).flatMap fun v => [(u, v, 0), (u, v, 1)]

def exhaustive : List EdgeList :=
  (List.range 3).flatMap fun n => (List.range 4).flatMap fun k => (lists (allEdges n) k).map (⟨n, ·⟩)

/-- Edges with weights from a list (weight `0` past its end). -/
def withWeights (es : List (Nat × Nat)) (ws : List Nat) : List Edge :=
  es.zipIdx.map fun (e, i) => (e.1, e.2, ws.getD i 0)

/-- The unconstrained family: `1 ≤ n ≤ 64`, `m ≤ 256`, weights below 16. -/
def randomGraph (seed : Nat) : Option EdgeList :=
  let cs := GraphGenerators.choices (UInt64.ofNat seed) 2000
  match GraphGenerators.genAny ⟨1, 64, 256, none, none, none, none, none⟩ cs with
  | (some g, rest) => some ⟨g.n, withWeights g.edges (GraphGenerators.drawList 16 g.edges.length rest).1⟩
  | (none, _) => none

def named : List (String × EdgeList) :=
  [("empty0", ⟨0, []⟩), ("empty5", ⟨5, []⟩),
   ("complete6", ⟨6, (List.range 6).flatMap fun u => (List.range 6).map fun v => (u, v, u + v)⟩),
   ("starOut10", ⟨10, (List.range 9).map fun v => (0, v + 1, v)⟩),
   ("starIn10", ⟨10, (List.range 9).map fun v => (v + 1, 0, v)⟩),
   ("path64", ⟨64, (List.range 63).map fun v => (v, v + 1, 1)⟩),
   ("reversed", ⟨4, [(3, 2, 1), (2, 1, 1), (1, 0, 1), (0, 3, 1)]⟩),
   ("duplicates", ⟨3, [(0, 1, 5), (0, 1, 3), (0, 1, 3), (2, 2, 1), (2, 2, 0), (1, 0, 7)]⟩)]

/-- Malformed edge lists of graph-generators, kinds 2–4 (an endpoint out of range), weight `0`. -/
def malformedGraph (kind seed : Nat) : EdgeList :=
  let g := GraphGenerators.malformed kind (GraphGenerators.choices (UInt64.ofNat seed) 200)
  ⟨g.n, withWeights g.edges []⟩

/-! ## Malformed CSRs and dense matrices -/

/-- Six ways to break a valid weighted CSR with `n ≥ 2` and `m ≥ 1`: an offset too many, a first
offset that is not `0`, offset `1` above `m` (a decrease), a last offset that is not `m`, column
`0` set to `n`, a weight too many. -/
def Csr.mutate (kind : Nat) (c : Csr) : Csr :=
  match kind with
  | 0 => { c with rowPtr := c.rowPtr ++ [c.col.length] }
  | 1 => { c with rowPtr := c.rowPtr.set 0 (c.ptr 0 + 1) }
  | 2 => { c with rowPtr := c.rowPtr.set 1 (c.col.length + 1) }
  | 3 => { c with rowPtr := c.rowPtr.set c.n (c.col.length + 1) }
  | 4 => { c with col := c.col.set 0 c.n }
  | _ => { c with val := c.val ++ [0] }

theorem ptr_set {c : Csr} {i j x : Nat} (hi : i < c.rowPtr.length) :
    ({ c with rowPtr := c.rowPtr.set i x } : Csr).ptr j = if i = j then x else c.ptr j := by
  simp only [Csr.ptr, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h; simp [hi]
  · simp [h]

theorem Csr.mutate_invalid {c : Csr} (h : c.Valid true) (hn : 2 ≤ c.n) (hm : 1 ≤ c.col.length)
    (kind : Nat) : ¬ (c.mutate kind).Valid true := by
  have hl := h.1
  intro hv
  match kind with
  | 0 => have := hv.1; simp [mutate] at this; omega
  | 1 =>
    have := hv.2.1
    rw [mutate, ptr_set (by omega), if_pos rfl] at this
    omega
  | 2 =>
    have hmono := Csr.ptr_mono hv (i := 1) c.n (show 1 ≤ c.n by omega) (Nat.le_refl _)
    have hlast := hv.2.2.2.1
    simp only [mutate] at hmono hlast
    rw [ptr_set (by omega), ptr_set (by omega), if_pos rfl, if_neg (by omega), h.2.2.2.1] at hmono
    omega
  | 3 =>
    have := hv.2.2.2.1
    simp only [mutate] at this
    rw [ptr_set (by omega), if_pos rfl] at this
    omega
  | 4 =>
    have := hv.2.2.2.2.1 c.n (by simp only [mutate]; exact List.mem_iff_getElem.mpr ⟨0, by simp; omega, by simp⟩)
    simp [mutate] at this
  | k + 5 =>
    have := hv.2.2.2.2.2
    simp [mutate, h.2.2.2.2.2] at this

/-- A dense matrix with one entry too many or too few (`n ≥ 1`). -/
def Dense.resized (grow : Bool) (d : Dense) : Dense :=
  if grow then ⟨d.n, d.cells ++ [none]⟩ else ⟨d.n, d.cells.dropLast⟩

theorem Dense.resized_invalid {d : Dense} (h : d.Valid) (hn : 1 ≤ d.n) (grow : Bool) :
    ¬ (d.resized grow).Valid := by
  have : 1 ≤ d.n * d.n := Nat.mul_le_mul hn hn
  have h' : d.cells.length = d.n * d.n := h
  cases grow <;> simp [resized, Valid, h'] <;> omega

/-! ## Vectors of the IR functions -/

/-- `m` edges drawn below `n`, from a seed. -/
def shapeEdges (n m seed : Nat) : List (Nat × Nat) :=
  (GraphGenerators.drawEdges n m (GraphGenerators.choices (UInt64.ofNat seed) (2 * m))).1

/-- The array of the validator for an unweighted CSR. -/
def validInput (c : Csr) : List (BitVec 32) := (c.rowPtr ++ c.col ++ [0]).map (BitVec.ofNat 32)

/-- Pseudo-random words of an array of the validator: the offsets below `m + 2`, the columns
below `n + 2`, so that some arrays are valid. -/
def randomInput (n m seed : Nat) : List (BitVec 32) :=
  let cs := GraphGenerators.choices (UInt64.ofNat seed) (n + m + 1)
  ((cs.take (n + 1)).map fun x => BitVec.ofNat 32 (x % (m + 2))) ++
    ((cs.drop (n + 1)).map fun x => BitVec.ofNat 32 (x % (n + 2))) ++ [0]

end GraphRepresentations
