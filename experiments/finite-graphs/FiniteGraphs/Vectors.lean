import FiniteGraphs

/-!
# The vectors (generator, not part of the model)

`reachRow` and `wcRow` compute `reachWithin` and `walkCount` row by row, keeping each row in an
array (`tab`), so that the generator runs on graphs of 16 vertices; `reachRow_eq` and `wcRow_eq`
prove that they are the model's values. Every other value printed is a definition of the model,
evaluated as it is.

A vector line is one case: `d` (a raw directed input), `u` (an undirected graph) or `r` (an
undirected graph and a relabelling of it), the family, the vertex count and the edges, then
`key=value` fields: Boolean tables as `n * n` digits, row by row; numbers comma-separated; a
missing weight is `-`. The summary lines (`summary KEY VALUE`) close the file.
-/

namespace FiniteGraphs.Vectors

open FiniteGraphs

variable {n : Nat}

/-- A function on the vertices, kept as an array (data, so that it is computed once). -/
structure Row (n : Nat) (α : Type) where
  arr : Array α
  size : arr.size = n

def Row.get {α : Type} (r : Row n α) (b : Fin n) : α := r.arr[b.val]'(by rw [r.size]; exact b.isLt)

def Row.ofFn {α : Type} (f : Fin n → α) : Row n α := ⟨Array.ofFn f, Array.size_ofFn ..⟩

theorem Row.get_ofFn {α : Type} (f : Fin n → α) : (Row.ofFn f).get = f := by
  funext b; simp [Row.get, Row.ofFn]

def reachIter (g : DGraph n) : Nat → Row n Bool → Row n Bool
  | 0, r => r
  | k + 1, r => reachIter g k (Row.ofFn (stepR g r.get))

theorem reachIter_get (g : DGraph n) (a : Fin n) (k j : Nat) :
    (reachIter g k (Row.ofFn (reachWithin g a j))).get = reachWithin g a (j + k) := by
  induction k generalizing j with
  | zero => rw [reachIter, Row.get_ofFn]; rfl
  | succ k ih =>
    rw [reachIter, Row.get_ofFn, show stepR g (reachWithin g a j) = reachWithin g a (j + 1) from rfl,
      ih, Nat.add_assoc, Nat.add_comm 1 k]

def reachRow (g : DGraph n) (a : Fin n) (k : Nat) : Fin n → Bool :=
  (reachIter g k (Row.ofFn fun v => v == a)).get

theorem reachRow_eq (g : DGraph n) (a : Fin n) (k : Nat) : reachRow g a k = reachWithin g a k := by
  have := reachIter_get g a k 0
  rw [Nat.zero_add] at this
  exact this

def wcStep (g : DGraph n) (prev : Fin n → Nat) (b : Fin n) : Nat :=
  ((List.finRange n).map fun c => prev c * edgeCount g c b).sum

def wcIter (g : DGraph n) : Nat → Row n Nat → Row n Nat
  | 0, r => r
  | k + 1, r => wcIter g k (Row.ofFn (wcStep g r.get))

theorem wcIter_get (g : DGraph n) (a : Fin n) (k j : Nat) :
    (wcIter g k (Row.ofFn fun b => walkCount g a b j)).get = fun b => walkCount g a b (j + k) := by
  induction k generalizing j with
  | zero => rw [wcIter, Row.get_ofFn]; rfl
  | succ k ih =>
    have : wcStep g (fun b => walkCount g a b j) = fun b => walkCount g a b (j + 1) := by
      funext b; rw [walkCount_succ]; rfl
    rw [wcIter, Row.get_ofFn, this, ih, Nat.add_assoc, Nat.add_comm 1 k]

def wcRow (g : DGraph n) (a : Fin n) (d : Nat) : Fin n → Nat :=
  (wcIter g d (Row.ofFn fun b => if a = b then 1 else 0)).get

theorem wcRow_eq (g : DGraph n) (a b : Fin n) (d : Nat) : wcRow g a d b = walkCount g a b d := by
  have h0 : (fun b => if a = b then 1 else 0) = fun b => walkCount g a b 0 := by
    funext b; rw [walkCount_zero]
  have := wcIter_get g a d 0
  rw [Nat.zero_add] at this
  unfold wcRow; rw [h0, this]

/-! ## Printing -/

def showW : Option Nat → String
  | none => "-"
  | some w => toString w

def showEdges (es : List (Nat × Nat × Option Nat)) : String :=
  ",".intercalate (es.map fun (u, v, w) => s!"{u}:{v}:{showW w}")

def boolTable (f : Fin n → Fin n → Bool) : String :=
  String.join ((List.finRange n).flatMap fun a => (List.finRange n).map fun b => if f a b then "1" else "0")

def numTable (f : Fin n → Fin n → String) : String :=
  ",".intercalate ((List.finRange n).flatMap fun a => (List.finRange n).map fun b => f a b)

def bit (b : Bool) : String := if b then "1" else "0"

/-- The fields of a valid directed graph. -/
def directedFields (g : DGraph n) : String :=
  let reach : Fin n → Fin n → Bool := fun a => reachRow g a n
  let wc (d : Nat) : String := numTable fun a b => toString (wcRow g a d b)
  s!"sym={bit g.symmetricB} osym={bit (ofSymmetric? g).isSome} adj={boolTable (adj g)} " ++
    s!"reach={boolTable reach} min={numTable fun a b => showW (minAdj g a b)} " ++
    s!"wc1={wc 1} wc2={wc 2} wc3={wc 3}"

def rawLine (family : String) (r : Raw) : String :=
  let head := s!"d {family} {r.n} e={showEdges r.edges} valid={bit r.validB}"
  match r.toD? with
  | some g => head ++ " " ++ directedFields g
  | none => head

def uEdges (g : UGraph n) : List (Nat × Nat × Option Nat) :=
  g.edges.map fun (p, w) => (p.val.1.val, p.val.2.val, w)

/-- The fields of an undirected graph. -/
def undirectedFields (g : UGraph n) : String :=
  let o := g.orient
  let back := match ofSymmetric? o with
    | some u => decide (u.orient.edges.Perm o.edges)
    | none => false
  s!"simple={bit g.isSimpleB} osym={bit o.symmetricB} back={bit back} " ++
    s!"uadj={boolTable (uadj g)} ureach={boolTable fun a => reachRow o a n} " ++
    s!"uwc1={numTable fun a b => toString (wcRow o a 1 b)} " ++
    s!"uwc2={numTable fun a b => toString (wcRow o a 2 b)} " ++
    s!"uwc3={numTable fun a b => toString (wcRow o a 3 b)}"

def uLine (family : String) (g : UGraph n) : String :=
  s!"u {family} {n} e={showEdges (uEdges g)} " ++ undirectedFields g

/-! ## Families -/

/-- Every list of at most `k` elements of `xs`. -/
def listsUpTo {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => [[]] ++ (listsUpTo xs k).flatMap fun l => xs.map (· :: l)

def rawCases : List Raw :=
  let es := (List.range 3).flatMap fun u => (List.range 3).flatMap fun v =>
    [none, some 0, some 2].map fun w => (u, v, w)
  (List.range 3).flatMap fun n => (listsUpTo es 3).map fun l => ⟨n, l⟩

def familyCases : List (String × Raw) :=
  let path (n : Nat) : Raw := ⟨n, (List.range (n - 1)).map fun i => (i, i + 1, some (i % 3))⟩
  let cycle (n : Nat) : Raw := ⟨n, (List.range n).map fun i => (i, (i + 1) % n, some 1)⟩
  let complete (n : Nat) (loops : Bool) : Raw := ⟨n, (List.range n).flatMap fun i =>
    ((List.range n).filter fun j => loops || i != j).map fun j =>
      (i, j, if loops then some ((i + j) % 5) else none)⟩
  let half (lo : Nat) : List (Nat × Nat × Option Nat) := (List.range 7).flatMap fun i =>
    [(lo + i, lo + i + 1, none), (lo + i + 1, lo + i, none)]
  [("path", path 1), ("path", path 2), ("path", path 5), ("path", path 16),
   ("cycle", cycle 1), ("cycle", cycle 3), ("cycle", cycle 16),
   ("complete-loops", complete 3 true), ("complete-loops", complete 16 true),
   ("complete", complete 3 false), ("complete", complete 16 false),
   ("star-out", ⟨16, (List.range 15).map fun i => (0, i + 1, none)⟩),
   ("star-in", ⟨16, (List.range 15).map fun i => (i + 1, 0, none)⟩),
   ("two-components", ⟨16, half 0 ++ half 8⟩),
   ("repeated", ⟨4, [(0, 1, some 5), (0, 1, some 2), (0, 1, none), (1, 2, some 1), (1, 2, some 1),
     (2, 3, none)]⟩),
   ("isolated", ⟨5, [(0, 1, none), (1, 2, some 4), (2, 3, none), (3, 0, some 1)]⟩)]

/-- The tables of the simple graphs on `n` vertices, one per set of pairs `a < b`. -/
def simpleTables (n : Nat) : List (Fin n → Fin n → Bool) :=
  let pairs := (allPairs n).filter fun p => p.val.1 < p.val.2
  (List.range (2 ^ pairs.length)).map fun mask a b =>
    match pairs.findIdx? fun p => (p.val.1 = a ∧ p.val.2 = b) ∨ (p.val.1 = b ∧ p.val.2 = a) with
    | some i => mask.testBit i
    | none => false

def simpleLines (n : Nat) : List String :=
  (simpleTables n).filterMap fun t => (ofTable? t).map fun s => uLine "simple" s.1

def umultiLines : List String :=
  let es : List (UPair 2 × Option Nat) := [UPair.mk 0 0, UPair.mk 0 1, UPair.mk 1 1].flatMap fun p =>
    [(p, none), (p, some 1)]
  (listsUpTo es 3).map fun l => uLine "umulti" (UGraph.mk l)

def perms3 : List (List (Fin 3)) := [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

def relabelLines : List String :=
  (simpleTables 3).filterMap (fun t => ofTable? t) |>.flatMap fun s => perms3.filterMap fun p =>
    let f : Fin 3 → Fin 3 := fun x => p.getD x.val 0
    let g : Fin 3 → Fin 3 := fun y => (Fin.ofNat' 3 ((p.findIdx? (· = y)).getD 0))
    if h : (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) then
      let σ : Relabel 3 := ⟨f, g, h.1, h.2⟩
      some (s!"r relabel 3 perm={",".intercalate (p.map fun x => toString x.val)} " ++
        s!"e={showEdges (uEdges s.1)} " ++ undirectedFields (relabelU σ s.1))
    else none

end FiniteGraphs.Vectors
