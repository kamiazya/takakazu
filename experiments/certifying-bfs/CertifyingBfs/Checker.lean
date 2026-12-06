import Evidentc.Sha256
import CertifyingBfs.Graph

/-!
# The certificate of a breadth-first search, and its checker

A certificate (`Cert`) for a graph `g` and a source `s` holds, for every vertex `v`, a distance
label `dist[v]` (`none` for unreachable) and a parent `parent[v]`, and a digest that binds it to
`(g, s)`. `check g s c` accepts it exactly when (PREREGISTRATION.md, 3.2):

1. `n < 2^32`, the number of edges `m < 2^32`, and `s < n`;
2. `dist` and `parent` have `n` entries each;
3. every edge has both ends below `n`;
4. `dist[s] = some 0` and `parent[s] = none`;
5. every `v ≠ s` has `dist[v] = none` and `parent[v] = none`, or `dist[v] = some d`,
   `parent[v] = some u`, an edge `(u, v)`, `dist[u] = some du` and `d = du + 1`;
6. every edge `(u, v)` with `dist[u] = some du` has `dist[v] = some dv`, `dv ≤ du + 1`;
7. the digest equals `bindingDigest g s`.

Condition 5 needs one edge test per vertex. To keep the checker linear, one pass over the
edges marks every `v` for which some edge `(u, v)` has `parent[v] = some u` (`marks`); the
vertex pass reads the mark. With constant-time array reads the checker takes `O(n + m)` steps:
one pass over the vertices, two over the edges, and SHA-256 over `3 + 2m` words and four bytes.
That is an argument about this code, not a theorem.

The checker is a plain `Bool` function: it is the definition the soundness theorems are about,
and the generator runs it (compiled) to give the expected verdict of every vector.
-/

namespace CertifyingBfs

/-- A BFS certificate: distance labels, parents and the binding digest (lowercase hex). -/
structure Cert where
  dist : Array (Option Nat)
  parent : Array (Option Nat)
  digest : String
  deriving Repr, Inhabited, DecidableEq

/-! ## Binding -/

/-- Append the 32-bit little-endian word `w` (taken modulo `2^32`). -/
def pushWord (b : ByteArray) (w : Nat) : ByteArray :=
  (((b.push (UInt8.ofNat (w % 256))).push (UInt8.ofNat (w / 256 % 256))).push
    (UInt8.ofNat (w / 65536 % 256))).push (UInt8.ofNat (w / 16777216 % 256))

/-- The bytes that the digest is computed over: `BFS1`, then the words `n`, `s`, `m` and the
two ends of every edge, in the order of the list. Below `2^32` (condition 1) the encoding is
injective. -/
def bindingBytes (g : Graph) (s : Nat) : ByteArray :=
  let b := pushWord (pushWord (pushWord "BFS1".toUTF8 g.n) s) g.edges.length
  g.edges.foldl (fun b e => pushWord (pushWord b e.1) e.2) b

/-- Lowercase hex SHA-256 of bytes, from the FIPS 180-4 functions of `Evidentc.Sha256` (whose
`hex` takes a string). -/
def sha256Hex (b : ByteArray) : String := Id.run do
  let p := Evidentc.Sha256.pad b
  let mut h := Evidentc.Sha256.h0
  for i in [0:p.size / 64] do
    h := Evidentc.Sha256.compress h p (64 * i)
  return String.join (h.toList.map Evidentc.Sha256.hex32)

#guard sha256Hex "abc".toUTF8 = Evidentc.Sha256.hex "abc"
#guard sha256Hex ByteArray.empty =
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

/-- The digest that binds a certificate to the graph `g` and the source `s`. -/
def bindingDigest (g : Graph) (s : Nat) : String := sha256Hex (bindingBytes g s)

/-! ## The checker -/

/-- The label of `v`: `none` when `v` is unreachable or out of range. -/
def distAt (c : Cert) (v : Nat) : Option Nat :=
  match c.dist[v]? with
  | some x => x
  | none => none

/-- The parent of `v`: `none` when it has none or `v` is out of range. -/
def parentAt (c : Cert) (v : Nat) : Option Nat :=
  match c.parent[v]? with
  | some x => x
  | none => none

/-- One step of the edge pass that marks the vertices whose parent edge exists. -/
def markStep (c : Cert) (a : Array Bool) (e : Nat × Nat) : Array Bool :=
  if parentAt c e.2 = some e.1 then a.set! e.2 true else a

/-- `marks g c`: entry `v` is `true` when some edge `(u, v)` of `g` has `parent[v] = some u`. -/
def marks (g : Graph) (c : Cert) : Array Bool :=
  g.edges.foldl (markStep c) (Array.replicate g.n false)

def marked (a : Array Bool) (v : Nat) : Bool := a[v]?.getD false

/-- Conditions 3 and 6 for one edge. -/
def edgeOk (g : Graph) (c : Cert) (e : Nat × Nat) : Bool :=
  decide (e.1 < g.n) && decide (e.2 < g.n) &&
    match distAt c e.1, distAt c e.2 with
    | none, _ => true
    | some _, none => false
    | some du, some dv => decide (dv ≤ du + 1)

/-- Conditions 4 and 5 for one vertex, with the marks of the edge pass. -/
def vertexOk (s : Nat) (c : Cert) (mk : Array Bool) (v : Nat) : Bool :=
  if v = s then distAt c v == some 0 && parentAt c v == none
  else
    match distAt c v, parentAt c v with
    | none, none => true
    | some d, some u =>
      marked mk v &&
        match distAt c u with
        | some du => d == du + 1
        | none => false
    | _, _ => false

/-- Conditions 1 to 6: the structure of the certificate, without the digest. -/
def checkCore (g : Graph) (s : Nat) (c : Cert) : Bool :=
  decide (g.n < 2 ^ 32) && decide (g.edges.length < 2 ^ 32) && decide (s < g.n) &&
    c.dist.size == g.n && c.parent.size == g.n &&
    g.edges.all (edgeOk g c) &&
    (List.range g.n).all (vertexOk s c (marks g c))

/-- The checker: the structure (`checkCore`) and the binding digest. -/
def check (g : Graph) (s : Nat) (c : Cert) : Bool :=
  checkCore g s c && c.digest == bindingDigest g s

/-- The parent chain: from `v`, follow `parent` for `k` steps, and list the vertices from the
farthest one reached back to `v`. -/
def chain (c : Cert) (v : Nat) : Nat → List Nat
  | 0 => [v]
  | k + 1 =>
    match parentAt c v with
    | some u => chain c u k ++ [v]
    | none => [v]

end CertifyingBfs
