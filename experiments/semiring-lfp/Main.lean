import SemiringLfp
import ReachabilityLfp.Vectors
import Evidentc

/-!
Generator (PREREGISTRATION.md, section 8). One line per graph, source `s < n`, `k` and `v ≤ n`:

```
vec ID FAMILY N S K V EDGES EVAL atmost=0|1 iter=0|1
```

`EDGES` is `u:v,…` or `-`. `atmost` is the at-most-`k` Boolean entry `(s, v)` of semiring-graph,
`iter` the `(k + 1)`-th iterate of reachability-lfp from `single s` at `v`, on `lfpGraph g`.
`EVAL` says how both were evaluated: `direct` (`atMost` and `iter` as written; only on the
exhaustive family, `n ≤ 3`, `k ≤ 4`, where that is cheap) or `memo` (each row kept as a list
between steps: `iterList` of reachability-lfp, proven to give `iter` by `iterList_getD`, and
`rowList` below, `k` products from `unit s` as `viter`, which `viter_unit` relates to `mpow`;
that `rowList` gives these values is argued, not proven).

Usage: `lake exe generate out DIR` writes `vectors.txt`, `stats.txt` and `manifest.json`.
-/

open SemiringLfp Evidentc
open CertifyingBfs (Graph)
open SemiringGraph (boolSR atMost boolAdj vmul madd ident unit)
open ReachabilityLfp (single iter iterList F)

set_option compiler.extract_closed false

/-- The first `n` entries of `k` products from `unit s` with `ident ⊕ boolAdj g`. -/
def rowList (g : Graph) (s : Nat) : Nat → List Bool
  | 0 => (List.range g.n).map (unit boolSR s)
  | k + 1 =>
    let prev := rowList g s k
    (List.range g.n).map (vmul boolSR g.n (fun u => prev.getD u false)
      (madd boolSR (ident boolSR) (boolAdj g)))

/-- The entries `(atmost, iter)` for `v = 0, …, n`. -/
def evalAll (direct : Bool) (g : Graph) (s k : Nat) : List (Bool × Bool) :=
  let vs := List.range (g.n + 1)
  if direct then
    vs.map fun v => (atMost boolSR g.n (boolAdj g) k s v, iter (lfpGraph g) (single s) (k + 1) v)
  else
    let it := iterList (F (lfpGraph g) (single s)) g.n (k + 1)
    let am : Nat → Bool := match k with
      | 0 => unit boolSR s
      | k + 1 =>
        let prev := rowList g s k
        vmul boolSR g.n (fun u => prev.getD u false) (madd boolSR (ident boolSR) (boolAdj g))
    vs.map fun v => (am v, it.getD v false)

/-- Every edge set on `n` vertices. -/
def allEdgeSets (n : Nat) : List Graph :=
  let pairs := (List.range n).flatMap fun u => (List.range n).map fun v => (u, v)
  (List.range (2 ^ (n * n))).map fun mask =>
    ⟨n, (pairs.zipIdx.filter fun (_, i) => mask >>> i % 2 == 1).map (·.1)⟩

def pathG (n : Nat) : Graph := ⟨n, (List.range (n - 1)).map fun i => (i, i + 1)⟩
def cycleG (n : Nat) : Graph := ⟨n, (List.range n).map fun i => (i, (i + 1) % n)⟩
/-- Two paths `0 → … → 7` and `8 → … → 15`. -/
def twoComp : Graph := ⟨16, (List.range 7).flatMap fun i => [(i, i + 1), (i + 8, i + 9)]⟩

/-- `(family, graph, ks, direct)`. -/
def groups : List (String × Graph × List Nat × Bool) :=
  let ks (n : Nat) := [0, 1, n - 2, n - 1, n, n + 3].eraseDups
  ([1, 2, 3].flatMap fun n => (allEdgeSets n).map fun g => ("exhaustive", g, List.range 5, true)) ++
  ((List.range 16).map fun i => ("path", pathG (i + 1), ks (i + 1), false)) ++
  ((List.range 16).map fun i => ("cycle", cycleG (i + 1), ks (i + 1), false)) ++
  [("two-components", twoComp, ks 16, false)]

def edgesText (g : Graph) : String :=
  if g.edges.isEmpty then "-" else ",".intercalate (g.edges.map fun (u, v) => s!"{u}:{v}")

structure Stats where
  lines : Nat := 0
  agree : Nat := 0
  trues : Nat := 0
  atN : Nat := 0
  direct : Nat := 0
  families : List (String × Nat) := []

def bit (b : Bool) : String := if b then "1" else "0"

-- Evidence names below must exist; the build fails if a theorem is renamed or removed.
example := @path_iff
example := @atMost_eq_iter_lt
example := @atMost_eq_iter_ge
example := @atMost_eq_iter
example := @atMost_eq_lfp
example := @atMost_eq_lfp_of_le
example := @stable_of_lfp
example := @Controls.off_by_one
example := @Controls.source_out_of_range
example := @ReachabilityLfp.iterList_getD
example := @SemiringGraph.viter_unit

def claims (st : Stats) : List Claim := [
  ⟨"lfp_paths", .proven, "SemiringLfp.path_iff",
    "for every graph g of certifying-bfs whose edges have both ends below n, every s < n, v and d: CertifyingBfs.Path g s v d holds exactly when ReachabilityLfp.Path (lfpGraph g) (single s) v d does, where lfpGraph g is the graph of reachability-lfp with n vertices and the relation boolAdj g of semiring-graph"⟩,
  ⟨"plfp", .proven, "SemiringLfp.atMost_eq_iter (from atMost_eq_iter_lt and atMost_eq_iter_ge), SemiringLfp.atMost_eq_lfp, SemiringLfp.atMost_eq_lfp_of_le",
    "P-LFP: for every graph g of certifying-bfs whose edges have both ends below n, every s < n, every k and every v (v >= n included, where both sides are false), the at-most-k Boolean entry atMost boolSR n (boolAdj g) k s v of semiring-graph equals ReachabilityLfp.iter (lfpGraph g) (single s) (k + 1) v; the at-most-(n - 1) entry, and every at-most-k entry with k >= n - 1, equals ReachabilityLfp.lfp (lfpGraph g) (single s) v"⟩,
  ⟨"stabilization_rederived", .proven, "SemiringLfp.stable_of_lfp (from atMost_eq_lfp_of_le, without bool_stable or minPlus_stable); two examples check that it and SemiringGraph.bool_stable prove each other's statement",
    "the Boolean stabilization of semiring-graph (for k >= n - 1 the at-most-k entry equals the at-most-(n - 1) one, s < n, v < n) follows from the least fixed point of reachability-lfp; a second derivation, not a new fact"⟩,
  ⟨"negative_controls", .proven, "SemiringLfp.Controls.off_by_one, outEdge_not_edgesIn, out_of_range_edge, before_lfp, source_out_of_range (decide +kernel on stated instances)",
    "on stated instances: on the path 0 -> 1 -> 2 neither iter k nor iter (k + 2) can replace iter (k + 1), and the at-most-1 entry is not lfp; with the edge (0, 5) and n = 3 (EdgesIn fails) the two sides differ at v = 5; with the source 5 and n = 3 they differ at v = 5"⟩,
  ⟨"edgesin_below_n", .unknown, "none: not attempted (PREREGISTRATION.md, section 6)",
    "whether EdgesIn is needed for v < n; the control out_of_range_edge uses it at v >= n only"⟩,
  ⟨"lean_vectors", .tested, "check.sh: `generate out` (the Lean definitions compiled; direct or with rows kept as lists, column EVAL)",
    s!"on {st.lines} lines ({", ".intercalate (st.families.map fun (f, k) => s!"{f} {k}")}; {st.direct} evaluated directly, {st.atN} with v = n) the at-most-k entry equals the (k + 1)-th iterate on {st.agree} of {st.lines} lines; {st.trues} entries are true. On the lines not evaluated directly (rows kept as lists), the at-most-k entry is the value of rowList and the iterate that of iterList; iterList equals iter by iterList_getD, while that rowList gives the values of atMost is argued, not proven. A test of the compiled evaluation on these inputs only"⟩,
  ⟨"python_oracle", .tested, "check.sh: check_vectors.py (written from PREREGISTRATION.md: a queue BFS with a depth bound) on `generate out`",
    s!"on all {st.lines} lines both columns equal the oracle (0 mismatched)"⟩
]

def places : String → Option (Report.Target × Report.Layer) := fun _ => some (.shared, .model)

#guard Report.allPlaced places (claims {})

def main (args : List String) : IO UInt32 := do
  let ["out", dir] := args | IO.eprintln "usage: generate out DIR"; pure 2
  let h ← IO.FS.Handle.mk s!"{dir}/vectors.txt" .write
  let mut st : Stats := {}
  for (fam, g, ks, direct) in groups do
    for s in List.range g.n do
      for k in ks do
        for ((a, b), v) in (evalAll direct g s k).zipIdx do
          h.putStrLn s!"vec {st.lines} {fam} {g.n} {s} {k} {v} {edgesText g} {if direct then "direct" else "memo"} atmost={bit a} iter={bit b}"
          st := { st with lines := st.lines + 1, agree := st.agree + (if a == b then 1 else 0)
                          trues := st.trues + (if a then 1 else 0), atN := st.atN + (if v == g.n then 1 else 0)
                          direct := st.direct + (if direct then 1 else 0)
                          families := match st.families.find? (·.1 == fam) with
                            | some _ => st.families.map fun (f, c) => if f == fam then (f, c + 1) else (f, c)
                            | none => st.families ++ [(fam, 1)] }
  h.flush
  IO.FS.writeFile s!"{dir}/stats.txt" (s!"lines: {st.lines}\nagree: {st.agree} of {st.lines}\n" ++
    s!"true entries: {st.trues}\nlines with v = n: {st.atN}\ndirect: {st.direct}\n")
  let m ← IO.ofExcept (Report.placedClaimsJson 1 places (claims st))
  IO.FS.writeFile s!"{dir}/manifest.json" (Json.objectLines 0 [("model", Json.str "the least fixed point of experiments/reachability-lfp as the Boolean at-most-k closure of experiments/semiring-graph"), ("claims", m)] ++ "\n")
  pure (if st.agree == st.lines then 0 else 1)
