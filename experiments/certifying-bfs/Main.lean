import CertifyingBfs
import Evidentc

/-!
Generator. `vectors` prints the test cases: every graph of PREREGISTRATION.md, section 7, with
the certificate of the Lean BFS (`CertifyingBfs.bfs`, unproven) and each applicable negative
control of section 6, with the verdict of the Lean checker (`CertifyingBfs.check`, compiled) and
of its structural part (`CertifyingBfs.checkCore`). `stats` prints the counts of the graphs and
of the cases. `manifest` prints the claims.

Usage: `lake exe generate (vectors | stats | manifest)`.

Vectors format, five lines per case:

```
case ID FAMILY CONTROL VERDICT CORE
graph N S M U0 V0 U1 V1 …
dist D0 D1 …
parent P0 P1 …
digest HEX
```

`VERDICT` and `CORE` are `1` (accepted) or `0` (rejected) by `check` and `checkCore`. A label or
parent `none` is printed as `-`. `CONTROL` is `honest` or one of `shift`, `parent-not-edge`,
`unreachable-claimed`, `reachable-claimed`, `other-graph`, `empty-graph` (section 6), or
`too-small`, `longer-tree` (added after the pre-registration, README.md).
-/

open CertifyingBfs Evidentc

/-! ## Pseudo-random numbers (SplitMix64, only to spread the choices) -/

def seed : UInt64 := 0xCE27B52026

def splitmix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), s)

/-- A number below `n` (`n > 0`) and the next state. -/
def below (s : UInt64) (n : Nat) : Nat × UInt64 :=
  let (z, s) := splitmix s
  (z.toNat % n, s)

/-- A number in `lo..hi`, both included. -/
def between (s : UInt64) (lo hi : Nat) : Nat × UInt64 :=
  let (k, s) := below s (hi - lo + 1)
  (lo + k, s)

/-! ## Graphs (PREREGISTRATION.md, section 7) -/

def denseCount : Nat := 200
def sparseCount : Nat := 300
def disconnectedCount : Nat := 200

/-- Every ordered pair, self-loops included, an edge with probability 1/2. -/
def dense (s : UInt64) : (Graph × Nat) × UInt64 := Id.run do
  let (n, s) := between s 1 24
  let mut s := s
  let mut es := #[]
  for u in [0:n] do
    for v in [0:n] do
      let (b, s') := below s 2
      s := s'
      if b = 1 then es := es.push (u, v)
  let (src, s') := below s n
  ((⟨n, es.toList⟩, src), s')

/-- `m` edges with uniform ends. -/
def sparse (s : UInt64) : (Graph × Nat) × UInt64 := Id.run do
  let (n, s) := between s 1 64
  let (m, s) := between s 0 (2 * n)
  let mut s := s
  let mut es := #[]
  for _ in [0:m] do
    let (u, s') := below s n
    let (v, s'') := below s' n
    s := s''
    es := es.push (u, v)
  let (src, s') := below s n
  ((⟨n, es.toList⟩, src), s')

/-- Two parts, `0..k` with the source and `k..n`; edges inside each part, and a few from the
second part into the first. -/
def disconnected (s : UInt64) : (Graph × Nat) × UInt64 := Id.run do
  let (n, s) := between s 2 48
  let (k, s) := between s 1 (n - 1)
  let (m1, s) := between s 0 (2 * k)
  let (m2, s) := between s 0 (2 * (n - k))
  let (m3, s) := between s 0 4
  let mut s := s
  let mut es := #[]
  for _ in [0:m1] do
    let (u, s1) := below s k
    let (v, s2) := below s1 k
    s := s2
    es := es.push (u, v)
  for _ in [0:m2] do
    let (u, s1) := below s (n - k)
    let (v, s2) := below s1 (n - k)
    s := s2
    es := es.push (k + u, k + v)
  for _ in [0:m3] do
    let (u, s1) := below s (n - k)
    let (v, s2) := below s1 k
    s := s2
    es := es.push (k + u, v)
  let (src, s') := below s k
  ((⟨n, es.toList⟩, src), s')

def pathEdges (n : Nat) : List (Nat × Nat) := (List.range (n - 1)).map fun i => (i, i + 1)

/-- The fixed edge cases, with their names. `n = 0` is first. -/
def edgeCases : List (String × Graph × Nat) := [
  ("empty", ⟨0, []⟩, 0),
  ("single", ⟨1, []⟩, 0),
  ("single-loop", ⟨1, [(0, 0)]⟩, 0),
  ("single-loops", ⟨1, [(0, 0), (0, 0), (0, 0)]⟩, 0),
  ("multi-edge", ⟨2, [(0, 1), (0, 1), (0, 1)]⟩, 0),
  ("reverse-only", ⟨2, [(1, 0)]⟩, 0),
  ("isolated-source", ⟨6, [(1, 2), (2, 3), (3, 1), (4, 5), (5, 0), (1, 0)]⟩, 0),
  ("path-from-start", ⟨64, pathEdges 64⟩, 0),
  ("path-from-end", ⟨64, pathEdges 64⟩, 63),
  ("complete-loops", ⟨8, (List.range 8).flatMap fun u => (List.range 8).map fun v => (u, v)⟩, 3),
  ("out-star", ⟨10, (List.range 9).map fun i => (0, i + 1)⟩, 0),
  ("in-star", ⟨10, (List.range 9).map fun i => (i + 1, 0)⟩, 0),
  ("source-last", ⟨10, (List.range 9).map fun i => (i + 1, i)⟩, 9)]

/-- Every graph of the vectors, with its family and source. -/
def allGraphs : List (String × Graph × Nat) := Id.run do
  let mut s := seed
  let mut out := #[]
  for (name, count, gen) in [("dense", denseCount, dense), ("sparse", sparseCount, sparse),
      ("disconnected", disconnectedCount, disconnected)] do
    for _ in [0:count] do
      let ((g, src), s') := gen s
      s := s'
      out := out.push (name, g, src)
  for (_, g, src) in edgeCases do
    out := out.push ("edge", g, src)
  out.toList

/-! ## Cases -/

structure Case where
  family : String
  control : String
  graph : Graph
  source : Nat
  cert : Cert

/-- Pick one of `xs` (nonempty) pseudo-randomly. -/
def pick (s : UInt64) (xs : List Nat) : Nat × UInt64 :=
  let (k, s) := below s xs.length
  (xs.getD k 0, s)

/-- The honest case and every applicable control of one graph. -/
def casesOf (family : String) (g : Graph) (src : Nat) (s : UInt64) : List Case × UInt64 :=
  match bfs g src with
  | none =>
    -- n = 0: no source; empty arrays, the digest of the graph.
    ([⟨family, "empty-graph", g, src, ⟨#[], #[], bindingDigest g src⟩⟩], s)
  | some c => Id.run do
    let mut s := s
    let mut out := #[⟨family, "honest", g, src, c⟩]
    let others := reachedOthers g src c
    let unr := unreached g c
    let mk := fun (name : String) (r : Graph × Cert) => (⟨family, name, r.1, src, r.2⟩ : Case)
    if !others.isEmpty then
      let (v, s1) := pick s others
      let (w, s2) := pick s1 others
      let (x, s3) := pick s2 others
      let (y, s4) := pick s3 others
      s := s4
      out := out.push (mk "shift" (ctlShift g src c v))
      out := out.push (mk "too-small" (ctlTooSmall g src c y))
      out := out.push (mk "parent-not-edge" (ctlParentNotEdge g src c w))
      out := out.push (mk "reachable-claimed" (ctlReachableClaimed g src c x))
    if !unr.isEmpty then
      let (v, s1) := pick s unr
      s := s1
      out := out.push (mk "unreachable-claimed" (ctlUnreachableClaimed g src c v))
    let longer := ctlLongerTree g src c
    if longer.2.dist != c.dist then
      out := out.push (mk "longer-tree" longer)
    let (k, s1) := below s (max g.edges.length 1)
    s := s1
    out := out.push (mk "other-graph" (ctlOtherGraph g src c k))
    (out.toList, s)

def allCases : List Case := Id.run do
  let mut s := splitmix seed |>.1
  let mut out := #[]
  for (family, g, src) in allGraphs do
    let (cs, s') := casesOf family g src s
    s := s'
    out := out ++ cs.toArray
  out.toList

/-! ## Text -/

def optText : Option Nat → String
  | some x => toString x
  | none => "-"

def caseText (k : Nat) (c : Case) : String :=
  let b := fun (x : Bool) => if x then "1" else "0"
  let ends := c.graph.edges.flatMap fun e => [toString e.1, toString e.2]
  s!"case {k} {c.family} {c.control} {b (check c.graph c.source c.cert)} " ++
    s!"{b (checkCore c.graph c.source c.cert)}\n" ++
  " ".intercalate (["graph", toString c.graph.n, toString c.source,
    toString c.graph.edges.length] ++ ends) ++ "\n" ++
  " ".intercalate ("dist" :: c.cert.dist.toList.map optText) ++ "\n" ++
  " ".intercalate ("parent" :: c.cert.parent.toList.map optText) ++ "\n" ++
  s!"digest {c.cert.digest}"

/-! ## Counts -/

def controls : List String :=
  ["shift", "parent-not-edge", "unreachable-claimed", "reachable-claimed", "other-graph",
    "too-small", "longer-tree"]

def countIf {α} (xs : List α) (p : α → Bool) : Nat := (xs.filter p).length

/-- A repeated edge: one that occurs earlier in the list. -/
def repeatedEdges (g : Graph) : Nat := Id.run do
  let mut seen : List (Nat × Nat) := []
  let mut k := 0
  for e in g.edges do
    if seen.contains e then k := k + 1 else seen := e :: seen
  return k

structure Stats where
  graphs : Nat
  vertices : Nat
  edges : Nat
  selfLoops : Nat
  repeated : Nat
  reached : Nat
  unreachedCount : Nat
  cases : Nat
  honest : Nat
  honestAccepted : Nat
  /-- per control: applicable, rejected by `check`, accepted by `checkCore` -/
  perControl : List (String × Nat × Nat × Nat)
  emptyRejected : Nat
  families : List (String × Nat)
  deriving Inhabited

def stats : Stats :=
  let gs := allGraphs
  let cs := allCases
  let honest := cs.filter (·.control == "honest")
  { graphs := gs.length
    vertices := (gs.map (·.2.1.n)).foldl (· + ·) 0
    edges := (gs.map (·.2.1.edges.length)).foldl (· + ·) 0
    selfLoops := (gs.map fun (_, g, _) => countIf g.edges fun e => e.1 == e.2).foldl (· + ·) 0
    repeated := (gs.map fun (_, g, _) => repeatedEdges g).foldl (· + ·) 0
    reached := (honest.map fun c => countIf c.cert.dist.toList (·.isSome)).foldl (· + ·) 0
    unreachedCount := (honest.map fun c => countIf c.cert.dist.toList (·.isNone)).foldl (· + ·) 0
    cases := cs.length
    honest := honest.length
    honestAccepted := countIf honest fun c => check c.graph c.source c.cert
    perControl := controls.map fun k =>
      let ks := cs.filter (·.control == k)
      (k, ks.length, countIf ks (fun c => !check c.graph c.source c.cert),
        countIf ks fun c => checkCore c.graph c.source c.cert)
    emptyRejected := countIf (cs.filter (·.control == "empty-graph"))
      fun c => !check c.graph c.source c.cert
    families := ["dense", "sparse", "disconnected", "edge"].map fun f =>
      (f, countIf gs fun (g, _) => g == f) }

def statsLines (st : Stats) : List String :=
  [s!"graphs: {st.graphs}", s!"vertices: {st.vertices}", s!"edges: {st.edges}",
   s!"self-loops: {st.selfLoops}", s!"repeated edges: {st.repeated}",
   s!"reached vertices: {st.reached}", s!"unreached vertices: {st.unreachedCount}",
   s!"cases: {st.cases}", s!"honest accepted: {st.honestAccepted} of {st.honest}",
   s!"empty graph rejected: {st.emptyRejected}"] ++
  st.families.map (fun (f, n) => s!"family {f}: {n}") ++
  st.perControl.map fun (k, n, r, core) =>
    s!"control {k}: rejected {r} of {n} (structure alone accepted {core})"

/-! ## Manifest -/

-- Evidence names below must exist; the build fails if a theorem is renamed or removed.
example := @check_chain
example := @check_path
example := @check_shortest
example := @check_dist_iff
example := @check_none_iff
example := @check_reachable_iff
example := @check_edge
example := @check_binding
example := @check_shape
example := @check_empty
example := @CertifyingBfs.Example.cert_core
example := @CertifyingBfs.Example.shifted_rejected
example := @CertifyingBfs.Example.unreachable_claimed_rejected

/-- The number of cases on which each variant of the Rust checker (vectors_cpu.rs --mutant)
gives another verdict than the Lean checker, as it reported them; check.sh verifies these. -/
def mutantDetections : List (String × Nat) := [
  ("skip-parent-edge", 691), ("skip-edge-inequality", 194), ("skip-level", 273),
  ("skip-digest", 712)]

structure GraphTiming where
  name : String
  n : String
  m : String
  bfs : String
  digest : String
  core : String
  check : String
  ratioCore : String
  ratioCheck : String

structure Timing where
  date : String
  rustc : String
  host : String
  cpu : String
  cores : String
  repetitions : String
  graphs : List GraphTiming
  maxCore : String
  maxCheck : String

/-- The values of records/timing.json (measure.py); check.sh verifies the claims against the
record (tested-claims.txt). -/
def timing : Timing :=
  { date := "2026-12-06", rustc := "1.97.1", host := "x86_64 Linux", cpu := "Intel(R) Xeon(R) Processor"
    cores := "4", repetitions := "11"
    graphs := [
      ⟨"sparse", "1048576", "4194304", "176.3", "145.6", "81.0", "223.1", "0.46", "1.27"⟩,
      ⟨"dense", "2048", "2097152", "11.5", "63.4", "4.9", "68.2", "0.43", "5.94"⟩,
      ⟨"half-unreachable", "1048576", "4194304", "110.3", "141.1", "57.2", "195.2", "0.52", "1.77"⟩,
      ⟨"path", "1048576", "1048575", "28.1", "32.3", "10.5", "38.6", "0.37", "1.38"⟩]
    maxCore := "0.52", maxCheck := "5.94" }

def familyText (st : Stats) : String :=
  s!"{denseCount} dense (n in 1..24, each ordered pair an edge with probability 1/2), " ++
  s!"{sparseCount} sparse (n in 1..64, m in 0..2n, uniform ends), " ++
  s!"{disconnectedCount} disconnected (n in 2..48, two parts, the source in the first, edges " ++
  s!"inside each part and 0 to 4 from the second into the first) and {edgeCases.length} edge " ++
  s!"cases ({", ".intercalate (edgeCases.map (·.1))}): {st.graphs} graphs, {st.vertices} " ++
  s!"vertices, {st.edges} edges, {st.selfLoops} self-loops, {st.repeated} repeated edges, " ++
  s!"{st.reached} reached and {st.unreachedCount} unreached vertices"

def controlText (st : Stats) : String :=
  ", ".intercalate (st.perControl.map fun (k, n, r, _) => s!"{k} {r} of {n}")

def otherGraphCore (st : Stats) : Nat :=
  ((st.perControl.find? (·.1 == "other-graph")).map (·.2.2.2)).getD 0

def claims (st : Stats) : List Claim := [
  ⟨"path_witness", .proven, "CertifyingBfs.check_chain, CertifyingBfs.check_path",
    "for every graph g, source s and certificate c that check accepts, and every vertex v with dist[v] = some d: following parent from v for d steps gives a list of d + 1 vertices from s to v in which every two consecutive vertices form an edge of g (IsWalk), and Path g s v d; whoever produced the certificate"⟩,
  ⟨"shortest_distance", .proven, "CertifyingBfs.check_shortest, CertifyingBfs.check_dist_iff",
    "for every accepted certificate, no walk from s to v is shorter than dist[v]: dist[v] = some d exactly when d is the length of a shortest walk from s to v. Edges have length 1, so there are no negative cycles; weighted graphs are out of scope"⟩,
  ⟨"reachability_labels", .proven, "CertifyingBfs.check_none_iff, CertifyingBfs.check_reachable_iff",
    "for every accepted certificate and every vertex v (also one out of range, which has no label), dist[v] = none exactly when v is not reachable from s, where Reachable is defined by walks of g, independently of the checker"⟩,
  ⟨"edge_inequality", .proven, "CertifyingBfs.check_edge",
    "for every accepted certificate and every edge (u, v) with u reachable from s: v is reachable, and dist[v] ≤ dist[u] + 1"⟩,
  ⟨"binding_and_shape", .proven, "CertifyingBfs.check_binding, CertifyingBfs.check_shape, CertifyingBfs.check_empty",
    "an accepted certificate carries the binding digest of the graph and source it is checked with (SHA-256 of BFS1 and the 32-bit little-endian words n, s, m and the edge ends), has n labels and n parents, s < n, and every edge has both ends below n; a graph with no vertex is rejected. The soundness claims above use only the structural conditions, not the digest"⟩,
  ⟨"example_decided", .proven, "CertifyingBfs.Example.cert_core, CertifyingBfs.Example.shifted_rejected, CertifyingBfs.Example.unreachable_claimed_rejected (decide, by the kernel)",
    "on a graph of 5 vertices with a self-loop, a repeated edge and an unreachable vertex, the structural conditions accept the BFS certificate, and reject it with one label shifted and with the unreachable vertex claimed through a missing edge"⟩,
  ⟨"binding_collision_free", .assumed, "SHA-256 (FIPS 180-4) as implemented by Evidentc.Sha256, checked against standard vectors at build time; the injectivity of the encoding below 2^32 is argued in the README, not proven",
    "two different graphs or sources (with n, m below 2^32) do not give the same binding digest; so a certificate presented with another graph than its own is rejected. This is integrity against mix-ups, not authentication: anyone can recompute the digest of any graph, and forged certificates are rejected by the structural conditions, not by the digest"⟩,
  ⟨"checker_linear_time", .assumed, "an argument about the code in the README (one pass over the vertices, two over the edges, SHA-256 over 3 + 2m words, constant-time array reads); no cost model in Lean",
    "the Lean checker and the Rust checker take O(n + m) steps on a graph of n vertices and m edges"⟩,
  ⟨"lean_vectors", .tested,
    "check.sh: `generate vectors` and `generate stats` (the Lean BFS CertifyingBfs.bfs, unproven, and the Lean checker CertifyingBfs.check, compiled)",
    s!"on {familyText st}: the Lean checker accepted {st.honestAccepted} of the {st.honest} certificates of the Lean BFS, rejected {st.emptyRejected} of the 1 certificates for the graph without vertices, and rejected the controls {controlText st}; the structure alone accepted {otherGraphCore st} of the other-graph controls, which only the digest rejects"⟩,
  ⟨"python_oracle", .tested,
    "check.sh: check_vectors.py (written from PREREGISTRATION.md, not from the Lean code: its own BFS and the digest by hashlib) on `generate vectors`",
    s!"on the {st.honest} honest certificates, the labels of the Lean BFS equal the distances of the Python BFS, every parent is an edge one level closer, and the digests equal hashlib's; on all {st.cases} cases the digest equals that of the graph presented exactly when the control is not other-graph"⟩,
  ⟨"rust_checker_agrees", .tested,
    "check.sh: vectors_cpu.rs with bfs_cert.rs (a checker, a BFS and SHA-256 written by hand in Rust from PREREGISTRATION.md, not generated), compiled with rustc 1.97.1 on x86_64 Linux, on `generate vectors`",
    s!"on all {st.cases} cases the Rust checker gave the verdict of the Lean checker (0 mismatched), and the structural part that of checkCore; it rejected the controls {controlText st}; on the {st.honest} graphs with a vertex the Rust BFS gave the labels of the Lean BFS and the Rust checker accepted its certificate. This tests the Rust code on these cases only; nothing about it is proven"⟩,
  ⟨"rust_checker_mutants", .tested,
    "check.sh: vectors_cpu.rs --mutant VARIANT (bfs_cert.rs with one condition of the checker left out), compiled with rustc 1.97.1 on x86_64 Linux, on `generate vectors`",
    s!"each variant gives a verdict other than the Lean checker's on some case; the number of cases (of {st.cases}) on which it differs: " ++
      ", ".intercalate (mutantDetections.map fun (m, n) => s!"{m} {n}") ++
      ". Without the controls too-small and longer-tree, added after the pre-registration, skip-edge-inequality and skip-level were not detected"⟩,
  ⟨"checker_cost", .tested,
    s!"measure.py (run by hand, not in CI), recorded in records/timing.json (run of {timing.date}): bench.rs and bfs_cert.rs compiled with rustc {timing.rustc} -O on {timing.host}, {timing.cpu}, {timing.cores} logical CPUs, {timing.repetitions} repetitions on a shared machine",
    s!"median times in milliseconds of the Rust BFS (adjacency from the edge list and traversal), of the checker without the digest, and the ratio: " ++
      "; ".intercalate (timing.graphs.map fun t =>
        s!"{t.name} (n {t.n}, m {t.m}) BFS {t.bfs}, checker without digest {t.core}, ratio {t.ratioCore}") ++
      s!". The largest ratio, {timing.maxCore}, is within the bound 1.0 that PREREGISTRATION.md (H9) registered. One run on one machine: an observation, not a guarantee"⟩,
  ⟨"checker_cost_with_digest", .refuted,
    s!"measure.py, recorded in records/timing.json (run of {timing.date}), as for checker_cost",
    s!"PREREGISTRATION.md (H9) predicted the checker with the digest within 3.0 times the BFS on every timing graph; median times in milliseconds of the digest and of the full checker, and the ratio to the BFS: " ++
      "; ".intercalate (timing.graphs.map fun t =>
        s!"{t.name} digest {t.digest}, checker {t.check}, ratio {t.ratioCheck}") ++
      s!". The largest ratio is {timing.maxCheck}, on the dense graph, where SHA-256 over the 2^21 edges costs more than the BFS over 2^11 vertices: the prediction is refuted there"⟩,
  ⟨"checker_complete", .unknown, "none: not proven (PREREGISTRATION.md, section 8); tested on the vectors only (lean_vectors, rust_checker_agrees)",
    "that check accepts the certificate of every correct BFS on every graph with a vertex"⟩,
  ⟨"rust_checker_all_inputs", .unknown, "none: the Rust checker is written by hand and is not proven; the IR of evidentc has loops of constant counts over one array of fixed length, so it does not express a checker for graphs of any size without changes, which this experiment does not make",
    "that the Rust checker equals the Lean checker on every input, beyond the tested ones"⟩,
  ⟨"wgsl_checker", .unknown, "none: not produced (PREREGISTRATION.md, section 8)",
    "a WGSL checker and its agreement with the Lean checker"⟩
]

/-- The target and the layer of the claims that the shared table `Report.place` does not place. -/
def places : String → Option (Report.Target × Report.Layer)
  | "path_witness" | "shortest_distance" | "reachability_labels" | "edge_inequality"
  | "binding_and_shape" | "example_decided" | "binding_collision_free" | "checker_complete"
  | "lean_vectors" | "python_oracle" => some (.shared, .model)
  | "checker_linear_time" | "rust_checker_agrees" | "rust_checker_all_inputs"
  | "rust_checker_mutants" | "checker_cost" | "checker_cost_with_digest" =>
    some (.rust, .execution)
  | "wgsl_checker" => some (.wesl, .execution)
  | _ => none

-- The ids do not depend on the counts, so the check needs no vectors.
#guard Report.allPlaced places (claims default)

def manifest : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "a checker of breadth-first-search certificates (distance labels, parents and a binding digest) for single-source reachability and unweighted shortest paths in finite directed graphs, proven sound against walks defined independently of it"),
    ("claims", (← Report.placedClaimsJson 1 places (claims stats)))]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["vectors"] =>
    let out ← IO.getStdout
    for (c, k) in allCases.zipIdx do
      out.putStrLn (caseText k c)
    pure 0
  | ["stats"] =>
    for l in statsLines stats do IO.println l
    pure 0
  | ["manifest"] => IO.println (← IO.ofExcept manifest); pure 0
  | _ =>
    IO.eprintln "usage: generate (vectors | stats | manifest)"
    pure 2
