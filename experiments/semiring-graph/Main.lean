import SemiringGraph
import CertifyingBfs
import Evidentc

/-!
Generator. `vectors` prints the test cases of PREREGISTRATION.md, section 9, each with the rows
that every Lean realization gives; `stats` prints the counts; `manifest` prints the claims.

Usage: `lake exe generate (out DIR | vectors | stats | manifest)`; `out DIR` writes the three
files `vectors.txt`, `stats.txt` and `manifest.json` in one pass.

One line per case (graph, source `s`, number of steps `k`):

```
case ID FAMILY N S K EDGES exact=ROW atmost=ROW coo=ROW csr=ROW jacobi=ROW inplace=ROW
  bexact=BITS batmost=BITS bfs=ROW check=0|1 sat=WORDS wrap=WORDS
```

(on one line). `EDGES` is `u:v:w,…` in the order of the edge list, or `-`. A `ROW` has `N`
entries separated by commas, each a natural number or `inf`; `BITS` has `N` characters `0` or
`1`; `WORDS` has `N` decimal `u32` words.

* `exact`: `k` dense products from the unit vector of `s` with `wAdj` (the row `s` of the `k`-th
  min-plus power, `viter_unit`); `atmost`: the same with `ident ⊕ wAdj`;
* `coo`, `csr`: `k` products by `vmulCoo` over the entries and by `vmulCsr` over `buildCsr`;
* `jacobi`, `inplace`: `k` rounds of `bfJacobi` and of `bfInPlace`;
* `bexact`, `batmost`: the Boolean rows of the graph without weights;
* `bfs`: the labels of `CertifyingBfs.bfs` (unproven), `-` for none; `check`: the verdict of
  `CertifyingBfs.check` on its certificate;
* `sat`, `wrap`: the at-most-`k` rows of `sat32` and `wrap32` with the clamped adjacency;
* `counts`: `coo:A:M,csr:A:M,jacobi:A:M,dense:A:M,mpow:A:M`, the additions and multiplications
  that the counted realizations of `Cost.lean` report (`countsText`).

Between two steps each vector, and each adjacency, is stored in an array (`memoV`, `memoM`),
because the definitions are functions and would be evaluated again at every read. The array
returns the function's value at every index below `N`, which is all that a product reads.
-/

open SemiringGraph Evidentc

-- Closed terms (such as `stats allCases`) would otherwise be evaluated when the program starts.
set_option compiler.extract_closed false

/-! ## Evaluation with arrays -/

/-- The values below `n`, in an array. -/
def arrV {α : Type} (n : Nat) (f : Vec α) : Array α := Array.ofFn (n := n) fun i => f i.val

/-- A stored vector. It is a structure, not a function, so that the compiler does not turn a
function returning it into one that takes the index (and builds the array at every read). -/
structure SV (α : Type) where
  get : Vec α

structure SM (α : Type) where
  get : Mat α

/-- An array read as a vector. The array is a parameter, so it is built once, before the call. -/
@[noinline] def mkSV {α : Type} (z : α) (a : Array α) : SV α := ⟨fun j => a.getD j z⟩

/-- An array of rows read as a matrix, as `mkSV`. -/
@[noinline] def mkSM {α : Type} (z : α) (a : Array (Array α)) : SM α :=
  ⟨fun i j => (a.getD i #[]).getD j z⟩

def memoV {α : Type} (n : Nat) (z : α) (f : Vec α) : SV α := mkSV z (arrV n f)

def memoM {α : Type} (n : Nat) (z : α) (A : Mat α) : SM α :=
  mkSM z (Array.ofFn (n := n) fun i => Array.ofFn (n := n) fun j => A i.val j.val)

/-- `k` steps `x := step x`, the vector stored after each. -/
def steps {α : Type} (n : Nat) (z : α) (step : Vec α → Vec α) (x : Vec α) : Nat → SV α
  | 0 => memoV n z x
  | k + 1 => memoV n z (step (steps n z step x k).get)

/-- `k` products from the unit vector of `s` with a stored matrix. -/
@[noinline] def denseSteps {α : Type} (S : SR α) (n : Nat) (A : SM α) (s k : Nat) : SV α :=
  steps n S.zero (fun x => vmul S n x A.get) (unit S s) k

def denseRow {α : Type} (S : SR α) (n : Nat) (A : Mat α) (s k : Nat) : SV α :=
  denseSteps S n (memoM n S.zero A) s k

def atMostRow {α : Type} (S : SR α) (n : Nat) (A : Mat α) (s k : Nat) : SV α :=
  denseRow S n (madd S (ident S) A) s k

@[noinline] def cooSteps (n : Nat) (es : List (Nat × Nat × MinPlus)) (s k : Nat) : SV MinPlus :=
  steps n .inf (fun x => vmulCoo minPlus x es) (unit minPlus s) k

@[noinline] def csrSteps (n : Nat) (c : Csr MinPlus) (s k : Nat) : SV MinPlus :=
  steps n .inf (fun x => vmulCsr minPlus n x c) (unit minPlus s) k

@[noinline] def jacobiSteps (n : Nat) (es : List (Nat × Nat × MinPlus)) (s k : Nat) : SV MinPlus :=
  steps n .inf (fun d => pushAll minPlus d d es) (unit minPlus s) k

/-- One in-place round, the vector stored after each edge. -/
def inPlaceRound (n : Nat) (es : List (Nat × Nat × MinPlus)) (d : Vec MinPlus) : Vec MinPlus :=
  (es.foldl (fun (d : SV MinPlus) e => memoV n .inf (push minPlus d.get d.get e)) ⟨d⟩).get

@[noinline] def inPlaceSteps (n : Nat) (es : List (Nat × Nat × MinPlus)) (s k : Nat) :
    SV MinPlus :=
  steps n .inf (inPlaceRound n es) (unit minPlus s) k

/-! ## Cases -/

structure Case where
  family : String
  g : WGraph
  s : Nat
  k : Nat

def mpText : MinPlus → String
  | .fin w => toString w
  | .inf => "inf"

def rowText {α : Type} (n : Nat) (f : α → String) (x : Vec α) : String :=
  ",".intercalate ((List.range n).map fun j => f (x j))

def edgesText (g : WGraph) : String :=
  if g.edges.isEmpty then "-"
  else ",".intercalate (g.edges.map fun (u, v, w) => s!"{u}:{v}:{w}")

structure Result where
  exact : SV MinPlus
  atmost : SV MinPlus
  coo : SV MinPlus
  csr : SV MinPlus
  jacobi : SV MinPlus
  inplace : SV MinPlus
  bexact : SV Bool
  batmost : SV Bool
  bfs : SV (Option Nat)
  check : Bool
  sat : SV UInt32
  wrap : SV UInt32
  counts : String

def cntText (c : Cnt) : String := s!"{c.1}:{c.2}"

/-- The operation counts of the counted realizations (`Cost.lean`): one entry-list product, one
CSR product and `k` Jacobi rounds on every case; `k` dense vector steps and `k` dense matrix
products only when `n ≤ 4` and `k ≤ 4` (`-` otherwise), where they are cheap to evaluate. -/
@[noinline] def countsText (g : WGraph) (csr : Csr MinPlus) (s k : Nat) : String :=
  let n := g.n
  let x := unit minPlus s
  let small := n ≤ 4 && k ≤ 4
  let dense := if small then cntText (kstepC minPlus n (wAdj g) x k).2 else "-"
  let mpow := if small then cntText (mpowC minPlus n (wAdj g) k).2 else "-"
  s!"coo:{cntText (pushAllC minPlus x (fun _ => .inf) g.entries).2}," ++
  s!"csr:{cntText (pushAllC minPlus x (fun _ => .inf) (csrEntries .inf n csr)).2}," ++
  s!"jacobi:{cntText (bfJacobiC g s k).2},dense:{dense},mpow:{mpow}"

/-- The labels of a certificate below `n`. -/
@[noinline] def certRow (n : Nat) (cert : Option CertifyingBfs.Cert) : Array (Option Nat) :=
  match cert with
  | some ct => arrV n (CertifyingBfs.distAt ct)
  | none => Array.replicate n none

def run (c : Case) : Result :=
  let g := c.g
  let n := g.n
  let es := g.entries
  let csr := buildCsr n es
  let ug := g.unweighted
  let cert := CertifyingBfs.bfs ug c.s
  { exact := denseRow minPlus n (wAdj g) c.s c.k
    atmost := atMostRow minPlus n (wAdj g) c.s c.k
    coo := cooSteps n es c.s c.k
    csr := csrSteps n csr c.s c.k
    jacobi := jacobiSteps n es c.s c.k
    inplace := inPlaceSteps n es c.s c.k
    bexact := denseRow boolSR n (boolAdj ug) c.s c.k
    batmost := atMostRow boolSR n (boolAdj ug) c.s c.k
    bfs := mkSV none (certRow n cert)
    check := match cert with
      | some ct => CertifyingBfs.check ug c.s ct
      | none => false
    sat := atMostRow sat32 n (satAdj g) c.s c.k
    wrap := atMostRow wrap32 n (satAdj g) c.s c.k
    counts := countsText g csr c.s c.k }

def caseText (id : Nat) (c : Case) (r : Result) : String :=
  let n := c.g.n
  let b : Bool → String := fun x => if x then "1" else "0"
  let o : Option Nat → String := fun x => match x with | some d => toString d | none => "-"
  s!"case {id} {c.family} {n} {c.s} {c.k} {edgesText c.g} " ++
  s!"exact={rowText n mpText r.exact.get} atmost={rowText n mpText r.atmost.get} " ++
  s!"coo={rowText n mpText r.coo.get} csr={rowText n mpText r.csr.get} " ++
  s!"jacobi={rowText n mpText r.jacobi.get} inplace={rowText n mpText r.inplace.get} " ++
  s!"bexact={"".intercalate ((List.range n).map fun j => b (r.bexact.get j))} " ++
  s!"batmost={"".intercalate ((List.range n).map fun j => b (r.batmost.get j))} " ++
  s!"bfs={rowText n o r.bfs.get} check={b r.check} " ++
  s!"sat={rowText n toString r.sat.get} wrap={rowText n toString r.wrap.get} counts={r.counts}"

/-! ## Pseudo-random numbers (SplitMix64, only to spread the choices) -/

def seed : UInt64 := 0x5E31A2026

def splitmix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), s)

def below (s : UInt64) (n : Nat) : Nat × UInt64 :=
  let (z, s) := splitmix s
  (z.toNat % n, s)

def between (s : UInt64) (lo hi : Nat) : Nat × UInt64 :=
  let (k, s) := below s (hi - lo + 1)
  (lo + k, s)

/-! ## Graphs (PREREGISTRATION.md, section 9) -/

/-- Every edge set on `n` vertices, weight 1. -/
def allEdgeSets (n : Nat) : List WGraph :=
  let pairs := (List.range n).flatMap fun u => (List.range n).map fun v => (u, v)
  (List.range (2 ^ (n * n))).map fun mask =>
    ⟨n, (pairs.zipIdx.filter fun (_, i) => mask >>> i % 2 == 1).map fun ((u, v), _) => (u, v, 1)⟩

/-- `n = 2`, each ordered pair absent or of weight 0, 1 or 3. -/
def weighted2 : List WGraph :=
  let pairs := [(0, 0), (0, 1), (1, 0), (1, 1)]
  (List.range 256).map fun code =>
    ⟨2, (pairs.zipIdx.filterMap fun ((u, v), i) =>
      match code / 4 ^ i % 4 with
      | 0 => none
      | 1 => some (u, v, 0)
      | 2 => some (u, v, 1)
      | _ => some (u, v, 3))⟩

/-- Every graph of `weighted2` with one edge repeated with its weight plus 2. -/
def weighted2Repeated : List WGraph :=
  weighted2.flatMap fun g => g.edges.map fun (u, v, w) => ⟨2, g.edges ++ [(u, v, w + 2)]⟩

def pathG (n : Nat) (w : Nat → Nat) : WGraph := ⟨n, (List.range (n - 1)).map fun i => (i, i + 1, w i)⟩

def families : List (String × WGraph) :=
  [("path", pathG 64 fun i => i % 7 + 1),
   ("cycle", ⟨16, (List.range 16).map fun i => (i, (i + 1) % 16, i % 3 + 1)⟩),
   ("complete", ⟨8, (List.range 8).flatMap fun u => (List.range 8).map fun v => (u, v, (u * 3 + v * 5) % 11)⟩),
   ("out-star", ⟨16, (List.range 15).map fun i => (0, i + 1, i + 1)⟩),
   ("in-star", ⟨16, (List.range 15).map fun i => (i + 1, 0, i + 1)⟩),
   ("two-components", ⟨20, (List.range 9).map (fun i => (i, i + 1, 2)) ++
      (List.range 9).map (fun i => (i + 10, i + 11, 1)) ++ [(15, 3, 4)]⟩),
   ("zero-cycle", ⟨6, [(0, 1, 0), (1, 2, 0), (2, 0, 0), (2, 3, 5), (3, 4, 0), (4, 3, 0), (4, 5, 1)]⟩),
   ("repeated", ⟨5, [(0, 1, 9), (0, 1, 4), (0, 1, 6), (1, 2, 3), (1, 2, 1), (2, 2, 0), (2, 3, 7), (2, 3, 7), (3, 4, 2)]⟩),
   ("isolated-source", ⟨6, [(1, 2, 1), (2, 3, 1), (3, 1, 1), (4, 5, 2)]⟩),
   ("near-2^31", pathG 4 fun _ => 2 ^ 31),
   ("max-weight", ⟨3, [(0, 1, 4294967294), (1, 2, 4294967294), (0, 2, 4294967294)]⟩),
   ("max-weight-plus-one", ⟨3, [(0, 1, 4294967294), (1, 2, 1)]⟩)]

def randomCount : Nat := 300

def randomGraphs : List (WGraph × Nat) := Id.run do
  let mut s := seed
  let mut out := #[]
  for _ in List.range randomCount do
    let (n, s1) := between s 1 64
    let (m, s2) := between s1 0 (4 * n)
    s := s2
    let mut es := #[]
    for _ in List.range m do
      let (u, s3) := below s n
      let (v, s4) := below s3 n
      let (w, s5) := between s4 0 1000
      s := s5
      es := es.push (u, v, w)
    let (src, s6) := below s n
    s := s6
    out := out.push (⟨n, es.toList⟩, src)
  return out.toList

/-- `0, 1, 2, n - 1, n, n + 3`, without repetitions. -/
def stepsFor (n : Nat) : List Nat := [0, 1, 2, n - 1, n, n + 3].eraseDups

def allCases : List Case :=
  (([1, 2, 3].flatMap fun n => (allEdgeSets n).flatMap fun g =>
      (List.range n).flatMap fun s => (List.range 5).map fun k => ⟨"bool-exhaustive", g, s, k⟩) ++
    (weighted2.flatMap fun g => [0, 1].flatMap fun s => (List.range 5).map fun k =>
      ⟨"weighted-exhaustive", g, s, k⟩) ++
    (weighted2Repeated.flatMap fun g => [0, 1].flatMap fun s => (List.range 5).map fun k =>
      ⟨"weighted-repeated", g, s, k⟩) ++
    (families.flatMap fun (f, g) => (stepsFor g.n).map fun k => ⟨f, g, 0, k⟩) ++
    (randomGraphs.flatMap fun (g, s) => (stepsFor g.n).map fun k => ⟨"random", g, s, k⟩))

/-! ## Counts -/

structure Stats where
  cases : Nat := 0
  vertices : Nat := 0
  edges : Nat := 0
  agree : Nat := 0
  satDiff : Nat := 0
  satEntries : Nat := 0
  wrapDiff : Nat := 0
  accepted : Nat := 0
  inplaceFull : Nat := 0
  small : Nat := 0
  inplaceFullEqual : Nat := 0
  families : List (String × Nat) := []
  deriving Inhabited

def vecEq {α : Type} [BEq α] (n : Nat) (x y : Vec α) : Bool :=
  (List.range n).all fun j => x j == y j

def countDiff (n : Nat) (sat : Vec UInt32) (exact : Vec MinPlus) : Nat :=
  ((List.range n).filter fun j => decode (sat j) != exact j).length

def addCase (st : Stats) (c : Case) (r : Result) : Stats :=
  let n := c.g.n
  let ok := vecEq n r.coo.get r.exact.get && vecEq n r.csr.get r.exact.get &&
    vecEq n r.jacobi.get r.atmost.get
  { st with
    cases := st.cases + 1, vertices := st.vertices + n, edges := st.edges + c.g.edges.length
    agree := st.agree + (if ok then 1 else 0)
    satDiff := st.satDiff + countDiff n r.sat.get r.atmost.get
    satEntries := st.satEntries + n
    wrapDiff := st.wrapDiff + countDiff n r.wrap.get r.atmost.get
    accepted := st.accepted + (if r.check then 1 else 0)
    small := st.small + (if n ≤ 4 && c.k ≤ 4 then 1 else 0)
    inplaceFull := st.inplaceFull + (if c.k == n - 1 then 1 else 0)
    inplaceFullEqual := st.inplaceFullEqual +
      (if c.k == n - 1 && vecEq n r.inplace.get r.atmost.get then 1 else 0)
    families := match st.families.find? (·.1 == c.family) with
      | some _ => st.families.map fun (f, k) => if f == c.family then (f, k + 1) else (f, k)
      | none => st.families ++ [(c.family, 1)] }

def stats (cases : List Case) : Stats :=
  cases.foldl (fun st c => addCase st c (run c)) {}

def statsLines (st : Stats) : List String :=
  [s!"cases: {st.cases}", s!"vertices: {st.vertices}", s!"edges: {st.edges}",
   s!"cases with n <= 4 and k <= 4: {st.small}",
   s!"coo, csr equal to exact and jacobi equal to atmost: {st.agree} of {st.cases}",
   s!"bfs certificates accepted: {st.accepted} of {st.cases}",
   s!"sat entries decoding to another value than atmost: {st.satDiff} of {st.satEntries}",
   s!"wrap entries decoding to another value than atmost: {st.wrapDiff} of {st.satEntries}",
   s!"inplace equal to atmost at k = n - 1: {st.inplaceFullEqual} of {st.inplaceFull}"] ++
  st.families.map fun (f, k) => s!"family {f}: {k}"

/-! ## Manifest -/

-- Evidence names below must exist; the build fails if a theorem is renamed or removed.
example := @boolSR_lawful
example := @minPlus_lawful
example := @sat32_lawful
example := @clamp_hom
example := @supp_hom
example := @mmul_assoc
example := @mpow_add
example := @viter_unit
example := @atMost_eq_sum
example := @hom_atMost
example := @bool_exact
example := @bool_atMost
example := @minPlus_exact
example := @minPlus_atMost
example := @supp_wAdj
example := @vmulCoo_eq
example := @vmulCsr_eq
example := @bfJacobi_eq
example := @bfs_atMost
example := @sat_atMost
example := @sat_decode_iff
example := @sat_decode_of_bound
example := @minPlus_stable
example := @bool_stable
example := @kstepC_eq
example := @mpowC_eq
example := @vmulCsr_count
example := @bfJacobiC_eq
example := @prediction_counts
example := @Controls.wrap_breaks
example := @Controls.repeated_dropped

/-- The number of cases on which each variant of the Rust code (vectors_cpu.rs --mutant) differs
from the Lean rows, as it reported them; check.sh verifies these. -/
def mutantDetections : List (String × Nat) :=
  [("csr-rowptr-shift", 13462), ("sat-no-overflow-test", 7567), ("jacobi-in-place", 526)]

/-- The values of records/timing.json (measure.sh, run once by hand); check.sh verifies the
claims against the record (tested-claims.txt). -/
structure Timing where
  date : String := "2026-12-06"
  rustc : String := "1.97.1"
  cpu : String := "Intel(R) Xeon(R) Processor"
  cores : String := "4"
  os : String := "Linux 6.18.44-fc-v1252"
  runs : String := "31"
  boolBfs : List String := ["0.041", "0.046", "0.084"]
  boolCsr : List String := ["2.503", "2.605", "4.505"]
  boolDense : List String := ["167.348", "168.593", "243.408"]
  mpCsr : List String := ["5.264", "5.328", "5.815"]
  mpDense : List String := ["1673.872", "6133.438", "8223.919"]
  ratio : String := "1151.2"

def timing : Timing := {}

/-- min, median and max in milliseconds. -/
def spread (xs : List String) : String :=
  match xs with
  | [a, b, c] => s!"min {a}, median {b}, max {c} ms"
  | _ => ""

def timingEvidence : String :=
  s!"measure.sh (run once by hand, not in CI), recorded in records/timing.json (run of {timing.date}): bench.rs, semiring_graph.rs and bfs_cert.rs compiled with rustc {timing.rustc} -C opt-level=3 on {timing.cpu}, {timing.cores} logical CPUs, {timing.os}, a shared development container (not dedicated); one untimed warm-up and {timing.runs} timed runs interleaved; one pseudo-random graph with n 1024, m 4096, weights 0..1000, source 0, k 1023, the representations built before timing; on this machine only"

def familyText (st : Stats) : String :=
  ", ".intercalate (st.families.map fun (f, k) => s!"{f} {k}")

def claims (st : Stats) : List Claim := [
  ⟨"semiring_laws", .proven,
    "SemiringGraph.boolSR_lawful, minPlus_lawful, sat32_lawful, boolSR_idem, minPlus_idem, sat32_idem, clamp_hom, supp_hom, xorSR_lawful",
    "the semiring laws (addition associative and commutative with identity zero, multiplication associative with two-sided identity one, zero annihilating on both sides, both distributive laws) hold for (Bool, or, and, false, true), for min-plus over the natural numbers with an explicit infinity (zero = inf, one = fin 0) and for u32 saturating min-plus (zero = 2^32 - 1, one = 0); the additions are idempotent; clamp (inf to 2^32 - 1, fin w to min w (2^32 - 1)) is a homomorphism from min-plus onto u32 saturating min-plus, and the support (inf to false) one onto the Boolean semiring"⟩,
  ⟨"dense_semantics", .proven,
    "SemiringGraph.ident_mul, mul_ident, mmul_assoc, mpow_add, viter_unit, atMost_eq_sum, hom_mpow, hom_atMost",
    "for every lawful semiring and dimension n: ident is a left and right identity of the product on indices below n, the dense matrix product is associative, the powers add up on indices below n, k vector-matrix products from the unit vector of s give the row s of the k-th power, and, for an idempotent addition, the k-th power of ident + A is the sum of the powers A^d for d <= k; a homomorphism commutes with the powers"⟩,
  ⟨"bool_reachability", .proven, "SemiringGraph.bool_exact, SemiringGraph.bool_atMost",
    "for every graph of certifying-bfs whose edges have both ends below n: the entry (s, v) of the k-th Boolean power of the adjacency is true exactly when CertifyingBfs.Path g s v k (a walk of k edges, defined without matrices), and, for v < n, that of (ident + A)^k exactly when there is a walk of at most k edges; k = 0 is the identity"⟩,
  ⟨"minplus_walks", .proven,
    "SemiringGraph.minPlus_exact, SemiringGraph.minPlus_atMost, SemiringGraph.Least.eq_inf_iff, SemiringGraph.Least.eq_fin_iff, SemiringGraph.supp_wAdj",
    "for every weighted graph with natural weights whose edges have both ends below n (repeated edges and self-loops allowed): the entry (s, v) of the k-th min-plus power of the adjacency is inf exactly when there is no walk of k edges from s to v, and fin w exactly when there is one of weight w and none lighter; for v < n the same for at most k edges with (ident + A)^k; the support of the min-plus adjacency is the Boolean adjacency of the graph without weights"⟩,
  ⟨"sparse_equals_dense", .proven,
    "SemiringGraph.vmulCoo_eq, SemiringGraph.vmulCsr_eq, SemiringGraph.csrEntries_buildCsr",
    "for every lawful semiring and every list of entries whose rows are below n: the product pushed entry by entry is the dense product with the matrix of the entries (repeated entries added) on every index, and the product over the CSR layout built by buildCsr (rows in order, stable inside a row) is the same; buildCsr is defined by its result, not as the counting sort of the Rust code"⟩,
  ⟨"traversals", .proven,
    "SemiringGraph.bfJacobi_eq, SemiringGraph.bfJacobi_least, SemiringGraph.bfs_atMost",
    "for every weighted graph with edges below n: k Bellman-Ford rounds that read only the labels of the previous round give the at-most-k min-plus row of s; for every graph, source and certificate accepted by CertifyingBfs.check, the at-most-k Boolean entry of v < n is true exactly when the certificate labels v with a distance at most k. The BFS that produces certificates and the in-place Bellman-Ford loop are not proven"⟩,
  ⟨"finite_precision", .proven,
    "SemiringGraph.sat_exact, SemiringGraph.sat_atMost, SemiringGraph.sat_decode_iff, SemiringGraph.sat_decode_of_bound",
    "for every weighted graph and k: the u32 saturating powers of the clamped adjacency are the clamped exact powers; an at-most-k entry decodes to the exact value exactly when that is inf or below 2^32 - 1; with edges below n, every weight at most c and k * c < 2^32 - 1, every at-most-k entry decodes to the exact value. Exact equality is not claimed beyond that bound"⟩,
  ⟨"stabilization", .proven, "SemiringGraph.minPlus_stable, SemiringGraph.bool_stable, SemiringGraph.pigeon, SemiringGraph.short_walk",
    "for every weighted graph with natural weights and edges below n, s < n, v < n and k >= n - 1: the at-most-k min-plus entry equals the at-most-(n - 1) entry; the same for the Boolean entry of every graph of certifying-bfs, through the support homomorphism"⟩,
  ⟨"static_costs", .proven,
    "SemiringGraph.dotC_eq, vmulC_eq, kstepC_eq, mmulC_eq, mpowC_eq, vmulCoo_count, vmulCsr_count, bfJacobiC_eq, prediction_counts",
    "each realization written with a counter of semiring additions and multiplications returns the value of the realization without the counter, and counts: dense vector-matrix product n^2 each, dense matrix product n^3, k dense vector steps k n^2, k dense matrix products k n^3, the entry-list and CSR products m (entries below n), k Bellman-Ford rounds k m; for n = 2^10 and m = 2^12, (n - 1) n^2 = 1072693248 against (n - 1) m = 4190208. A count of the model, not a time"⟩,
  ⟨"negative_controls", .proven,
    "SemiringGraph.Controls.wrap_breaks, wrap_not_lawful, saturation_beyond_bound, xor_loses_reachability, diamond_path, bad_zero, bad_zero_no_walk, out_of_range_edge, inPlace_not_edge_bound, repeated_dropped (decide +kernel on stated instances)",
    "on stated instances: the wrapping u32 sum gives an unreachable vertex the distance 0 and is not lawful; a walk of weight 2^32 decodes from u32 saturating as unreachable; the xor semiring (lawful) loses a vertex reached by two walks of two edges; the zero fin 0 gives a pair without walks the distance 0; a walk through a vertex at or above n is not seen by the matrix; one in-place Bellman-Ford round reaches a vertex two edges away; keeping only the first of repeated edges changes the min-plus entry and not the Boolean one"⟩,
  ⟨"lfp_relation", .unknown,
    "none: not attempted. Rule B of PREREGISTRATION.md, section 4: experiments/reachability-lfp was not on main when implementation started, so it is not a dependency and its definitions are not restated here",
    "that the at-most-k Boolean vector from unit s equals the (k + 1)-th iterate of the least-fixed-point iteration of experiments/reachability-lfp, and the at-most-(n - 1) vector its least fixed point"⟩,
  ⟨"lean_vectors", .tested,
    "check.sh: `generate vectors` and `generate stats` (the Lean definitions compiled, each vector stored in an array between steps)",
    s!"on {st.cases} cases ({familyText st}; {st.vertices} vertices and {st.edges} edges counted per case): the entry-list and CSR products equal the dense k-step row and the Jacobi rounds the at-most-k row on {st.agree} of {st.cases} cases; the Lean checker accepted {st.accepted} of the {st.cases} certificates of the Lean BFS; {st.satDiff} of {st.satEntries} u32 saturating entries and {st.wrapDiff} wrapping entries decode to another value than the exact at-most-k entry; the in-place Bellman-Ford row equals the at-most-k row at k = n - 1 on {st.inplaceFullEqual} of {st.inplaceFull} cases"⟩,
  ⟨"python_oracle", .tested,
    "check.sh: check_vectors.py (written from PREREGISTRATION.md, not from the Lean code: enumeration of walks for n <= 4 and k <= 4, a recurrence over the number of edges, a queue BFS, u32 saturating and wrapping models with masks) on `generate vectors`",
    s!"on all {st.cases} cases every field of the vectors equals the oracle (0 mismatched); the walk enumeration and the recurrence agree on the {st.small} cases with n <= 4 and k <= 4; the oracle's own counts of u32 entries decoding to another value ({st.satDiff} saturating, {st.wrapDiff} wrapping) and of in-place rows equal at k = n - 1 ({st.inplaceFullEqual}) equal the generator's; the additions and multiplications that the generator obtains from the counted realizations (one entry-list product, one CSR product and k Jacobi rounds on every case, k dense vector steps and k dense matrix products on the {st.small} cases with n <= 4 and k <= 4) equal the closed forms of PREREGISTRATION.md, section 10, computed by the oracle"⟩,
  ⟨"rust_agrees", .tested,
    "check.sh: vectors_cpu.rs with semiring_graph.rs (dense, entry-list, CSR with a counting sort, Jacobi and in-place Bellman-Ford, Boolean dense, u32 saturating and wrapping, written by hand from PREREGISTRATION.md) and the BFS bfs_arrays of experiments/certifying-bfs/bfs_cert.rs, compiled with rustc 1.97.1 on x86_64 Linux",
    s!"on all {st.cases} cases the Rust rows equal the Lean rows (0 mismatched). This tests the Rust code on these cases only; nothing about it is proven"⟩,
  ⟨"rust_mutants", .tested,
    "check.sh: vectors_cpu.rs --mutant VARIANT, on `generate vectors`",
    s!"each variant differs from the Lean rows on some case; the number of cases (of {st.cases}) on which it differs: " ++
      ", ".intercalate (mutantDetections.map fun (m, k) => s!"{m} {k}")⟩,
  ⟨"timing_t1", .tested, timingEvidence,
    s!"PREREGISTRATION.md (T1) predicted, for the Boolean at-most-k row, the BFS of certifying-bfs separated from and faster than the CSR product, and the CSR product than the dense one (separated: the [min, max] ranges of the timed runs do not overlap). Measured: BFS {spread timing.boolBfs}; CSR {spread timing.boolCsr}; dense {spread timing.boolDense}. The ranges are separated in the predicted order, so T1 is supported on this machine; nothing is claimed for other machines, compilers or targets"⟩,
  ⟨"timing_t2", .tested, timingEvidence,
    s!"PREREGISTRATION.md (T2) predicted, for the min-plus at-most-k row, the CSR Jacobi Bellman-Ford rounds separated from and faster than the dense products. Measured: CSR {spread timing.mpCsr}; dense {spread timing.mpDense}. Separated in the predicted order, so T2 is supported on this machine; the dense times vary by a factor of about 5 between runs on this shared machine"⟩,
  ⟨"timing_t3", .refuted, timingEvidence,
    s!"PREREGISTRATION.md (T3) predicted the ratio of the medians, dense over CSR min-plus, between 64 and 1024 (within a factor 4 of the static ratio n^2 / m = 256). Measured: {timing.ratio}, outside the interval: T3 is refuted on this machine. The static count model is not changed after the measurement"⟩,
  ⟨"rust_compiler_assumed", .assumed, "none: rustc is not checked",
    "rustc compiles the hand-written Rust code as written"⟩,
  ⟨"rust_all_inputs", .unknown, "none: the Rust code is written by hand and not proven",
    "that the Rust functions equal the Lean definitions on every input, beyond the tested ones"⟩,
  ⟨"generated_code", .unknown, "none: not attempted (PREREGISTRATION.md, sections 6 and 12)",
    "code generated through the evidentc IR for any realization"⟩
]

def places : String → Option (Report.Target × Report.Layer)
  | "semiring_laws" | "dense_semantics" | "bool_reachability" | "minplus_walks"
  | "sparse_equals_dense" | "traversals" | "finite_precision" | "stabilization"
  | "static_costs" | "negative_controls" | "lfp_relation" | "lean_vectors"
  | "python_oracle" | "generated_code" => some (.shared, .model)
  | "rust_agrees" | "rust_mutants" | "rust_compiler_assumed" | "rust_all_inputs"
  | "timing_t1" | "timing_t2" | "timing_t3" => some (.rust, .execution)
  | _ => none

#guard Report.allPlaced places (claims default)

def manifest (st : Stats) : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "reachability and bounded least-weight walks as matrix powers over the Boolean and min-plus semirings, with sparse, traversal and u32 saturating realizations and their proven relations"),
    ("claims", (← Report.placedClaimsJson 1 places (claims st)))]

/-- `out DIR` writes DIR/vectors.txt, DIR/stats.txt and DIR/manifest.json in one pass. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["out", dir] =>
    let mut st : Stats := {}
    let h ← IO.FS.Handle.mk s!"{dir}/vectors.txt" .write
    for (c, id) in allCases.zipIdx do
      let r := run c
      h.putStrLn (caseText id c r)
      st := addCase st c r
    h.flush
    IO.FS.writeFile s!"{dir}/stats.txt" ("\n".intercalate (statsLines st) ++ "\n")
    IO.FS.writeFile s!"{dir}/manifest.json" ((← IO.ofExcept (manifest st)) ++ "\n")
    if st.agree != st.cases then
      IO.eprintln "a sparse or traversal row differs from the dense one"; return 1
    pure 0
  | ["vectors"] =>
    let out ← IO.getStdout
    for (c, id) in allCases.zipIdx do
      out.putStrLn (caseText id c (run c))
    pure 0
  | ["stats"] =>
    for l in statsLines (stats allCases) do IO.println l
    pure 0
  | ["manifest"] => IO.println (← IO.ofExcept (manifest (stats allCases))); pure 0
  | _ =>
    IO.eprintln "usage: generate (out DIR | vectors | stats | manifest)"
    pure 2
