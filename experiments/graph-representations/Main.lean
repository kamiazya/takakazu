import GraphRepresentations
import Evidentc

/-!
Generator. `rust` and `wesl` print the validator `csr_valid_N_M` and the counting-sort builder
`csr_build_N_M` for the shapes of `GraphRepresentations.shapes`, from the ASTs of the checked
lowerings of evidentc (`Ir.IndexedProgram.toRust?`, `toWgsl?`). `vectors` prints the test
vectors with the results of compiled Lean (PREREGISTRATION.md, section 8; the line formats are in
`README.md`); `summary` prints the counts that check.sh compares; `manifest` the claims; `cost`
the static cost of the emitted functions (`Evidentc.Cost`), which check.sh compares with the
committed `cost.json`.

Usage: `lake exe generate (rust | wesl | vectors | summary | manifest | cost)`.
-/

open GraphRepresentations Evidentc

def nums (l : List Nat) : String := " ".intercalate (l.map toString)
def edgeText (es : List Edge) : String := nums (es.flatMap fun e => [e.1, e.2.1, e.2.2])
def optText : Option Nat → String
  | none => "-"
  | some w => toString w
def csrText (c : Csr) : List String := [nums c.rowPtr, nums c.col, nums c.val]
def bit (b : Bool) : String := if b then "1" else "0"

/-- The line of a valid edge list: its storages, its round trips, its flags and its costs. -/
def elLine (family : String) (g : EdgeList) : String :=
  let c := Csr.ofEdgeList g
  let a := AdjList.ofEdgeList g
  let d := Dense.ofEdgeList g
  let x := d.toEdgeList.edges
  let r := c.toDense.toCsr
  "|".intercalate (["el", family, toString g.n, edgeText g.edges] ++ csrText c ++
    [";".intercalate (a.rows.map fun r => nums (r.flatMap fun p => [p.1, p.2])),
     " ".intercalate (d.cells.map optText), edgeText c.toEdgeList.edges, edgeText x] ++ csrText r ++
    [" ".intercalate [bit (noDupPairsB g.edges), bit (decide (g.edges.Pairwise fun a b => a.1 ≤ b.1)), bit c.canonicalB,
       bit (decide (x.Perm g.edges)), bit (r == c)],
     nums [countSortCost g, csrToEdgesCost c, edgesToDenseCost g, denseToEdgesCost d, csrToDenseCost c,
       denseToCsrCost d, validatorCost c, g.words, a.words, c.words, d.words, d.kSome]])

def validGraphs : List (String × EdgeList) :=
  exhaustive.map (("exhaustive", ·)) ++
    ((List.range 200).filterMap fun s => (randomGraph (s + 1)).map (("random", ·))) ++ named

def malformedGraphs : List (String × EdgeList) :=
  [2, 3, 4].flatMap fun k => (List.range 50).map fun s => (s!"malformed{k}", malformedGraph k (s + 1))

/-- The 50 random graphs with `n ≥ 2` and `m ≥ 1` whose CSRs are mutated. -/
def mutationBases : List Csr :=
  ((validGraphs.filter fun (f, g) => f == "random" && 2 ≤ g.n && 1 ≤ g.edges.length).take 50).map
    fun (_, g) => Csr.ofEdgeList g

def badCsrs : List (Nat × Csr) := (List.range 6).flatMap fun k => mutationBases.map fun c => (k, c.mutate k)

def badDense : List Dense :=
  ((validGraphs.filter fun (_, g) => 1 ≤ g.n).take 25).flatMap fun (_, g) =>
    [(Dense.ofEdgeList g).resized true, (Dense.ofEdgeList g).resized false]

def irValidInputs (n m : Nat) : List (List (BitVec 32)) :=
  let bases := (List.range 20).map fun s => (Csr.ofEdgeList ⟨n, withWeights (shapeEdges n m (s + 1)) []⟩).dropWeights
  bases.map validInput ++ ([1, 2, 3, 4].flatMap fun k => bases.map fun c => validInput { c.mutate k with val := [] }) ++
    (List.range 20).map fun s => randomInput n m (s + 1000)

def irExpected (n m : Nat) (s : List (BitVec 32)) : Nat := (okw ((decode n m s).validB false)).toNat

/-- The builder's run in compiled Lean (the IR's semantics) agrees with the CSR of the edge list. -/
def irBuildAgrees (n m : Nat) (es : List (Nat × Nat)) : Bool :=
  let c := Csr.ofEdgeList ⟨n, withWeights es []⟩
  match (buildProgram n m).run (buildInput n es) with
  | some out => buildOutput n m out == (c.rowPtr, c.col)
  | none => false

def printVectors : IO Unit := do
  for (f, g) in validGraphs do IO.println (elLine f g)
  for (f, g) in malformedGraphs do IO.println ("|".intercalate ["bad-el", f, toString g.n, edgeText g.edges])
  for (k, c) in badCsrs do IO.println ("|".intercalate ([s!"bad-csr", toString k, toString c.n] ++ csrText c))
  for d in badDense do IO.println ("|".intercalate ["bad-dense", toString d.n, " ".intercalate (d.cells.map optText)])
  for (n, m) in shapes do
    for s in irValidInputs n m do
      IO.println ("|".intercalate ["ir-valid", toString n, toString m, nums (s.map (·.toNat)), toString (irExpected n m s)])
    for seed in List.range 20 do
      let es := shapeEdges n m (seed + 1)
      let c := Csr.ofEdgeList ⟨n, withWeights es []⟩
      IO.println ("|".intercalate ["ir-build", toString n, toString m, nums (es.flatMap fun e => [e.1, e.2]),
        nums c.rowPtr, nums c.col])

structure Counts where
  valid : Nat
  exhaustive : Nat
  random : Nat
  badEl : Nat
  badCsr : Nat
  badDense : Nat
  irValid : Nat
  irValidOnes : Nat
  irBuild : Nat
  irBuildAgree : Nat
  noDup : Nat
  denseRoundPerm : Nat
  csrDenseIdentity : Nat
  /-- malformed storage that a Lean validator accepts (must be 0) -/
  badAccepted : Nat
  /-- valid edge lists whose CSR, adjacency lists or dense matrix a Lean validator rejects (0) -/
  goodRejected : Nat
  /-- malformed CSRs that pass every test but monotonicity, and every test but the last offset -/
  skipMono : Nat
  skipLast : Nat

def counts : Counts :=
  let gs := validGraphs.map (·.2)
  let irv := shapes.flatMap fun (n, m) => (irValidInputs n m).map fun s => irExpected n m s
  let irb := shapes.flatMap fun (n, m) => (List.range 20).map fun s => irBuildAgrees n m (shapeEdges n m (s + 1))
  { valid := gs.length
    exhaustive := exhaustive.length
    random := (validGraphs.filter (·.1 == "random")).length
    badEl := malformedGraphs.length
    badCsr := badCsrs.length
    badDense := badDense.length
    irValid := irv.length
    irValidOnes := (irv.filter (· == 1)).length
    irBuild := irb.length
    irBuildAgree := (irb.filter id).length
    noDup := (gs.filter fun g => noDupPairsB g.edges).length
    denseRoundPerm := (gs.filter fun g => decide ((Dense.ofEdgeList g).toEdgeList.edges.Perm g.edges)).length
    csrDenseIdentity := (gs.filter fun g => (Csr.ofEdgeList g).toDense.toCsr == Csr.ofEdgeList g).length
    badAccepted := (malformedGraphs.filter (·.2.validB)).length + (badCsrs.filter (·.2.validB true)).length +
      (badDense.filter (·.validB)).length
    goodRejected := (gs.filter fun g => !(g.validB && (Csr.ofEdgeList g).validB true &&
      (AdjList.ofEdgeList g).validB && (Dense.ofEdgeList g).validB)).length
    skipMono := (badCsrs.filter fun (_, c) => (c.checks.eraseIdx 2).all id).length
    skipLast := (badCsrs.filter fun (_, c) => (c.checks.eraseIdx 3).all id).length }

def printSummary : IO Unit := do
  let c := counts
  IO.println s!"valid edge lists: {c.valid}"
  IO.println s!"exhaustive edge lists: {c.exhaustive}"
  IO.println s!"random edge lists: {c.random}"
  IO.println s!"malformed edge lists: {c.badEl}"
  IO.println s!"malformed CSRs: {c.badCsr}"
  IO.println s!"malformed dense matrices: {c.badDense}"
  IO.println s!"malformed storage accepted by a Lean validator: {c.badAccepted}"
  IO.println s!"valid storage rejected by a Lean validator: {c.goodRejected}"
  IO.println s!"edge lists without repeated pairs: {c.noDup}"
  IO.println s!"edge list -> dense -> edge list a permutation: {c.denseRoundPerm}"
  IO.println s!"CSR -> dense -> CSR the identity: {c.csrDenseIdentity}"
  IO.println s!"IR validator arrays: {c.irValid} ({c.irValidOnes} valid)"
  IO.println s!"IR builder edge lists: {c.irBuild}, agreeing in the IR semantics (compiled Lean): {c.irBuildAgree}"
  IO.println s!"malformed CSRs passing every test but monotonicity: {c.skipMono}"
  IO.println s!"malformed CSRs passing every test but the last offset: {c.skipLast}"


/-- The timing of one run by hand of measure.sh, recorded in records/timing.json. -/
structure Timing where
  date : String
  rustc : String
  host : String
  cpu : String
  repetitions : Nat
  csr1024 : String
  dense1024 : String
  csr64 : String
  dense64 : String
  csr16 : String
  dense16 : String
  csr2 : String
  dense2 : String

def timing : Timing :=
  { date := "2026-12-06", rustc := "1.97.1", host := "x86_64-unknown-linux-gnu",
    cpu := "Intel(R) Xeon(R) Processor", repetitions := 11,
    csr1024 := "2.0", dense1024 := "560.7", csr64 := "11.5", dense64 := "431.0",
    csr16 := "26.2", dense16 := "417.8", csr2 := "259.9", dense2 := "428.9" }

-- Evidence names below must exist; the build fails if a theorem is renamed or removed.
example := @EdgeList.validB_iff
example := @AdjList.validB_iff
example := @Csr.validB_iff
example := @Dense.validB_iff
example := @noDupPairsB_iff
example := @Csr.canonicalB_iff
example := @Csr.positions_eq
example := @Csr.slice_lt
example := @Csr.ptr_le_length
example := @Csr.toEdgeList?_eq_none
example := @Csr.ofEdgeList?_eq_none
example := @Csr.ofEdgeList_valid
example := @Csr.toEdgeList_valid
example := @AdjList.ofEdgeList_valid
example := @AdjList.toEdgeList_valid
example := @Dense.ofEdgeList_valid
example := @Dense.toEdgeList_valid
example := @csr_perm
example := @adj_perm
example := @dense_get
example := @dense_support
example := @adj_nbrs
example := @csr_nbrs
example := @csr_reachable
example := @adj_reachable
example := @dense_reachable
example := @Csr.ofEdgeList_toEdgeList
example := @AdjList.ofEdgeList_toEdgeList
example := @AdjList.toCsr_toAdj
example := @Csr.toAdj_toCsr
example := @Dense.ofEdgeList_toEdgeList
example := @Dense.toCsr_toDense
example := @Csr.toEdgeList_ofEdgeList
example := @AdjList.toEdgeList_ofEdgeList
example := @Csr.toEdgeList_ofEdgeList_perm
example := @Csr.toEdgeList_ofEdgeList_eq_iff
example := @grouped_eq_iff
example := @Dense.roundtrip_perm_iff
example := @Csr.dense_roundtrip_iff
example := @Csr.mutate_invalid
example := @Dense.resized_invalid
example := @csr_words
example := @adj_words
example := @dense_words
example := @dense_lt_csr_iff
example := @bits_lt_csr_iff
example := @countSortCost_eq
example := @csrToEdgesCost_eq
example := @edgesToDenseCost_eq
example := @denseToEdgesCost_eq
example := @csrToDenseCost_eq
example := @denseToCsrCost_eq
example := @validatorCost_eq
example := @csr_queryCost
example := @adj_queryCost
example := @validProgram_run
example := @validRust_run
example := @validWgsl_run
example := @shapes_checked
example := @ctl_nonMonotone
example := @ctl_lastOffset
example := @ctl_column
example := @ctl_firstOffset
example := @ctl_offsetsLength
example := @ctl_duplicates_not_perm
example := @ctl_denseSize
example := @ctl_edgeRange
example := @ctl_unsortedRow
example := @ctl_unsortedEdges
example := @ctl_irColumn
example := @Evidentc.Ir.IndexedProgram.toRust?_run
example := @Evidentc.Ir.IndexedProgram.toWgsl?_run

def graphs : String :=
  "a graph is n vertices 0 … n - 1 and weighted directed edges (u, v, w), all natural numbers, self-loops and repeated edges allowed; valid storage has every endpoint below n"

def claims : List Claim :=
  let c := counts
  [
  ⟨"validators_equivalent", .proven, "GraphRepresentations.EdgeList.validB_iff, GraphRepresentations.AdjList.validB_iff, GraphRepresentations.Csr.validB_iff, GraphRepresentations.Dense.validB_iff, GraphRepresentations.noDupPairsB_iff, GraphRepresentations.Csr.canonicalB_iff",
    s!"for every edge list, adjacency lists, CSR (weighted or unweighted) and dense matrix, the Boolean validator is true exactly when the validity predicate holds ({graphs}; a CSR is valid when it has n + 1 offsets, the first 0, none decreasing, the last equal to the number of columns, every column below n, and as many weights as columns or none); likewise for the policy reject (no repeated pair) and for a canonical CSR (strictly increasing columns in every row)"⟩,
  ⟨"csr_offsets_bounded", .proven, "GraphRepresentations.Csr.ptr_le_length, GraphRepresentations.Csr.positions_eq, GraphRepresentations.Csr.slice_lt, GraphRepresentations.Csr.toEdgeList?_eq_none, GraphRepresentations.Csr.ofEdgeList?_eq_none",
    "on every valid CSR every offset up to n is at most m, the slices of the rows partition the positions 0 … m - 1 in order (each position is read once) and every position read is in range; the checked readers return none exactly on invalid storage, so no default value is ever read from valid storage"⟩,
  ⟨"conversions_keep_validity", .proven, "GraphRepresentations.Csr.ofEdgeList_valid, GraphRepresentations.Csr.toEdgeList_valid, GraphRepresentations.AdjList.ofEdgeList_valid, GraphRepresentations.AdjList.toEdgeList_valid, GraphRepresentations.Dense.ofEdgeList_valid, GraphRepresentations.Dense.toEdgeList_valid",
    "every conversion between the edge list and the CSR, the adjacency lists and the dense matrix maps valid storage to valid storage (the conversions between CSR and adjacency lists and through the dense matrix are compositions of these)"⟩,
  ⟨"abstraction_preserved", .proven, "GraphRepresentations.csr_perm, GraphRepresentations.adj_perm, GraphRepresentations.dense_get, GraphRepresentations.dense_support, GraphRepresentations.minW_eq_some_iff, GraphRepresentations.minW_eq_none_iff",
    "for every valid edge list, the edges read back from its CSR and from its adjacency lists are a permutation of it (the multigraph abstraction, policy keep-all), and entry (u, v) of its dense matrix is the least weight of its edges (u, v, ·), none if there is none (the simple-graph abstraction, policy combine-with-min), whose support is the Boolean adjacency of the unweighted graph"⟩,
  ⟨"adjacency_correspondence", .proven, "GraphRepresentations.adj_nbrs, GraphRepresentations.csr_nbrs, GraphRepresentations.csr_block, GraphRepresentations.dense_nbr_iff, GraphRepresentations.csr_reachable, GraphRepresentations.adj_reachable, GraphRepresentations.dense_reachable",
    "for every valid edge list and vertex u < n, the neighbours (v, w) of u, in order, are the same list in the edge list, the adjacency lists and the slice of the CSR; v is a neighbour of u in the dense matrix exactly when some edge (u, v, ·) exists; walks and reachability of CertifyingBfs.Path and CertifyingBfs.Reachable over the unweighted graph are the same for the edge list and for the edges read back from its CSR, adjacency lists and dense matrix"⟩,
  ⟨"roundtrips_identity", .proven, "GraphRepresentations.Csr.ofEdgeList_toEdgeList, GraphRepresentations.AdjList.ofEdgeList_toEdgeList, GraphRepresentations.AdjList.toCsr_toAdj, GraphRepresentations.Csr.toAdj_toCsr, GraphRepresentations.Dense.ofEdgeList_toEdgeList, GraphRepresentations.Dense.toCsr_toDense",
    "CSR → edge list → CSR (weighted), adjacency lists → edge list → adjacency lists, adjacency lists → CSR → adjacency lists, CSR → adjacency lists → CSR, dense → edge list → dense and dense → CSR → dense are the identity on every valid input"⟩,
  ⟨"roundtrips_order", .proven, "GraphRepresentations.Csr.toEdgeList_ofEdgeList, GraphRepresentations.AdjList.toEdgeList_ofEdgeList, GraphRepresentations.Csr.toEdgeList_ofEdgeList_perm, GraphRepresentations.Csr.toEdgeList_ofEdgeList_eq_iff, GraphRepresentations.grouped_eq_iff",
    "edge list → CSR → edge list and edge list → adjacency lists → edge list give the edges grouped by source, stable inside a row, for every edge list; on a valid one this is a permutation of it, equal to it exactly when it is sorted by source"⟩,
  ⟨"dense_roundtrip_duplicates", .unknown, "none as a result of the pre-registration: H6.4 and H6.5 were stopped at the H6 cap of about 300 lines (PREREGISTRATION.md, section 11); the stopping rule was not applied while writing, so they count as unknown",
    "H6.4: on every valid edge list, edge list → dense → edge list is a permutation of it exactly when no pair (u, v) is repeated; H6.5: on every valid weighted CSR, CSR → dense → CSR is the identity exactly when every row has strictly increasing columns. Unknown as pre-registered results"⟩,
  ⟨"dense_roundtrip_after_cap", .unknown, "a Lean proof exists (GraphRepresentations.Dense.roundtrip_perm_iff, GraphRepresentations.Csr.dense_roundtrip_iff), obtained after the H6 cap of the pre-registration; not counted as a result of the pre-registration",
    "the statements of H6.4 and H6.5 as written in the claim dense_roundtrip_duplicates; reported outside the pre-registration only, and not a proven pre-registered claim"⟩,
  ⟨"negative_controls_kernel", .proven, "GraphRepresentations.ctl_nonMonotone, GraphRepresentations.ctl_lastOffset, GraphRepresentations.ctl_column, GraphRepresentations.ctl_firstOffset, GraphRepresentations.ctl_offsetsLength, GraphRepresentations.ctl_duplicates, GraphRepresentations.ctl_duplicates_not_perm, GraphRepresentations.ctl_denseSize, GraphRepresentations.ctl_edgeRange, GraphRepresentations.ctl_unsortedRow, GraphRepresentations.ctl_unsortedEdges, GraphRepresentations.ctl_irColumn (decided by the kernel)",
    "the CSRs with a decreasing offset, a last offset other than m, a column out of range, a first offset other than 0 and offsets of the wrong length are rejected; the first four fail exactly the test they are about (Csr.checks), and the CSR with offsets of the wrong length fails the number of offsets and, because offsets past the end read as 0, monotonicity and the last offset too; the reader without the check drops an edge of the second; a repeated pair is lost by the dense round trip; a dense matrix of the wrong size and an edge out of range are rejected; a valid CSR with an unsorted row and an edge list not sorted by source are not restored by their round trips; the IR validator with the column test x < n + 1 accepts a column equal to n, which the validator rejects"⟩,
  ⟨"mutators_invalid", .proven, "GraphRepresentations.Csr.mutate_invalid, GraphRepresentations.Dense.resized_invalid",
    "each of the six mutations of a valid weighted CSR with n ≥ 2 and m ≥ 1, and a dense matrix with one entry too many or too few (n ≥ 1), is invalid; the malformed CSRs and matrices of the vectors are made this way"⟩,
  ⟨"static_costs", .proven, "GraphRepresentations.csr_words, GraphRepresentations.adj_words, GraphRepresentations.dense_words, GraphRepresentations.dense_lt_csr_iff, GraphRepresentations.bits_lt_csr_iff, GraphRepresentations.countSortCost_eq, GraphRepresentations.csrToEdgesCost_eq, GraphRepresentations.edgesToDenseCost_eq, GraphRepresentations.denseToEdgesCost_eq, GraphRepresentations.csrToDenseCost_eq, GraphRepresentations.denseToCsrCost_eq, GraphRepresentations.validatorCost_eq, GraphRepresentations.csr_queryCost, GraphRepresentations.adj_queryCost",
    "for every valid edge list (n vertices, m edges, k pairs with an edge): memory in words, edge list 3m, adjacency lists n + 2m, weighted CSR n + 1 + 2m, unweighted CSR n + 1 + m, dense n², bit-packed Boolean dense (n² + 31) / 32, and the dense matrix is smaller than the weighted CSR exactly when n² < n + 1 + 2m; reads and writes of storage words of the counting functions that model the conversions of graph_repr.rs: edge list → CSR 12m + 6n + 1, CSR → edge list 5m + n + 1, edge list → dense n² + 5m, dense → edge list n² + 3k, CSR → dense n² + 4m + n + 1, dense → CSR n² + 2k + n + 1, CSR validator 2n + m + 2; neighbour query of u: CSR deg(u) + 2 entries, adjacency lists deg(u). That graph_repr.rs makes these accesses is the tested claim access_counts_match"⟩,
  ⟨"cost_constants_predicted", .refuted, "GraphRepresentations.countSortCost_eq, GraphRepresentations.csrToEdgesCost_eq, GraphRepresentations.edgesToDenseCost_eq, GraphRepresentations.csrToDenseCost_eq (the Lean closed forms)",
    "PREREGISTRATION.md (section 6) predicted the accesses edge list → CSR 5m + 2n + 2, CSR → edge list 3m + n + 1, edge list → dense n² + 3m and CSR → dense n² + 3m + n + 1; the Lean counting functions give 12m + 6n + 1, 5m + n + 1, n² + 5m and n² + 4m + n + 1 (the predictions had no stated counting convention). The predictions dense → edge list n² + 3k, dense → CSR n² + 2k + n + 1 and validator 2n + m + 2 are met (claim static_costs)"⟩,
  ⟨"validator_program_matches_model", .proven, "GraphRepresentations.validProgram_run, GraphRepresentations.validB_decode, GraphRepresentations.shapes_checked",
    "for every shape (n, m) with n + m + 2 < 2^32 and every array of n + m + 2 u32 words (offsets, columns, result word), the indexed program GraphRepresentations.validProgram n m leaves the array with its last word replaced by 1 exactly when the unweighted CSR that the array encodes is valid (Csr.validB false) and by 0 otherwise; it passes the check of the indexed lowerings for the shapes (4, 8), (16, 64) and (32, 128), as does the counting-sort builder"⟩,
  ⟨"rust_lowering_exact", .proven, "Evidentc.Ir.IndexedProgram.toRust?_run",
    "whenever the checked lowering succeeds, the Rust function that updates &mut [u32; N] leaves in the array the words the indexed program leaves, on every array"⟩,
  ⟨"wgsl_lowering_exact", .proven, "Evidentc.Ir.IndexedProgram.toWgsl?_run",
    "whenever the checked lowering succeeds, the WGSL function leaves in the array behind its pointer the words the indexed program leaves, on every array and for every outcome of an out-of-bounds access"⟩,
  ⟨"rust_ast_denotes_model", .proven, "GraphRepresentations.validRust_run",
    "the Rust AST of csr_valid_N_M leaves the validator's result in every array of the shape under Evidentc.Rust.IndexedFnDef.run, for the shapes where the lowering succeeds; that it succeeds is checked for three shapes, (4, 8), (16, 64) and (32, 128)"⟩,
  ⟨"wgsl_ast_denotes_model", .proven, "GraphRepresentations.validWgsl_run",
    "the WGSL AST of csr_valid_N_M leaves the validator's result in every array of the shape under Evidentc.Wgsl.IndexedFnDef.run, for every outcome of an out-of-bounds access, for the shapes where the lowering succeeds; that it succeeds is checked for three shapes, (4, 8), (16, 64) and (32, 128)"⟩,
  ⟨"rust_semantics_faithful", .assumed, "Rust reference (Array and slice indexing expressions, Assignment expressions, Type cast expressions, Iterator loops, If expressions) and the documentation of the u32 methods wrapping_add and wrapping_mul",
    "Evidentc.Rust.IndexedFnDef.run agrees with rustc on the emitted subset: a parameter &mut [u32; N], let bindings of its words read as state[k] or state[e as usize], assignments to single words, let mut and assignment of a u32 variable, if expressions on == and < of u32 values, wrapping_add and wrapping_mul, and for over 0..Mu32"⟩,
  ⟨"rust_printer_faithful", .assumed, "none: Evidentc.Rust.IndexedFnDef.print is not proven to print text that parses back to the same AST",
    "the printed Rust functions are the ASTs that the proofs are about; check.sh only checks that rustc parses and type-checks the printed file"⟩,
  ⟨"wgsl_semantics_faithful", .assumed, "WGSL specification (W3C Candidate Recommendation Draft, 28 November 2026, https://www.w3.org/TR/2026/CRD-WGSL-20261128/): § 6.5.7 Out-of-Bounds Access, § 8.5.3 Array Access Expression, § 8.9 Comparison Expressions, § 17.3.3 select, § 9.4.4 For Statement",
    "Evidentc.Wgsl.IndexedFnDef.run agrees with WGSL on the emitted subset: a parameter ptr<function, array<u32, N>>, reads and writes of single words, select of two u32 values on == or < of u32 values, u32 + and *, var declarations and for loops over a u32 counter with a literal bound"⟩,
  ⟨"wgsl_printer_faithful", .assumed, "none: Evidentc.Wgsl.IndexedFnDef.print is not proven to print text that parses back to the same AST",
    "the printed WESL functions are the ASTs that the proofs are about; check.sh only checks that naga parses and validates the printed file"⟩,
  ⟨"rust_output_parses", .tested, "check.sh, through scripts/check-generated.sh rust: rustc --edition=2021 --crate-type lib -Dwarnings (full library build) on `generate rust`",
    "the emitted Rust file parses and type-checks without warnings on the rustc used"⟩,
  ⟨"wesl_output_validates", .tested, "naga --input-kind wgsl (naga-cli 30.0.2) on `generate wesl`, through scripts/check-generated.sh wgsl",
    "the emitted WESL file uses no WESL-only syntax and parses and validates as a WGSL module with the naga version used. Says nothing about other WGSL implementations or about the values computed on a GPU"⟩,
  ⟨"reference_matches_python", .tested, "check_vectors.py, written from PREREGISTRATION.md and not from the Lean code (CSR by a stable sort on the source, dense matrix by a dictionary of least weights), against `generate vectors`",
    s!"on the {c.valid} valid edge lists ({c.exhaustive} of them every edge list with at most 2 vertices, at most 3 edges and weights 0 or 1, in every order; {c.random} from graph-generators' unconstrained generator with 1 to 64 vertices and up to 256 edges, weights below 16; and complete, star, path, empty, reversed and repeated-pair graphs), every storage, round trip and flag of compiled Lean equals Python's ({c.noDup} have no repeated pair, and for exactly those the dense round trip is a permutation; for {c.csrDenseIdentity} CSR → dense → CSR is the identity, exactly the canonical ones), the {c.badEl + c.badCsr + c.badDense} malformed storages ({c.badEl} edge lists, {c.badCsr} CSRs, {c.badDense} dense matrices) are all rejected, and the {c.irValid + c.irBuild} IR vectors agree (0 mismatched vectors). Says nothing about other graphs"⟩,
  ⟨"cpu_matches_lean", .tested, "vectors_cpu.rs (rustc -Dwarnings -O) linked with graph_repr.rs and with the emitted csr_valid_N_M and csr_build_N_M as built by scripts/check-generated.sh, against `generate vectors`",
    s!"on the {c.valid} valid edge lists, the hand-written Rust validators and conversions of graph_repr.rs return the storages and round trips of compiled Lean (0 mismatched vectors); they reject the {c.badEl + c.badCsr + c.badDense} malformed storages; the emitted csr_valid_N_M returns the expected result word on the {c.irValid} validator arrays and the emitted csr_build_N_M the offsets and columns of the CSR on the {c.irBuild} builder edge lists (0 mismatched). Says nothing about other graphs or shapes"⟩,
  ⟨"builder_matches_csr", .tested, "compiled Lean evaluating Evidentc.Ir.IndexedProgram.run of GraphRepresentations.buildProgram, and vectors_cpu.rs on the emitted csr_build_N_M",
    s!"the counting-sort builder, run in the IR's semantics by compiled Lean, leaves the offsets and columns of GraphRepresentations.Csr.ofEdgeList on {c.irBuildAgree} of the {c.irBuild} valid unweighted edge lists of the shapes (4, 8), (16, 64) and (32, 128); not proven, and not claimed on invalid input"⟩,
  ⟨"access_counts_match", .tested, "vectors_cpu.rs: the access counters of graph_repr.rs against the Lean counting functions (GraphRepresentations/Cost.lean) in `generate vectors`",
    s!"on the {c.valid} valid edge lists, the reads and writes of storage words counted by the conversions and the validator of graph_repr.rs, and the memory words of its storages, equal the Lean counting functions, whose closed forms are the claim static_costs (0 mismatched vectors)"⟩,
  ⟨"ir_cost_closed_form", .tested, "check.sh: the per_call counts of out/cost.json (Evidentc.Cost) for the three shapes against closed forms in n and m",
    "on the 3 shapes (4, 8), (16, 64) and (32, 128), per call, the emitted csr_valid_N_M makes 2n + m + 2 loads, 1 store, n + m additions, n + m unsigned comparisons <, 2 comparisons == and n + m + 2 selections, and csr_build_N_M 5m + 3n loads, 3m + 2n stores and 8m + 6n additions, in Rust and in WGSL"⟩,
  ⟨"control_validator_mutants", .tested, "vectors_cpu.rs on the malformed CSRs of `generate vectors`; check.sh fails unless both counts are above 0",
    s!"the Rust validator without its monotonicity test accepts {c.skipMono} of the {c.badCsr} malformed CSRs, and the validator without its last-offset test accepts {c.skipLast}: the numbers of malformed CSRs that fail only that test (compiled Lean, GraphRepresentations.Csr.checks)"⟩,
  ⟨"timing", .tested,
    s!"measure.sh (run by hand, not in CI), recorded in records/timing.json (run of {timing.date}): bench.rs and graph_repr.rs compiled with rustc {timing.rustc} -O on {timing.host}, {timing.cpu}",
    s!"visiting every neighbour of every vertex of a graph of 1024 vertices, median of {timing.repetitions} repetitions in microseconds, CSR against dense: density 1/1024 {timing.csr1024} against {timing.dense1024}, 1/64 {timing.csr64} against {timing.dense64}, 1/16 {timing.csr16} against {timing.dense16}, 1/2 {timing.csr2} against {timing.dense2}. PREREGISTRATION.md (section 7) predicted the CSR faster at density 1/16 and below (met) and the dense matrix faster or within a factor 1.2 of the CSR at density 1/2 (refuted: the dense matrix took 1.65 times as long). One run on one shared machine: an observation, not a guarantee"⟩,
  ⟨"wesl_package_unknown", .unknown, "none: Evidentc/Wesl/Package.lean models function bodies of the forms U32FnDef, ArrayFnDef and InPlaceFnDef only, with no form for an indexed function; adding one is a change to Evidentc, outside this experiment",
    "packaging the emitted csr_valid_N_M and csr_build_N_M as items of a WESL package is not done; the WGSL text validates (wesl_output_validates)"⟩,
  ⟨"semiring_graph_relation", .unknown, "none: rule B of PREREGISTRATION.md (section 3) applied: experiments/semiring-graph was not on the main branch when the first Lean file was written",
    "how this CSR, its builder and its dense matrix relate to Csr, buildCsr and toDense of experiments/semiring-graph is not investigated"⟩,
  ⟨"gpu_values_unknown", .unknown, "none", "the values the WGSL functions compute on a GPU are not tested"⟩
  ]

def places : String → Option (Report.Target × Report.Layer)
  | "validators_equivalent" | "csr_offsets_bounded" | "conversions_keep_validity" | "abstraction_preserved"
  | "adjacency_correspondence" | "roundtrips_identity" | "roundtrips_order" | "dense_roundtrip_duplicates"
  | "dense_roundtrip_after_cap"
  | "negative_controls_kernel" | "mutators_invalid" | "static_costs" | "semiring_graph_relation"
  | "cost_constants_predicted" =>
    some (.shared, .model)
  | "validator_program_matches_model" | "builder_matches_csr" | "ir_cost_closed_form" => some (.shared, .lowering)
  | "access_counts_match" | "control_validator_mutants" | "timing" => some (.rust, .execution)
  | "wesl_package_unknown" => some (.wesl, .linking)
  | _ => none

#guard Report.allPlaced places claims

def manifest (cost : String) : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "four storages of a finite directed weighted graph (edge list, adjacency lists, dense matrix, CSR) with validity predicates, conversions, round trips and duplicate policies; a CSR validator and a counting-sort builder for fixed shapes in the shared IR"),
    ("cost", cost),
    ("claims", (← Report.placedClaimsJson 1 places claims))]

abbrev Lowered := Rust.IndexedFnDef × Rust.IndexedFnDef × Wgsl.IndexedFnDef × Wgsl.IndexedFnDef

/-- The lowered functions of every shape. -/
def lowered : Except String (List Lowered) :=
  shapes.mapM fun (n, m) => do
    pure (← (validProgram n m).toRust? (validFnName n m) stateName,
      ← (buildProgram n m).toRust? (buildFnName n m) stateName,
      ← (validProgram n m).toWgsl? (validFnName n m) stateName,
      ← (buildProgram n m).toWgsl? (buildFnName n m) stateName)

def rustText (fs : List Lowered) : String :=
  "//! CSR validators and counting-sort builders for fixed shapes. Generated by takakazu; do not edit.\n//!\n" ++
  "//! csr_valid_N_M(state): state holds the N + 1 offsets, the M columns and a result word; the\n" ++
  "//! result word becomes 1 exactly when the offsets start at 0, end at M and never decrease and\n" ++
  "//! every column is below N (Lean theorem GraphRepresentations.validRust_run), and 0 otherwise.\n" ++
  "//! csr_build_N_M(state): state holds the 2M endpoints, then N + 1 offsets, N fill positions and\n" ++
  "//! M columns, all 0; the counting sort writes the offsets and columns of the CSR. Not proven:\n" ++
  "//! tested on the vectors.\n\n" ++
  "\n\n".intercalate (fs.flatMap fun (v, b, _, _) => [v.print, b.print]) ++ "\n"

def weslText (fs : List Lowered) : String :=
  "// CSR validators and counting-sort builders for fixed shapes. Generated by takakazu; do not edit.\n" ++
  "// csr_valid_N_M: Lean theorem GraphRepresentations.validWgsl_run. csr_build_N_M: not proven.\n\n" ++
  "\n\n".intercalate (fs.flatMap fun (_, _, v, b) => [v.print, b.print]) ++ "\n"

def costMember (depth : Nat) (fs : List Lowered) : String :=
  Cost.manifestMember depth (fs.flatMap fun (v, b, _, _) => [Cost.ofRustIndexed v, Cost.ofRustIndexed b])
    (fs.flatMap fun (_, _, v, b) => [Cost.ofWgslIndexed v, Cost.ofWgslIndexed b])

def main (args : List String) : IO UInt32 := do
  let fs ← match lowered with
    | .ok fs => pure fs
    | .error e => IO.eprintln s!"the checked lowering refused a program: {e}"; return 1
  match args with
  | ["rust"] => IO.print (rustText fs); pure 0
  | ["wesl"] => IO.print (weslText fs); pure 0
  | ["vectors"] => printVectors; pure 0
  | ["summary"] => printSummary; pure 0
  | ["cost"] => IO.println (costMember 0 fs); pure 0
  | ["manifest"] => IO.println (← IO.ofExcept (manifest (costMember 1 fs))); pure 0
  | _ =>
    IO.eprintln "usage: generate (rust | wesl | vectors | summary | manifest | cost)"
    pure 2
