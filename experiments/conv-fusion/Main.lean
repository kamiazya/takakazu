import ConvFusion
import Evidentc

/-!
Generator of the conv-fusion experiment: the test vectors, their statistics and the manifest.
There is no generated kernel: the values are those of the Lean model (`runChainL`, `runPlanL`,
`lconvL`, which `runChainL_eq`, `runPlanL_eq` and `lconvL_eq` prove equal to the definitions
on the indices below the length), compiled.

`vectors` prints, for each instance of `ConvFusion.instances`, lines
`case M N W WINV NINV | x ... | h1 ... | h2 ... | staged ... | fused ... | chain-STEP ... |
then-STEP ... | norm2 ...` with the values on the indices below `N` in decimal: the staged
chain, the fused form, for each step the chain `filter h1, STEP, filter h2` and the fused form
followed by STEP, and the fused inverse with `NINV * NINV`. The steps are
`crop (N / 2)`, `clip (M / 2)`, `square`, `remod 256` and `halve`. For `N ≥ 2` it also prints
lines `pad M N W WINV NINV LA LB LC | x | h1 | h2 | linear ... | fused ...` with the linear
convolution of length `2 * N` (two `lconv` in a row, on the `2 * N` indices) and the fused
cyclic one; the operands are zero from the indices `LA`, `LB`, `LC`.

`stats` prints one line for each instance: how often the staged and fused forms agree and how
often each control differs from the fused form. These are sampled observations.

Usage: `lake exe generate (vectors | stats | manifest | check SPEC)`.
-/

open ConvFusion NttConvolution Evidentc

/-- The pseudo-random sequence that spreads the test inputs (xorshift32). -/
def xorshift (s : BitVec 32) : BitVec 32 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 17)
  s ^^^ (s <<< 5)

/-- A list of `n` numbers: pseudo-random below `bound` on the indices below `len`, zero on
the others; and the next state. -/
def randomList (n bound len : Nat) (s : BitVec 32) : List Nat × BitVec 32 :=
  (List.range n).foldl (fun (acc, s) j =>
    let s := xorshift s
    (acc ++ [if j < len then s.toNat % bound else 0], s)) ([], s)

/-- `count` triples of lists of `n` numbers below `bound`, zero from the indices `la`, `lb`,
`lc`. -/
def randomTriples (n bound la lb lc : Nat) :
    Nat → BitVec 32 → List (List Nat × List Nat × List Nat)
  | 0, _ => []
  | c + 1, s =>
    let (x, s) := randomList n bound la s
    let (h1, s) := randomList n bound lb s
    let (h2, s) := randomList n bound lc s
    (x, h1, h2) :: randomTriples n bound la lb lc c s

/-- The number of pseudo-random triples of each kind for each instance. -/
def randomCount : Nat := 100
def padCount : Nat := 50

def delta (n i : Nat) : List Nat := (List.range n).map fun j => if j = i then 1 else 0

/-- Edge triples: zeros; all `m - 1`; three unit impulses; the indices against two
impulses. -/
def edgeTriples (p : Params) : List (List Nat × List Nat × List Nat) :=
  [(List.replicate p.n 0, List.replicate p.n 0, List.replicate p.n 0),
   (List.replicate p.n (p.m - 1), List.replicate p.n (p.m - 1), List.replicate p.n (p.m - 1)),
   (delta p.n 0, delta p.n 0, delta p.n 0),
   ((List.range p.n).map (· % p.m), delta p.n 1, delta p.n (p.n - 1))]

/-- The steps of the controls between the two filters, with their names. -/
def steps (p : Params) : List (String × Step) :=
  [("crop", .crop (p.n / 2)), ("clip", .clip (p.m / 2)), ("square", .square),
   ("remod", .remod 256), ("halve", .halve)]

def seedOf (i : Nat) : BitVec 32 := BitVec.ofNat 32 (0x9E3779B9 + 0x85EBCA6B * i)

def triplesOf (i : Nat) (p : Params) : List (List Nat × List Nat × List Nat) :=
  edgeTriples p ++ randomTriples p.n p.m p.n p.n p.n randomCount (seedOf i)

/-- The values of one case. -/
structure Values where
  staged : List Nat
  fused : List Nat
  chain : List (String × List Nat)
  after : List (String × List Nat)
  norm2 : List Nat

def valuesOf (p : Params) (x h1 h2 : List Nat) : Values :=
  let f1 := seq h1
  let f2 := seq h2
  let H := spec12 p.m p.n p.w f1 f2
  let chainL ss := runChainL p.m p.n p.w p.winv p.ninv ss x
  let planL ps := runPlanL p.m p.n p.w p.winv p.ninv ps x
  { staged := chainL [.filter f1, .filter f2]
    fused := planL [.spectral H]
    chain := (steps p).map fun (nm, s) => (nm, chainL [.filter f1, s, .filter f2])
    after := (steps p).map fun (nm, s) => (nm, planL [.spectral H, .point s])
    norm2 := (List.range p.n).map (intt p.m p.n p.winv (p.ninv * p.ninv)
      (fun i => ntt p.m p.n p.w (seq x) i * H i % p.m)) }

def nums (l : List Nat) : String := " ".intercalate (l.map toString)

def params (p : Params) : String := s!"{p.m} {p.n} {p.w} {p.winv} {p.ninv}"

def caseLine (p : Params) (x h1 h2 : List Nat) (v : Values) : String :=
  " | ".intercalate ([s!"case {params p}", s!"x {nums x}", s!"h1 {nums h1}", s!"h2 {nums h2}",
    s!"staged {nums v.staged}", s!"fused {nums v.fused}"] ++
    v.chain.map (fun (nm, l) => s!"chain-{nm} {nums l}") ++
    v.after.map (fun (nm, l) => s!"then-{nm} {nums l}") ++ [s!"norm2 {nums v.norm2}"])

/-- The lengths of the padding cases: not enough (`n/2+1, n/2, n/2`) and enough
(`n/2+1, n/2, 1`, whose sum is `n + 2`). -/
def padKinds (p : Params) : List (String × Nat × Nat × Nat) :=
  [("pad", p.n / 2 + 1, p.n / 2, p.n / 2), ("padok", p.n / 2 + 1, p.n / 2, 1)]

def padTriples (i : Nat) (p : Params) (la lb lc : Nat) : List (List Nat × List Nat × List Nat) :=
  if p.n < 2 then [] else randomTriples p.n p.m la lb lc padCount (seedOf (i + 100 + la + lc))

/-- The linear convolution of length `2 n` (tabulated) and the fused cyclic one. -/
def padValues (p : Params) (x h1 h2 : List Nat) : List Nat × List Nat :=
  (lconvL (2 * p.n) (seq x) (seq h1) (seq h2),
   runPlanL p.m p.n p.w p.winv p.ninv [.spectral (spec12 p.m p.n p.w (seq h1) (seq h2))] x)

def padLine (p : Params) (la lb lc : Nat) (kind : String) (x h1 h2 lin fu : List Nat) : String :=
  " | ".intercalate [s!"{kind} {params p} {la} {lb} {lc}", s!"x {nums x}", s!"h1 {nums h1}",
    s!"h2 {nums h2}", s!"linear {nums lin}", s!"fused {nums fu}"]

def countIf {α : Type} (l : List α) (f : α → Bool) : Nat := (l.filter f).length

/-- The statistics line of one instance. -/
def statsLine (i : Nat) (p : Params) : String := Id.run do
  let cases := (triplesOf i p).map fun (x, h1, h2) => valuesOf p x h1 h2
  let total := cases.length
  let agree := countIf cases fun v => v.staged == v.fused
  let mut parts := [s!"instance {params p}: vectors {total}, staged=fused {agree}"]
  for (nm, _) in steps p do
    let c := countIf cases fun v => (v.chain.lookup nm) != some v.fused
    let a := countIf cases fun v => (v.chain.lookup nm) != (v.after.lookup nm)
    parts := parts ++ [s!"chain-{nm} differs from fused {c}, from then-{nm} {a}"]
  let nd := countIf cases fun v => v.norm2 != v.fused
  parts := parts ++ [s!"norm2 differs {nd}"]
  for (kind, la, lb, lc) in padKinds p do
    let ts := padTriples i p la lb lc
    let d := countIf ts fun (x, h1, h2) =>
      let (lin, fu) := padValues p x h1 h2
      (lin.take p.n).map (· % p.m) != fu
    parts := parts ++ [s!"{kind} differs {d} of {ts.length}"]
  return ", ".intercalate parts

def total (l : List Nat) : Nat := l.foldl (· + ·) 0

def vectorCount : Nat := total (instances.zipIdx.map fun (p, i) => (triplesOf i p).length)
def padVectorCount : Nat :=
  total (instances.zipIdx.map fun (p, i) =>
    total ((padKinds p).map fun (_, la, lb, lc) => (padTriples i p la lb lc).length))

def claims : List Claim := [
  ⟨"definitions_home_made", .assumed, "none: by construction, not a theorem. ntt, intt, cconv, lconv, Admissible and sum are those of experiments/ntt-convolution (whose claim definitions_home_made covers them); stage, staged, spec12, fusedWith, fused, the steps of a chain and the rewrite fuse are defined here. What constrains them: ConvFusion.staged_eq_conv and ConvFusion.fused_eq_conv (both are convolutions in the sense of cconv), and the Python oracle of oracle_matches_vectors, written independently",
    "the staged chain is two convolutions that each return to the original domain (forward transform, pointwise product with the spectrum of the filter, inverse transform); the fused form is one forward transform, one pointwise product with the precomputed product of the two spectra, one inverse transform; crop, clip, square, remod and halve act on the residue of each index. That these are the staged and fused realizations of the literature is not proven against an existing formal definition"⟩,
  ⟨"convolution_associative", .proven, "ConvFusion.cconv_assoc, ConvFusion.cconv_assoc_left, ConvFusion.cconv_assoc_right",
    "for every length n, all sequences a, b, c and every index k, cconv n (cconv n a b) c k = cconv n a (cconv n b c) k over the natural numbers, with no modulus and no bound: both are the sum of a p * b q * c j over p, q, j < n with (p + q + j) mod n = k. Commutativity is not proven (not needed)"⟩,
  ⟨"fusion_exact", .proven, "ConvFusion.staged_eq_fused, ConvFusion.ntt_stage, ConvFusion.stage_eq, ConvFusion.fused_eq_conv, ConvFusion.staged_eq_conv, ConvFusion.fusedWith_batch, ConvFusion.stage_congr, ConvFusion.mul_mod_assoc3, from NttConvolution.intt_ntt, NttConvolution.ntt_cconv and NttConvolution.intt_mul_ntt",
    "for admissible parameters (m, n, w, ninv) of every length and modulus and winv = w^(n-1) modulo m, both stages and the fused form using the same n, m, w, winv and ninv (compatibility is a hypothesis by the form of the statements): the forward transform of a stage with the spectrum of a filter is the pointwise product of the transforms modulo m on every index, so the inverse transform at the end of the first stage and the forward transform at the start of the second cancel; the staged chain and the fused form (one forward transform, one pointwise product with spec12 = H1 * H2 modulo m, one inverse transform) return the same residues on every index below n; both are cconv n x (cconv n h1 h2) k mod m = cconv n (cconv n x h1) h2 k mod m; for every list of signals, the fused form with spec12 computed once returns the staged chain for each. No statement is made about the forward transform of the inverse transform of an arbitrary spectrum: the intermediate spectrum is always a transform of a signal here"⟩,
  ⟨"normalization_once", .proven, "ConvFusion.fused_norm_twice, ConvFusion.fused_norm_twice_conv",
    "the factor 1/n (ninv) is applied once, by the one inverse transform of the fused form; the staged chain applies it once per stage, each stage having its own inverse transform. For every parameters, an inverse transform with ninv * ninv in the fused form returns ninv times the fused result modulo m; for admissible parameters, ninv times the convolution modulo m, which differs from it unless ninv * c = c modulo m (the control norm_twice_rejected gives 57331 for 1)"⟩,
  ⟨"chain_rewrite_exact", .proven, "ConvFusion.fuse_run, ConvFusion.stage_merge, ConvFusion.runPlan_congr, ConvFusion.Step.run_congr, ConvFusion.Plan.run_congr, ConvFusion.fuse_points, ConvFusion.spectral_eq_runs, ConvFusion.fuse_filter_head, ConvFusion.planTransforms_eq, ConvFusion.spectral_le_filters, ConvFusion.fuse_filters",
    "a chain is a list of steps: filter h (a stage), crop c, clip b, square (modulo m), remod q, halve. The rewrite fuse merges each maximal run of consecutive filters into one spectral step whose spectrum is the product of their spectra modulo m. For every chain: the point steps of the plan are the non-filter steps of the chain, in their original order (fuse_points); the plan has exactly one spectral step per maximal run of consecutive filters (spectral_eq_runs); so its transforms for one signal, a forward and an inverse transform per spectral step and one forward transform per filter spectrum, are 2 times the number of maximal runs plus the number of filters (planTransforms_eq); it has at most one spectral step per filter, and a chain of s ≥ 1 filters only has one. For admissible parameters and winv = w^(n-1) modulo m, the rewritten plan returns what the chain returns on every index below n, for every chain and every signal. Moving a non-filter step across a filter is wrong (negative_controls)"⟩,
  ⟨"static_counts", .proven, "ConvFusion.Count.times_eq, ConvFusion.stagedRecomputed_eq, ConvFusion.stagedPre_eq, ConvFusion.fusedPre_eq, ConvFusion.directStaged_eq, ConvFusion.directCombined_eq, ConvFusion.fused_le_stagedPre, ConvFusion.fused_transforms_eq_iff, ConvFusion.directCombined_lt_fused, ConvFusion.counts_8_2_4",
    "counts of the plans as written (not of executed or generated code, not a time), for s filters, k signals and length n, a direct transform counted as n * n products: staged with filter spectra recomputed for each signal 3 s k transforms and s k n pointwise products; staged with precomputed spectra s + 2 s k transforms and s k n; fused with spec12 precomputed s + 2 k transforms and (s - 1) n + k n; direct convolution per filter s k n^2 products; direct with the filters combined first (convolution_associative) (s - 1 + k) n^2. For s, k ≥ 1 the fused plan has at most the transforms and the pointwise products of the staged plan with precomputed spectra, with equal transforms exactly when s = 1. For n, k ≥ 1 and every s, the fused plan costs more products than direct convolution with the filters combined first. For n = 8, s = 2, k = 4: 24, 18 and 10 transforms; 64, 64 and 40 pointwise products; 1600, 1216 and 680 products; direct 512, combined 320"⟩,
  ⟨"instances_admissible", .proven, "ConvFusion.instances_ok (decide +kernel), ConvFusion.instances_fuse",
    "the six instances of the vectors (m, n, w, winv, ninv) = (17, 1, 1, 1, 1), (17, 4, 4, 13, 13), (17, 8, 2, 9, 15), (257, 16, 249, 32, 241), (65521, 8, 7669, 57490, 57331) and the composite modulus (65, 4, 57, 8, 49) are admissible with winv = w^(n-1) modulo m, and on each the staged and the fused forms agree on every input"⟩,
  ⟨"tabulation_exact", .proven, "ConvFusion.runChainL_eq, ConvFusion.runPlanL_eq, ConvFusion.lconvL_eq, ConvFusion.runChain_congr, ConvFusion.lconv_congr, ConvFusion.seq_map_range, ConvFusion.staged_chain, ConvFusion.fused_plan",
    "the generator evaluates chains and plans on lists, tabulating the values below n after each step, and two linear convolutions of length L with the inner one tabulated; on the indices below n (below L) these are the values of the definitions. So the vectors are values of the model, and of staged and fused"⟩,
  ⟨"negative_controls", .proven, "ConvFusion.crop_rejected, ConvFusion.clip_rejected, ConvFusion.square_rejected, ConvFusion.remod_rejected, ConvFusion.halve_rejected, ConvFusion.padding_rejected, ConvFusion.padding_enough, ConvFusion.norm_twice_rejected (decide +kernel)",
    "evaluated in the kernel at m = 65521, n = 8, w = 7669, winv = 57490, ninv = 57331, h1 = h2 = (1, 1, 0, 0, 0, 0, 0, 0), as the chain filter, step, filter against the fused form and the fused form followed by the step. Crop at 4 of x = (1, ..., 8): (9, 12, 8, 12, 7, 0, 0, 0) against (24, 12, 8, 12, 16, 20, 24, 28) and (24, 12, 8, 12, 0, 0, 0, 0). Clip at 15 of x all 10: 30 against 40 and 15. Square of x = (1, 2, 0, ...): (1, 10, 13, 4, 0, ...) against (1, 4, 5, 2, 0, ...) and (1, 16, 25, 4, 0, ...). Remod 256 of x all 200: 288 against 800 and 32. Halve of x = (1, 0, ...): all 0 against (1, 2, 1, 0, ...) and (0, 1, 0, ...). Normalization twice, x = h1 = h2 = (1, 0, ...): (57331, 0, ...) against (1, 0, ...). Single inputs: they show that fusion across the step is wrong, not how often. Separately, padding is a control of cyclic against linear convolution, not of fusion alone (the staged form wraps the same way, fusion_exact): the linear convolution of four, four and three ones is (1, 3, 6, 9, 10, 9, 6, 3, 1), the fused cyclic one of length 8 (2, 3, 6, 9, 10, 9, 6, 3); for four, three and three ones (4 + 3 + 3 = 8 + 2) both are (1, 3, 6, 8, 8, 6, 3, 1) and the linear one is 0 at index 8"⟩,
  ⟨"oracle_matches_vectors", .tested, "check.sh: check_vectors.py (Python integers; it reads the vectors only: the cyclic convolution as the double loop over a[i] * b[j] with (i + j) % n, reduced modulo m after each stage, the steps on the residues with its own constants n // 2, m // 2 and 256, the normalization twice as ninv * c % m with ninv checked by n * ninv % m == 1, and the linear convolution as the double loop over i + j < 2 n). Negative control: copies of the vectors with one value changed must fail with exactly that line reported",
    s!"on the {vectorCount} case vectors and {padVectorCount} padding vectors of `generate vectors` (six instances; for each, 4 edge triples and {randomCount} pseudo-random triples of residues, and for n ≥ 2 {padCount} padded triples of each of two kinds), every value equals the oracle's, 0 mismatches; the staged and fused values equal the oracle's convolution in both groupings. A test of these inputs, not a proof"⟩,
  ⟨"control_counts", .tested, "check.sh: the statistics of `generate stats` equal those that check_vectors.py computes from the vectors",
    "sampled observations, not guarantees: for each instance (m-n), the number of case vectors on which the chain with the step between the two filters, and the inverse with ninv * ninv, differ from the fused values, and the number of padding vectors on which the linear convolution modulo m differs from the fused cyclic one on the indices below n. counts 17-1: vectors 104, crop 87, clip 33, square 79, remod 0, halve 87, norm2 0, pad 0 of 0, padok 0 of 0; counts 17-4: vectors 104, crop 102, clip 91, square 102, remod 0, halve 103, norm2 103, pad 42 of 50, padok 0 of 50; counts 17-8: vectors 104, crop 102, clip 100, square 102, remod 0, halve 103, norm2 103, pad 50 of 50, padok 0 of 50; counts 257-16: vectors 104, crop 102, clip 100, square 102, remod 4, halve 103, norm2 103, pad 50 of 50, padok 0 of 50; counts 65521-8: vectors 104, crop 102, clip 100, square 102, remod 100, halve 103, norm2 103, pad 50 of 50, padok 0 of 50; counts 65-4: vectors 104, crop 102, clip 95, square 102, remod 0, halve 103, norm2 103, pad 49 of 50, padok 0 of 50. A step that is the identity on the residues of an instance changes nothing there (remod 256 for m ≤ 256; crop at 0 and the factor ninv = 1 for n = 1 make the chain and the fused values agree or both zero). No padding vector exists for n = 1"⟩,
  ⟨"three_way_padding_unproven", .unknown, "none: NttConvolution.cconv_eq_lconv_of_padded is for two sequences; no theorem is proven here for three",
    "that the fused cyclic convolution of length n is the linear convolution of three sequences zero from the indices la, lb, lc with la + lb + lc ≤ n + 2 is not proven; it is observed on the padok vectors and on the control padding_enough only"⟩,
  ⟨"fast_transform_unproven", .unknown, "none: the transform is the direct (quadratic) one of experiments/ntt-convolution",
    "with direct transforms the fused plan never costs fewer products than direct convolution with the filters combined first (ConvFusion.directCombined_lt_fused); whether a fast transform makes fusion cheaper than direct computation is not studied"⟩,
  ⟨"floating_point_error_unknown", .unknown, "none: no floating-point transform is defined",
    "the numerical error of fusing floating-point (FFT) convolutions, against the staged ones, is not studied. In the integer model there is no rounding: staged and fused are equal residues (fusion_exact)"⟩,
  ⟨"speed_unmeasured", .unknown, "none: no code is generated and nothing is timed",
    "whether fusion is faster on any machine is not measured; the counts of static_counts say nothing about speed, memory or transfers"⟩,
  ⟨"not_covered", .unknown, "none",
    "not proven or not attempted: generated code (Rust, WGSL) for the fused form, and its lowering; the forward transform of the inverse transform of an arbitrary spectrum; fusion across different lengths, moduli or roots (excluded by the form of the theorems, not shown wrong by a control); integer results beyond one modulus for a chain (a bound such as n^2 * A * B * C < m is not proven); a fusion that crosses a step and is still right for some inputs (a step that is the identity on the residues, such as remod 256 when m ≤ 256, does not change the result: the counts show it); negacyclic convolution and correlation"⟩
]

/-- The target and the layer of the claims of this manifest that `Report.place` does not
place. -/
def places : String → Option (Report.Target × Report.Layer)
  | "definitions_home_made" | "convolution_associative" | "fusion_exact" | "normalization_once"
  | "chain_rewrite_exact" | "static_counts" | "instances_admissible" | "tabulation_exact"
  | "negative_controls" | "oracle_matches_vectors" | "control_counts"
  | "three_way_padding_unproven" | "fast_transform_unproven" | "floating_point_error_unknown"
  | "speed_unmeasured" => some (.shared, .model)
  | _ => none

#guard Report.allPlaced places claims

def manifest : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "the fusion of two cyclic convolutions with fixed filters in the domain of the direct number-theoretic transform modulo m: one forward and one inverse transform with a precomputed spectrum in place of two of each, its exactness, the steps between the filters that make it wrong, and static counts"),
    ("claims", (← Report.placedClaimsJson 1 places claims))]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["vectors"] =>
    let out ← IO.getStdout
    for (p, i) in instances.zipIdx do
      for (x, h1, h2) in triplesOf i p do
        out.putStrLn (caseLine p x h1 h2 (valuesOf p x h1 h2))
      for (kind, la, lb, lc) in padKinds p do
        for (x, h1, h2) in padTriples i p la lb lc do
          let (lin, fu) := padValues p x h1 h2
          out.putStrLn (padLine p la lb lc kind x h1 h2 lin fu)
    pure 0
  | ["stats"] =>
    for (p, i) in instances.zipIdx do
      IO.println (statsLine i p)
    pure 0
  | ["manifest"] => IO.println (← IO.ofExcept manifest); pure 0
  | ["check", spec] => runCheck claims spec
  | _ =>
    IO.eprintln "usage: generate (vectors | stats | manifest | check SPEC)"
    pure 2
