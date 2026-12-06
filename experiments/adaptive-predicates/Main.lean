import AdaptivePredicates.Defs
import Evidentc.Claim
import Evidentc.Report

/-!
Generator of the test vectors and of the manifest of the adaptive-predicates experiment.

It imports only `AdaptivePredicates.Defs` (and the shared library), so it is compiled without
mathlib; the theorems are in `AdaptivePredicates.Proof.*` and are named in the manifest.

`vectors` prints one line per input:

* `orient FAM ax ay bx by cx cy = det e F r0 s0 r1 s1 r2 s2 X`: an input of the family `FAM`
  (six coordinates as hexadecimal words), the filter's `det` and bound `e` (hexadecimal, or `-`
  when a coordinate is out of the filter's range, where they are not used), the filter's
  outcome `F`, the outcome and the number of stages of `orient2d` with the budgets 0, 1 and 2,
  and the outcome `X` of `alwaysExact`. Outcomes are written `p` (pos), `n` (neg), `z` (zero),
  `u` (undecided) and `x` (exhausted).
* `threshold x t = r s`: the outcome and the number of stages of `threshold`.

The hand-written Rust prototype is compared with these lines by `vectors_cpu.rs`; it is not
generated from the model.

Usage: `lake exe generate (vectors | manifest)`.

The theorems named in the manifest are listed in `Axioms.lean`; `check.sh` fails if a proven
claim names a theorem that is not there.
-/

open AdaptivePredicates Evidentc Evidentc.Binary32

/-- Eight hexadecimal digits. -/
def hex8 (n : Nat) : String :=
  let s := String.mk (Nat.toDigits 16 n)
  "".pushn '0' (8 - s.length) ++ s

def f (n : Nat) : BitVec 32 := BitVec.ofNat 32 n

def outText : Outcome → String
  | .pos => "p" | .neg => "n" | .zero => "z" | .undecided => "u" | .exhausted => "x"

/-- SplitMix64 on natural numbers below `2^64`: the next state and the output. -/
def splitmix64 (s : Nat) : Nat × Nat :=
  let s := (s + 0x9E3779B97F4A7C15) % 2 ^ 64
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9 % 2 ^ 64
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB % 2 ^ 64
  (s, z ^^^ (z >>> 31))

/-- `count` lists of `k` draws each, from the seed. -/
def draws (count k seed : Nat) : List (List Nat) :=
  ((List.range count).foldl (fun (acc, s) _ =>
    let (rs, s) := (List.range k).foldl (fun (rs, s) _ =>
      let (s, r) := splitmix64 s
      (rs ++ [r], s)) ([], s)
    (acc ++ [rs], s)) ([], seed)).1

/-- The integer `n` as a binary32 value (exact for `|n| < 2^24`). -/
def ofInt (n : Int) : BitVec 32 := if n = 0 then f 0 else ofRat (decide (n < 0)) (n.natAbs * 2 ^ 149) 1

/-- `v / 2^24` for an integer `v` with `|v| ≤ 2^24`, exactly. -/
def ofGrid (v : Int) : BitVec 32 :=
  if v = 0 then f 0 else ofRat (decide (v < 0)) (v.natAbs * 2 ^ 125) 1

/-- A coordinate in `[-1, 1)` on the grid of `2^-24`. -/
def uniform (r : Nat) : BitVec 32 := ofGrid ((r % 2 ^ 25 : Nat) - (2 ^ 24 : Int))

/-- Values on the edges of the format. -/
def specials : List (BitVec 32) := [
  f 0, f 0x80000000, f 0x3F800000, f 0xBF800000, f 0x7F7FFFFF, f 0xFF7FFFFF, f 1, f 0x80000001,
  f 0x00800000, f 0x7F800000, f 0xFF800000, f 0x7FC00000, f 0x5D800000, f 0x5D800001,
  f 0xDD800000, f 0x33000000]

/-- Any finite value with any sign, biased exponent and fraction, or (one draw in eight) one of
`specials`. -/
def endpoint (r : Nat) : BitVec 32 :=
  if r % 8 = 0 then specials.getD (r / 8 % specials.length) 0
  else f ((r / 2 ^ 63) * 2 ^ 31 + (r / 2 ^ 32 % 255) * 2 ^ 23 + r / 2 ^ 8 % 2 ^ 23)

/-- Uniform points in `[-1, 1)²`. -/
def uniformInputs : List (Point × Point × Point) :=
  (draws 3000 6 0x41503031).map fun rs =>
    (⟨uniform rs[0]!, uniform rs[1]!⟩, ⟨uniform rs[2]!, uniform rs[3]!⟩,
      ⟨uniform rs[4]!, uniform rs[5]!⟩)

/-- `a`, `b` uniform and `c = a + t (b - a)` computed in binary32, `t = j / 256` with
`j` in `[-256, 512]`: nearly collinear points. -/
def nearInputs : List (Point × Point × Point) :=
  (draws 3000 5 0x41503032).map fun rs =>
    let a : Point := ⟨uniform rs[0]!, uniform rs[1]!⟩
    let b : Point := ⟨uniform rs[2]!, uniform rs[3]!⟩
    let t := ofRat (decide (rs[4]! % 769 < 256)) (((rs[4]! % 769 : Nat) - 256 : Int).natAbs * 2 ^ 141) 1
    let t := if rs[4]! % 769 = 256 then f 0 else t
    (a, b, ⟨add a.x (mul t (sub b.x a.x)), add a.y (mul t (sub b.y a.y))⟩)

/-- Collinear points with small integer coordinates: `a`, `a + (u, v)`, `a + m (u, v)`. -/
def collinearInputs : List (Point × Point × Point) :=
  (draws 500 5 0x41503033).map fun rs =>
    let i : Int := ((rs[0]! % 1024 : Nat) : Int)
    let j : Int := ((rs[1]! % 1024 : Nat) : Int)
    let u : Int := (rs[2]! % 64 : Nat) - 32
    let v : Int := (rs[3]! % 64 : Nat) - 32
    let m : Int := (rs[4]! % 16 : Nat) - 8
    (⟨ofInt i, ofInt j⟩, ⟨ofInt (i + u), ofInt (j + v)⟩, ⟨ofInt (i + m * u), ofInt (j + m * v)⟩)

/-- Coordinates of any exponent, and specials. -/
def wideInputs : List (Point × Point × Point) :=
  (draws 1000 6 0x41503034).map fun rs =>
    (⟨endpoint rs[0]!, endpoint rs[1]!⟩, ⟨endpoint rs[2]!, endpoint rs[3]!⟩,
      ⟨endpoint rs[4]!, endpoint rs[5]!⟩)

/-- Inputs on the edges: the input of the negative controls, collinear points, subnormal
coordinates (whose products underflow), the range limit `2^60` and the next value, the largest
finite values, infinities and a NaN. -/
def edgeInputs : List (Point × Point × Point) :=
  let P (x y : Nat) : Point := ⟨f x, f y⟩
  [(P 0x3F1A73A8 0x3F47E78E, P 0x41463D5B 0x404212A1, P 0x41701146 0x4062086C),
   (P 0x3F800000 0x3F800000, P 0x40000000 0x40000000, P 0x40400000 0x40400000),
   (P 0 0, P 1 2, P 2 1), (P 0 0, P 2 1, P 1 2), (P 0 0, P 1 1, P 2 2),
   (P 0x80000000 0, P 0 0x80000000, P 0 0),
   (P 0 0, P 0x5D800000 0, P 0 0x5D800000), (P 0 0, P 0x5D800001 0, P 0 0x5D800000),
   (P 0xDD800000 0xDD800000, P 0x5D800000 0xDD800000, P 0x5D800000 0x5D800000),
   (P 0 0, P 0x7F7FFFFF 0, P 0 0x7F7FFFFF), (P 0xFF7FFFFF 0xFF7FFFFF, P 0x7F7FFFFF 0x7F7FFFFF, P 0 0),
   (P 0 0, P 0x7F800000 0, P 0 1), (P 0x7FC00000 0, P 0 0, P 0 0), (P 0 0, P 0 0, P 0xFF800000 0),
   (P 0x00800000 0x00800000, P 0x00800001 0x00800002, P 0x00800002 0x00800004),
   (P 0x3F800000 0, P 0x3F800001 0x33800000, P 0x3F800002 0x34000000)]

def families : List (String × List (Point × Point × Point)) :=
  [("edge", edgeInputs), ("uniform", uniformInputs), ("near", nearInputs),
   ("collinear", collinearInputs), ("wide", wideInputs)]

def orientLine (fam : String) (p : Point × Point × Point) : String :=
  let (a, b, c) := p
  let (det, pp, q) := detFast a b c
  let e := errBoundWith coefC absA pp q
  let de := if allInRange a b c then s!"{hex8 det.toNat} {hex8 e.toNat}" else "- -"
  let o (n : Nat) := let (r, s) := orient2d n a b c; s!"{outText r} {s}"
  s!"orient {fam} {hex8 a.x.toNat} {hex8 a.y.toNat} {hex8 b.x.toNat} {hex8 b.y.toNat} " ++
    s!"{hex8 c.x.toNat} {hex8 c.y.toNat} = {de} {outText (filter a b c)} {o 0} {o 1} {o 2} " ++
    outText (alwaysExact a b c)

/-- The pairs of the threshold predicate: pseudo-random values of any exponent, equal values,
neighbours, and all pairs of `specials`. -/
def thresholdPairs : List (BitVec 32 × BitVec 32) :=
  (draws 4000 2 0x41503035).map (fun rs => (endpoint rs[0]!, endpoint rs[1]!)) ++
  (draws 500 1 0x41503036).map (fun rs => (endpoint rs[0]!, endpoint rs[0]!)) ++
  (draws 500 1 0x41503037).map (fun rs =>
    let x := endpoint rs[0]!
    (x, f ((x.toNat + 1) % 2 ^ 32))) ++
  specials.flatMap (fun x => specials.map (fun t => (x, t)))

def thresholdLine (p : BitVec 32 × BitVec 32) : String :=
  let (r, s) := threshold p.1 p.2
  s!"threshold {hex8 p.1.toNat} {hex8 p.2.toNat} = {outText r} {s}"

/-- With the budget 2: the inputs of a family that the filter decided, that went to the exact
stage, and that were undecided (a coordinate not finite). -/
def tally (inputs : List (Point × Point × Point)) : Nat × Nat × Nat :=
  inputs.foldl (fun (d, e, u) (a, b, c) =>
    match (orient2d 2 a b c).2 with
    | 1 => (d + 1, e, u)
    | 2 => (d, e + 1, u)
    | _ => (d, e, u + 1)) (0, 0, 0)

def tallyText (name : String) (inputs : List (Point × Point × Point)) : String :=
  let (d, e, u) := tally inputs
  s!"{name}: {inputs.length} inputs, {d} decided by the filter, {e} escalated to the exact stage, {u} undecided"

def orientCount : Nat := families.foldl (fun n (_, l) => n + l.length) 0

def claims : List Claim := [
  ⟨"exact_stage", .proven, "AdaptivePredicates.exactDet_eq, AdaptivePredicates.signOf_exactDet, AdaptivePredicates.alwaysExact_decided",
    "the exact stage (exactDet) computes the orientation expression (b.x - a.x)(c.y - a.y) - (b.y - a.y)(c.x - a.x) of three points with binary32 coordinates exactly, in integer arithmetic on the coordinates in units of 2^-149, as the exact real value times 2^298; its sign (signOf) is pos, neg or zero exactly when the real value is positive, negative or zero. Bit patterns are read as real numbers by Binary32Real.toReal"⟩,
  ⟨"error_enclosure", .proven, "AdaptivePredicates.fast_facts, AdaptivePredicates.orient_err_real, AdaptivePredicates.three_factor, AdaptivePredicates.prod_shape, AdaptivePredicates.sub_grid, AdaptivePredicates.add_grid, AdaptivePredicates.rel_of_grid",
    "for every input whose six coordinates are finite with magnitude at most 2^60, every operation of the filter rounded to nearest (Evidentc.Binary32 sub, mul) is finite, |p|, |q| <= 2^125, and the computed det = p - q satisfies |det - D| <= (4u + 2^-44)(|p| + |q|) + 3 * 2^-150 for the exact value D, with u = 2^-24. Subnormal results are covered: sums and differences are exact below 2^-126 (rel_of_grid), products carry an absolute error of at most 2^-150 (Binary32Real.mul_err). The constant is this proof's and is larger than the one Shewchuk (1997) gives for the same expression, which is not proven here"⟩,
  ⟨"computed_bound", .proven, "AdaptivePredicates.errBound_ge, AdaptivePredicates.toReal_coefC, AdaptivePredicates.toReal_absA",
    "for finite p, q with |p|, |q| <= 2^125, the bound e = (C * (|p| + |q|)) + A that the filter computes in binary32 rounded to nearest, with C = 2^-22 + 2^-40 and A = 2^-147, is finite and at least (4u + 2^-44)(|p| + |q|) + 3 * 2^-150"⟩,
  ⟨"filter_sound", .proven, "AdaptivePredicates.filter_sound, AdaptivePredicates.filterWith_cases",
    "the filter alone never returns a wrong sign: for every input bit pattern, if it returns pos the exact orientation is positive, if neg negative; otherwise it is undecided (it never returns zero or exhausted). It decides only when every coordinate is in range and e < |det| (compared exactly)"⟩,
  ⟨"accepted_decisions_sound", .proven, "AdaptivePredicates.orient2d_sound, AdaptivePredicates.filter_eq_signOf",
    "for every budget and every input bit pattern, a pos, neg or zero outcome of orient2d has finite inputs and is the sign of the exact orientation (zero exactly when it is 0), whichever stage decided it"⟩,
  ⟨"complete_with_budget", .proven, "AdaptivePredicates.orient2d_eq_alwaysExact, AdaptivePredicates.alwaysExact_decided",
    "with a budget of at least 2 stages, orient2d gives on every input the outcome of the exact stage alone (alwaysExact), which decides every finite input: no finite input is left undecided or exhausted"⟩,
  ⟨"outcomes_distinguished", .proven, "AdaptivePredicates.orient2d_undecided_iff, AdaptivePredicates.orient2d_exhausted_iff, AdaptivePredicates.orient2d_escalates_iff, AdaptivePredicates.orient2d_stages_le",
    "undecided exactly when a coordinate is not finite (NaN or an infinity: no real value exists); exhausted exactly when the inputs are finite and the budget is 0, or 1 with the filter undecided; the exact stage runs exactly when the inputs are finite, the budget is at least 2 and the filter is undecided (escalation only when the sign is unresolved); the number of stages run is at most the budget"⟩,
  ⟨"threshold", .proven, "AdaptivePredicates.threshold_sound, AdaptivePredicates.threshold_decided",
    "the threshold predicate threshold x t: a pos, neg or zero outcome is the sign of x - t (zero exactly when x = t as real numbers); undecided exactly when x or t is not finite; never exhausted; one binary32 subtraction rounded to nearest decides when both magnitudes are at most 2^60, because a rounded difference has the relative form (x - t)(1 + d) with |d| <= 2^-24 and so the sign of the exact difference; otherwise the exact difference of the units"⟩,
  ⟨"negative_controls", .proven, "AdaptivePredicates.naive_not_sound, AdaptivePredicates.smallBound_not_sound, AdaptivePredicates.undecidedAsZero_not_sound, AdaptivePredicates.ctl_exact_pos, AdaptivePredicates.ctl_bits, AdaptivePredicates.ctl_model_bits, AdaptivePredicates.collinear_bits (the bits by decide +kernel)",
    "on the points (0x3F1A73A8, 0x3F47E78E), (0x41463D5B, 0x404212A1), (0x41701146, 0x4062086C), whose exact orientation is positive, the binary32 expression rounded to nearest is -2^-17: its sign alone (naiveSign) is wrong; the filter with the coefficient 2^-24 instead of 2^-22 + 2^-40 accepts the wrong sign; and a variant that reports zero when the filter is undecided reports equality. The model's filter is undecided there, and orient2d gives pos with 2 stages and exhausted with 1 or 0. (1, 1), (2, 2), (3, 3) are decided zero by the exact stage"⟩,
  ⟨"reference_vectors", .tested, "`generate vectors` (compiled Lean, the definitions of AdaptivePredicates.Defs)",
    s!"the filter's det and bound, the filter's outcome, orient2d with the budgets 0, 1 and 2 and alwaysExact on {orientCount} inputs ({edgeInputs.length} on the edges, {uniformInputs.length} uniform in [-1, 1)^2, {nearInputs.length} nearly collinear, {collinearInputs.length} collinear with integer coordinates, {wideInputs.length} with coordinates of any exponent and specials), and threshold on {thresholdPairs.length} pairs"⟩,
  ⟨"prototype_matches_reference", .tested, "prototype/adaptive_predicates.rs (hand-written, not generated) through vectors_cpu.rs, with rustc 1.97.1 on x86_64 Linux",
    s!"the prototype gives the bits of det and the bound, and the outcomes and numbers of stages, of the vectors on the {orientCount} inputs of orient2d and the {thresholdPairs.length} pairs of threshold (0 mismatched)"⟩,
  ⟨"prototype_filter_random", .tested, "vectors_cpu.rs, with rustc 1.97.1 on x86_64 Linux: the prototype's filter against its exact stage",
    "on 1048576 pseudo-random nearly collinear inputs in range (generated in Rust: a and b uniform in [-1, 1)^2, c = a + t (b - a) in f32 with t a multiple of 1/256 in [-1, 2], all scaled by 2^k with k in [-100, 50]), the filter decided 82927, and every sign that it decided equals the sign of the prototype's exact stage (0 mismatched). This tests the Rust code on inputs beyond the vectors; the soundness of the model's filter is the theorem filter_sound"⟩,
  ⟨"prototype_mutants", .tested, "check.sh: mutated copies of prototype/adaptive_predicates.rs, each compiled with rustc 1.97.1 on x86_64 Linux and run through vectors_cpu.rs",
    "6 mutated copies each fail vectors_cpu.rs: the coefficient 2^-24 instead of 2^-22 + 2^-40, an undecided filter with budget 1 reported undecided instead of exhausted, an undecided filter reported zero instead of running the exact stage, a borrow dropped in the exact stage's subtraction, a carry dropped in its multiplication, and a zero difference of the threshold predicate reported pos"⟩,
  ⟨"cost_comparison", .tested, "`generate vectors` (the stages of orient2d with the budget 2, compiled Lean) and vectors_cpu.rs (the same counts and the operations of each stage, measured on the prototype, written to cost.json, which check.sh compares with the committed one), with rustc 1.97.1 on x86_64 Linux",
    s!"stages run with the budget 2, per family of the vectors: {tallyText "uniform" uniformInputs}; {tallyText "near" nearInputs}; {tallyText "collinear" collinearInputs}; {tallyText "wide" wideInputs}; {tallyText "edge" edgeInputs}; and, measured on the prototype only, random_near (the inputs of prototype_filter_random): 1048576 inputs, 82927 decided by the filter, 965649 escalated to the exact stage, 0 undecided. A filter call is 10 binary32 operations (5 subtractions, 3 multiplications, 2 additions) and 2 absolute values; an exact call is 45 limb subtractions and 90 limb products on 576-bit integers in the prototype; the fixed-precision baseline runs one exact call per finite input. These are counts of operations on these inputs, not times; they depend on the input distribution, and a stage of the prototype's cost on other hardware or with other integer code is not measured"⟩,
  ⟨"host_arithmetic", .assumed, "the Rust reference (Arithmetic and Logical Binary Operators; floating point expressions are not contracted to fused multiply-add), IEEE 754-2019 § 4.3.1 and § 5.4.1",
    "the host's f32 + - * round to nearest, ties to even, without flushing subnormals, and the compiler does not fuse a multiplication and an addition; the prototype's filter rests on these, and the tests above check it on finitely many inputs"⟩,
  ⟨"prototype_proven", .unknown, "none: prototype/adaptive_predicates.rs is written by hand, not lowered from the model",
    "no theorem is about the Rust code; it is checked only by the tests above"⟩,
  ⟨"not_covered", .unknown, "none",
    "not proven or not attempted: Shewchuk's smaller error constants and his intermediate stages (B and C, which extend precision with error-free transformations on expansions before the exact result); a tight bound, or how often the filter decides on any input distribution (only the counts above, on these inputs); other predicates (incircle, 3D orientation); other formats; GPU targets, where WGSL may flush subnormals to zero (WGSL § 15.7.2), which the filter's proof does not allow; running time"⟩
]

/-- The target and the layer of the claims of this manifest that `Report.place` does not
place. -/
def places : String → Option (Report.Target × Report.Layer)
  | "exact_stage" | "error_enclosure" | "computed_bound" | "filter_sound"
  | "accepted_decisions_sound" | "complete_with_budget" | "outcomes_distinguished" | "threshold"
  | "negative_controls" => some (.shared, .model)
  | "prototype_matches_reference" | "prototype_filter_random" | "prototype_mutants"
  | "cost_comparison" | "host_arithmetic" | "prototype_proven" => some (.rust, .execution)
  | _ => none

#guard Report.allPlaced places claims

def manifest : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "an adaptive orientation predicate on binary32 points (a binary32 filter with a proven error bound, escalating to an exact integer stage within a budget of stages) and a threshold predicate, with outcomes pos, neg, zero, undecided and exhausted"),
    ("claims", (← Report.placedClaimsJson 1 places claims))]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["vectors"] =>
    for (fam, inputs) in families do
      for p in inputs do IO.println (orientLine fam p)
    for p in thresholdPairs do IO.println (thresholdLine p)
    pure 0
  | ["manifest"] => IO.println (← IO.ofExcept manifest); pure 0
  | _ =>
    IO.eprintln "usage: generate (vectors | manifest)"
    pure 2
