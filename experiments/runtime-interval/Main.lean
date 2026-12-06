import RuntimeInterval.Defs
import Evidentc.Claim
import Evidentc.Report

/-!
Generator of the test vectors and of the manifest of the runtime-interval experiment.

It imports only `RuntimeInterval.Defs` (and the shared library), so it is compiled without
mathlib; the theorems are in `RuntimeInterval.Proof.*` and are named in the manifest.

`vectors` prints one line per input:

* `op X Y = A S M D`: two intervals and their sum, difference, product (`Ival.add`,
  `Ival.sub`, `Ival.mul`) and quotient (`Ival.div`), computed by compiled Lean. An interval
  is three hexadecimal words, `0 0 0` for `empty` and `1 lo hi` for a range; a quotient is a
  tag (`0` empty, `1` one interval, `2` two) and two intervals.
* `refine F lo hi w budget = tag left n pieces`: `refine` of the inclusion function `F`
  (`0` for `quad`, `1` for `runge`) with the outcome (`0` met, `1` unmet), the fuel left, the
  number of pieces, and each piece (`lo hi` and its enclosure).

The hand-written Rust prototype is compared with these lines by `vectors_cpu.rs`; it is not
generated from the model.

Usage: `lake exe generate (vectors | manifest)`.

The theorems named in the manifest are listed in `Axioms.lean`; `check.sh` fails if a proven
claim names a theorem that is not there.
-/

open RuntimeInterval Evidentc Evidentc.Binary32

/-- Eight hexadecimal digits. -/
def hex8 (n : Nat) : String :=
  let s := String.mk (Nat.toDigits 16 n)
  "".pushn '0' (8 - s.length) ++ s

def f (n : Nat) : BitVec 32 := BitVec.ofNat 32 n

def ivalText : Ival → String
  | .empty => "0 00000000 00000000"
  | .range a b => s!"1 {hex8 a.toNat} {hex8 b.toNat}"

def divText : DivResult → String
  | .empty => s!"0 {ivalText .empty} {ivalText .empty}"
  | .one i => s!"1 {ivalText i} {ivalText .empty}"
  | .two i j => s!"2 {ivalText i} {ivalText j}"

/-- SplitMix64 on natural numbers below `2^64`: the next state and the output. -/
def splitmix64 (s : Nat) : Nat × Nat :=
  let s := (s + 0x9E3779B97F4A7C15) % 2 ^ 64
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9 % 2 ^ 64
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB % 2 ^ 64
  (s, z ^^^ (z >>> 31))

/-- Values on the edges of the format and of the operations. -/
def specials : List (BitVec 32) := [
  f 0, f 0x80000000, f 0x3F800000, f 0xBF800000, f 0x3F000000, f 0x40000000, f 0x40400000,
  f 0xC0400000, f 0x7F7FFFFF, f 0xFF7FFFFF, f 1, f 0x80000001, f 0x00800000, f 0x80800000,
  f 0x7F800000, f 0xFF800000, f 0x7FC00000, f 0x33000000, f 0x7149F2CA, f 0x0DA24260,
  f 0x5F800000, f 0x1F800000, f 0x3EAAAAAB, f 0x4B800001]

/-- An endpoint from a draw: one of `specials` (one draw in eight), or a finite value with any
sign, biased exponent and fraction. -/
def endpoint (r : Nat) : BitVec 32 :=
  if r % 8 = 0 then specials.getD (r / 8 % specials.length) 0
  else
    let e := r / 2 ^ 32 % 255
    f ((r / 2 ^ 63) * 2 ^ 31 + e * 2 ^ 23 + r / 2 ^ 8 % 2 ^ 23)

/-- A finite value with a biased exponent in `[100, 155)`, so that products and quotients of
two of them neither overflow nor underflow. -/
def moderate (r : Nat) : BitVec 32 :=
  f ((r / 2 ^ 63) * 2 ^ 31 + (100 + r / 2 ^ 32 % 55) * 2 ^ 23 + r / 2 ^ 8 % 2 ^ 23)

/-- A range from two draws, in order (one in sixteen left as drawn, possibly reversed). -/
def ordered (r a b : BitVec 32) : Ival :=
  if r.toNat % 16 = 0 || leB a b then .range a b else .range b a

/-- `count` pairs of intervals from `gen`, from the seed. -/
def pairs (count seed : Nat) (gen : Nat → Nat → Nat → Ival) : List (Ival × Ival) :=
  ((List.range count).foldl (fun (acc, s) _ =>
    let (s, r1) := splitmix64 s
    let (s, r2) := splitmix64 s
    let (s, r3) := splitmix64 s
    let (s, r4) := splitmix64 s
    let (s, r5) := splitmix64 s
    let (s, r6) := splitmix64 s
    (acc ++ [(gen r1 r2 r3, gen r4 r5 r6)], s)) ([], seed)).1

/-- Intervals on the edges: points, signs, zeros, infinite and empty ones. -/
def edgeIvals : List Ival :=
  [.empty, .range (f 0) (f 0), .range (f 0x80000000) (f 0), .range (f 0x3F800000) (f 0x3F800000),
    .range (f 0xBF800000) (f 0x3F800000), .range (f 0) (f 0x3F800000),
    .range (f 0xBF800000) (f 0x80000000), .range (f 0xFF800000) (f 0x7F800000),
    .range (f 0xFF800000) (f 0), .range (f 0) (f 0x7F800000), .range (f 0x3F800000) (f 0x7F800000),
    .range (f 0xFF800000) (f 0xBF800000), .range (f 0x7F7FFFFF) (f 0x7F800000),
    .range (f 0xFF7FFFFF) (f 0x7F7FFFFF), .range (f 1) (f 1), .range (f 0x80000001) (f 1),
    .range (f 0x40000000) (f 0x40400000), .range (f 0xC0400000) (f 0xC0000000),
    .range (f 0x7FC00000) (f 0x3F800000), .range (f 0x3F800000) (f 0), .range (f 0x7F800000) (f 0x7F800000),
    .range (f 0xFF800000) (f 0xFF800000), .range (f 0x33000000) (f 0x33000000),
    .range (f 0x7F7FFFFF) (f 0x7F7FFFFF), .range (f 0x00800000) (f 0x3F000000)]

/-- Every pair of intervals of the vectors: all pairs of `edgeIvals`, pseudo-random point
intervals of moderate values (directed rounding of every operation on one pair of values),
pseudo-random point intervals of any finite or special values, and pseudo-random ranges. -/
def opPairs : List (Ival × Ival) :=
  edgeIvals.flatMap (fun X => edgeIvals.map (fun Y => (X, Y))) ++
  pairs 4000 0x52554E31 (fun r _ _ => let v := moderate r; .range v v) ++
  pairs 4000 0x52554E32 (fun r _ _ => let v := endpoint r; .range v v) ++
  pairs 8000 0x52554E33 (fun r1 r2 r3 => ordered (f r3) (endpoint r1) (endpoint r2))

def opLine (X Y : Ival) : String :=
  s!"op {ivalText X} {ivalText Y} = {ivalText (X.add Y)} {ivalText (X.sub Y)} " ++
    s!"{ivalText (X.mul Y)} {divText (X.div Y)}"

/-- The refinements of the vectors: `(F, lo, hi, w, budget)`. -/
def refineCases : List (Nat × BitVec 32 × BitVec 32 × BitVec 32 × Nat) :=
  -- x · (1 - x) on [0, 1], widths 2^-2, 2^-6, 2^-10 and 0
  [0x3E800000, 0x3C800000, 0x3A800000, 0].flatMap (fun w =>
    [1, 16, 256, 4096].map (fun b => (0, f 0, f 0x3F800000, f w, b))) ++
  -- 1 / (1 + x²) on [-2, 2], widths 2^-2 and 2^-6
  [0x3E800000, 0x3C800000].flatMap (fun w =>
    [1, 16, 256, 4096].map (fun b => (1, f 0xC0000000, f 0x40000000, f w, b)))

def fnOf : Nat → Ival → Ival
  | 0 => quad
  | _ => runge

def pieceText (p : Piece) : String := s!"{hex8 p.lo.toNat} {hex8 p.hi.toNat} {ivalText p.enc}"

def refineLine (c : Nat × BitVec 32 × BitVec 32 × BitVec 32 × Nat) : String :=
  let (fn, lo, hi, w, b) := c
  let (done, pending, left) := refineLoop (fnOf fn) w b [⟨lo, hi, fnOf fn (.range lo hi)⟩] []
  let tag := match refine (fnOf fn) lo hi w b with | .met _ => 0 | .unmet _ _ => 1
  let ps := done ++ pending
  s!"refine {fn} {hex8 lo.toNat} {hex8 hi.toNat} {hex8 w.toNat} {b} = {tag} {left} {ps.length} " ++
    " ".intercalate (ps.map pieceText)

/-- The outcome of one refinement case: met or unmet, the pieces, and the fuel left. -/
def outcome (fn : Nat) (w : Nat) (b : Nat) : String :=
  let (lo, hi) := if fn = 0 then (f 0, f 0x3F800000) else (f 0xC0000000, f 0x40000000)
  let (done, pending, left) := refineLoop (fnOf fn) (f w) b [⟨lo, hi, fnOf fn (.range lo hi)⟩] []
  let tag := match refine (fnOf fn) lo hi (f w) b with | .met _ => "met" | .unmet _ _ => "unmet"
  s!"{tag} with {(done ++ pending).length} pieces and {left} of {b} left"

def opCount : Nat := opPairs.length
def edgeCount : Nat := edgeIvals.length

def claims : List Claim := [
  ⟨"directed_rounding", .proven, "RuntimeInterval.down_loOk, RuntimeInterval.up_hiOk, RuntimeInterval.up_eq_neg_down, RuntimeInterval.magDown_spec, RuntimeInterval.magUp_spec",
    "RuntimeInterval.down and RuntimeInterval.up are rounding functions of the shared library's interface Evidentc.Binary32.Rounding (a sign and a nonnegative rational p / q in units of 2^-149). For every p and q > 0, down gives -inf or a finite value at most the exact value, and up gives +inf or a finite value at least it, as real numbers (bit patterns read by Binary32Real.toReal); up is the negation of down of the negated value. That down gives the greatest such value (correct rounding toward -inf) is not proven"⟩,
  ⟨"containment_add_sub_mul", .proven, "RuntimeInterval.neg_sound, RuntimeInterval.add_sound, RuntimeInterval.sub_sound, RuntimeInterval.mul_sound (with RuntimeInterval.loMul_loOk, RuntimeInterval.loOk_minLo)",
    "for every pair of intervals X and Y of binary32 endpoints (empty, with -inf or +inf endpoints, with a NaN endpoint or with lo > hi, which have no members) and every real x in X and y in Y: -x is in -X, x + y in X + Y, x - y in X - Y and x * y in X * Y. The endpoints are computed with rounding toward -inf, the upper ones as the negation of the lower bound of the negated operation; a corner 0 * inf is 0"⟩,
  ⟨"containment_div", .proven, "RuntimeInterval.div_sound, RuntimeInterval.memD_hull",
    "for every pair of intervals X and Y and every real x in X and y in Y with y != 0, x / y is in X / Y (in its one interval, or in one of its two), and in the hull of X / Y. Division by 0 has no real value and is not enclosed"⟩,
  ⟨"division_across_zero", .proven, "RuntimeInterval.Ival.div (definition), RuntimeInterval.div_sound, RuntimeInterval.div_across_bits (decide +kernel)",
    "the result of X / Y is explicit: a positive or negative divisor gives one interval from the corners; a divisor [0, 0] (no member other than 0) gives DivResult.empty; a divisor that contains 0 and a dividend that contains 0 give the whole line; a divisor that contains 0 and a dividend of one sign give the half-line or half-lines on the sides of 0 that the divisor reaches, two (DivResult.two) when it reaches both, as [1, 1] / [-1, 1] = [-inf, -1] and [1, +inf]. Since div_sound covers every result, DivResult.empty is returned only when no x and y != 0 exist"⟩,
  ⟨"refinement", .proven, "RuntimeInterval.refine_sound, RuntimeInterval.refine_met_width, RuntimeInterval.refine_unmet_budget, RuntimeInterval.quad_incl, RuntimeInterval.runge_incl",
    "for every inclusion function F of a real function f, refine F lo hi w budget bisects [lo, hi] at most budget times, examining pieces in order. In both outcomes, every member x of [lo, hi] lies in a returned piece whose enclosure contains f x. When it reports met, every enclosure is empty or has finite endpoints with hi - lo <= w as real numbers. When it reports unmet, pieces not yet examined remain (they may already meet the width) and the budget is used up: unmet reports a resource limit, and no width is claimed. quad and runge are inclusion functions of x * (1 - x) and 1 / (1 + x * x)"⟩,
  ⟨"negative_controls", .proven, "RuntimeInterval.addNearest_not_sound, RuntimeInterval.add_outward_bits, RuntimeInterval.divNaive_not_sound, RuntimeInterval.refineClaim_width_false, RuntimeInterval.refine_unmet_bits (the bits by decide +kernel)",
    "three mistakes are refuted on known inputs: endpoints rounded to nearest instead of outward ([1, 1] + [2^-25, 2^-25] = [1, 1], which does not contain 1 + 2^-25, where the model gives [1, 1 + 2^-23]); a divisor that contains 0 divided by its corners as if it were positive ([1, 1] / [-1, 1] = [-1, 1], which does not contain 1 / 0.5); and a refinement that reports met once the budget is used up (x * (1 - x) on [0, 1] to width 2^-6 with a budget of 1 examined piece, where the model reports unmet)"⟩,
  ⟨"reference_vectors", .tested, "`generate vectors` (compiled Lean, the definitions of RuntimeInterval.Defs)",
    s!"the sum, difference, product and quotient of {opCount} pairs of intervals ({edgeCount * edgeCount} pairs of {edgeCount} intervals on the edges, 4000 pseudo-random pairs of point intervals of moderate values, 4000 of any finite or special values, and 8000 pseudo-random ranges, 1 in 16 left reversed), and {refineCases.length} refinements"⟩,
  ⟨"prototype_matches_reference", .tested, "prototype/runtime_interval.rs (hand-written, not generated) through vectors_cpu.rs, with rustc 1.97.1 on x86_64 Linux",
    s!"the prototype gives the bits of the vectors on the {opCount} pairs of intervals and the outcomes, budgets left and pieces of the {refineCases.length} refinements (0 mismatched)"⟩,
  ⟨"prototype_directed_rounding", .tested, "vectors_cpu.rs, with rustc 1.97.1 on x86_64 Linux: the prototype's rounding toward -inf and +inf against the host's f64 arithmetic",
    "on 4194304 pseudo-random pairs of finite values of any exponent, the product rounded down and up brackets the exact product (computed in f64, where it is exact), the two are equal or adjacent, and equal to the product when it is a binary32 value (0 mismatched); the same for sums on 4194304 pairs whose biased exponents lie in a window of 25 (0 mismatched). This tests that the emulated rounding is correct rounding toward -inf and +inf on these inputs; with prototype_matches_reference, that the model's down and up agree with it on the vectors. Says nothing about other inputs or hosts"⟩,
  ⟨"prototype_mutants", .tested, "check.sh: mutated copies of prototype/runtime_interval.rs, each compiled with rustc 1.97.1 on x86_64 Linux and run through vectors_cpu.rs",
    "5 mutated copies each fail vectors_cpu.rs: sums rounded to nearest, products rounded to nearest, a divisor [0, d] treated as positive, a divisor [0, 0] giving [0, 0] instead of no member, and a refinement that reports met when the budget is used up"⟩,
  ⟨"refinement_outcomes", .tested, "`generate vectors` (compiled Lean) and the prototype through vectors_cpu.rs, with rustc 1.97.1 on x86_64 Linux",
    s!"x * (1 - x) on [0, 1] to width 2^-6: {outcome 0 0x3C800000 16}, {outcome 0 0x3C800000 256}; to width 0: {outcome 0 0 4096}; 1 / (1 + x * x) on [-2, 2] to width 2^-6: {outcome 1 0x3C800000 256}, {outcome 1 0x3C800000 4096}. The enclosure of 1 / (1 + x * x) on a piece around 0 is a half-line until the piece is split, since X * X then contains negative numbers and the divisor 1 + X * X contains 0"⟩,
  ⟨"host_arithmetic", .assumed, "the Rust reference (Arithmetic and Logical Binary Operators; Numeric cast: f64 to f32 rounds to nearest, ties to even) and its standard library (f32::next_up, f32::next_down), IEEE 754-2019 § 4.3.1 and § 5.4.1",
    "the host's f32 and f64 + - * / round to nearest, ties to even, without flushing subnormals; TwoSum then gives the exact error of a sum that does not overflow, and the product of two f32 values converted to f64 is exact. The prototype's directed rounding rests on these; the tests above check it on finitely many inputs"⟩,
  ⟨"prototype_proven", .unknown, "none: prototype/runtime_interval.rs is written by hand, not lowered from the model",
    "no theorem is about the Rust code; it is checked only by the tests above"⟩,
  ⟨"tightness", .unknown, "none",
    "not proven: that down and up give the nearest binary32 values in their directions (tested only, see prototype_directed_rounding); that a result has lo <= hi; how much wider than the exact range an enclosure is; that refinement meets a width within any budget"⟩,
  ⟨"other_operations_and_targets", .unknown, "none",
    "square root and other functions, other formats, and WGSL are not covered. WGSL has no control of the rounding direction, may flush subnormals to zero (WGSL § 15.7.2) and computes x / y within 2.5 ULP (§ 15.7.4), so outward rounding there would need a widening by a bound on the error of each operation rather than the exact test used here; it is not attempted. No GPU run was made"⟩
]

/-- The target and the layer of the claims of this manifest that `Report.place` does not
place. -/
def places : String → Option (Report.Target × Report.Layer)
  | "directed_rounding" | "containment_add_sub_mul" | "containment_div" | "division_across_zero"
  | "refinement" | "negative_controls" | "tightness" | "other_operations_and_targets" =>
    some (.shared, .model)
  | "prototype_matches_reference" | "prototype_directed_rounding" | "prototype_mutants"
  | "refinement_outcomes" | "host_arithmetic" | "prototype_proven" => some (.rust, .execution)
  | _ => none

#guard Report.allPlaced places claims

def manifest : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "intervals of binary32 values with outward rounding: addition, subtraction, multiplication and division (with an explicit result when the divisor contains zero), and refinement by bisection to a requested width within a budget"),
    ("claims", (← Report.placedClaimsJson 1 places claims))]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["vectors"] =>
    for (X, Y) in opPairs do IO.println (opLine X Y)
    for c in refineCases do IO.println (refineLine c)
    pure 0
  | ["manifest"] => IO.println (← IO.ofExcept manifest); pure 0
  | _ =>
    IO.eprintln "usage: generate (vectors | manifest)"
    pure 2
