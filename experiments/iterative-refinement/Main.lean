import IterativeRefinement.Defs
import Evidentc.Claim
import Evidentc.Report

/-!
Generator of the test vectors and of the manifest of the iterative-refinement experiment.

It imports only `IterativeRefinement.Defs` (and the shared library), so it is compiled without
mathlib; the theorems are in `IterativeRefinement.Proof.*` and are named in the manifest.

`vectors` prints one line per system:

* `solve FAM a11 a12 a21 a22 b1 b2 tol = S1 k1 y1 z1 S8 k8 y8 z8`: a system of the family
  `FAM` (seven hexadecimal words), and the status, the number of inner solves and the bits of
  the returned `x` of `refine` with the budgets 1 and 8. Statuses are written `a` (accepted),
  `x` (budgetExhausted), `c` (notConverging), `i` (factorizationFailed) and `v` (invalid).

The hand-written Rust prototype is compared with these lines by `vectors_cpu.rs`; it is not
generated from the model.

Usage: `lake exe generate (vectors | manifest)`.

The theorems named in the manifest are listed in `Axioms.lean`; `check.sh` fails if a proven
claim names a theorem that is not there.
-/

open IterativeRefinement Evidentc Evidentc.Binary32

/-- Eight hexadecimal digits. -/
def hex8 (n : Nat) : String :=
  let s := String.mk (Nat.toDigits 16 n)
  "".pushn '0' (8 - s.length) ++ s

def f (n : Nat) : BitVec 32 := BitVec.ofNat 32 n

def statusText : Outcome → String
  | .accepted => "a" | .budgetExhausted => "x" | .notConverging => "c"
  | .factorizationFailed => "i" | .invalid => "v"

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

/-- `v / 2^24` for an integer `v` with `|v| ≤ 2^24`, exactly. -/
def ofGrid (v : Int) : BitVec 32 :=
  if v = 0 then f 0 else ofRat (decide (v < 0)) (v.natAbs * 2 ^ 125) 1

/-- A value in `[-1, 1)` on the grid of `2^-24`. -/
def uniform (r : Nat) : BitVec 32 := ofGrid ((r % 2 ^ 25 : Nat) - (2 ^ 24 : Int))

/-- `2^e` for `-149 ≤ e ≤ 127`. -/
def pow2 (e : Int) : BitVec 32 := ofRat false (2 ^ (e + 149).toNat) 1

/-- `b = A x` computed in binary32, rounded to nearest. -/
def withSolution (a11 a12 a21 a22 x1 x2 : BitVec 32) : System :=
  ⟨a11, a12, a21, a22, add (mul a11 x1) (mul a12 x2), add (mul a21 x1) (mul a22 x2)⟩

/-- Diagonally dominant: `2 ± u` on the diagonal, `u` off it, `u` uniform in `[-1, 1)`;
`b = A x` in binary32 for a uniform `x`. Every row is strictly diagonally dominant. -/
def wellInputs : List System :=
  (draws 1000 8 0x49523031).map fun rs =>
    let d (r s : Nat) := if s % 2 = 0 then add (pow2 1) (uniform r) else sub (uniform r) (pow2 1)
    withSolution (d rs[0]! rs[6]!) (uniform rs[1]!) (uniform rs[2]!) (d rs[3]! (rs[6]! / 2))
      (uniform rs[4]!) (uniform rs[5]!)

/-- Every entry uniform in `[-1, 1)`; `b = A x` in binary32 for a uniform `x`. -/
def uniformInputs : List System :=
  (draws 1000 6 0x49523032).map fun rs =>
    withSolution (uniform rs[0]!) (uniform rs[1]!) (uniform rs[2]!) (uniform rs[3]!)
      (uniform rs[4]!) (uniform rs[5]!)

/-- Nearly dependent rows: the first row `(a, c)` uniform, the second `(a, c) + 2^-k (v, w)`
in binary32 with `(v, w)` uniform and `k` in `[lo, hi]`, so that the condition number is
about `2^k`; `b = A x` in binary32 for a uniform `x`. -/
def illInputs (lo hi seed : Nat) : List System :=
  (draws 500 7 seed).map fun rs =>
    let k : Int := ((lo + rs[6]! % (hi - lo + 1) : Nat) : Int)
    let e := pow2 (-k)
    let a := uniform rs[0]!
    let c := uniform rs[1]!
    withSolution a c (add a (mul e (uniform rs[2]!))) (add c (mul e (uniform rs[3]!)))
      (uniform rs[4]!) (uniform rs[5]!)

/-- The tolerance of each family. -/
def tolOf : String → BitVec 32
  | "well" => pow2 (-23)
  | "uniform" => pow2 (-20)
  | _ => pow2 (-10)

/-- Systems on the edges: the inputs of the negative controls, the identity, an exactly
representable solution with `tol = 0`, a solution that is not representable with `tol = 0`,
a factorization with a zero second pivot, an iterate that overflows, a subnormal matrix,
singular matrices, non-finite entries, a negative tolerance, a well-conditioned matrix whose
second pivot overflows (`[[3e38, 3e38], [-3e38, 3e38]]`), and systems whose solution is a sum of
values about `2^60` apart, where a residual evaluated in binary64 instead of exactly rounds
(`b - A x` cancels a large term and keeps a tiny one). -/
def edgeInputs : List (System × BitVec 32) :=
  let S (a11 a12 a21 a22 b1 b2 : Nat) : System := ⟨f a11, f a12, f a21, f a22, f b1, f b2⟩
  [(S 0x40400000 0 0 0x3F800000 0x3F800000 0, f 0x30800000),
   (S 0x3F800000 0x3F800000 0x3F800000 0x3F800008 0x40000000 0x40000004, f 0x3A800000),
   (S 0x3F800000 0 0 0x3F800000 0x3FC00000 0xC0200000, f 0),
   (S 0x40000000 0x3F800000 0x3F800000 0x40000000 0x40400000 0x40400000, f 0),
   (S 0x40000000 0x3F800000 0x3F800000 0x40000000 0x3F800000 0, f 0),
   (S 0x40400000 0x3F800000 0x3F800000 0x3EAAAAAB 0x3F800000 0x3F800000, f 0x33800000),
   (S 0x0DA24260 0 0 0x0DA24260 0x7F000000 0x7F000000, f 0x3F800000),
   (S 0x00000003 0x00000001 0x00000001 0x00000002 0x00000001 0x00000004, f 0),
   (S 0x3F800000 0x40000000 0x40000000 0x40800000 0x3F800000 0x3F800000, f 0x3F800000),
   (S 0 0 0 0 0 0, f 0x3F800000),
   (S 0x7FC00000 0 0 0x3F800000 0x3F800000 0x3F800000, f 0x3F800000),
   (S 0x3F800000 0 0 0x3F800000 0x7F800000 0x3F800000, f 0x3F800000),
   (S 0x3F800000 0 0 0x3F800000 0x3F800000 0x3F800000, f 0x7F800000),
   (S 0x3F800000 0 0 0x3F800000 0x3F800000 0x3F800000, f 0xBF800000),
   (S 0x3F800000 0 0 0x3F800000 0x3F800000 0x3F800000, f 0x80000000),
   (S 0 0x3F800000 0x3F800000 0 0x40000000 0x40400000, f 0),
   (S 0x7F61B1E6 0x7F61B1E6 0xFF61B1E6 0x7F61B1E6 0x7F61B1E6 0, f 0x3F800000),
   (S 0x3F800000 0x3F800000 0 0x3F800000 0x4E800000 0x30800000, f 0x2B800000),
   (S 0 0x3F800000 0x3F800000 0x3F800000 0x30800000 0x4E800000, f 0x2B800000),
   (S 0x3F800000 0x3A800000 0 0x3F800000 0x53800000 0x35800000, f 0x2B800000),
   (S 0x3F800000 0 0x3F800000 0x3F800000 0x30800000 0xCE800000, f 0x2B800000)]

def families : List (String × List (System × BitVec 32)) :=
  [("edge", edgeInputs)] ++
  ([("well", wellInputs), ("uniform", uniformInputs),
    ("ill_4_10", illInputs 4 10 0x49523033), ("ill_11_17", illInputs 11 17 0x49523034),
    ("ill_18_24", illInputs 18 24 0x49523035)].map fun (n, l) => (n, l.map (·, tolOf n)))

def familyOf (name : String) : List (System × BitVec 32) :=
  (families.lookup name).getD []

def resultText (r : Result) : String :=
  s!"{statusText r.status} {r.steps} {hex8 r.x1.toNat} {hex8 r.x2.toNat}"

def solveLine (fam : String) (p : System × BitVec 32) : String :=
  let (s, t) := p
  s!"solve {fam} {hex8 s.a11.toNat} {hex8 s.a12.toNat} {hex8 s.a21.toNat} {hex8 s.a22.toNat} " ++
    s!"{hex8 s.b1.toNat} {hex8 s.b2.toNat} {hex8 t.toNat} = " ++
    s!"{resultText (refine 1 s t)} {resultText (refine 8 s t)}"

/-- The statuses of `refine` with the given budget on a family: accepted, budgetExhausted,
notConverging, factorizationFailed, invalid. -/
def tally (budget : Nat) (inputs : List (System × BitVec 32)) : List Nat :=
  inputs.foldl (fun acc (s, t) =>
    let i := match (refine budget s t).status with
      | .accepted => 0 | .budgetExhausted => 1 | .notConverging => 2
      | .factorizationFailed => 3 | .invalid => 4
    acc.modify i (· + 1)) [0, 0, 0, 0, 0]

def tallyText (name : String) (inputs : List (System × BitVec 32)) : String :=
  let t := tally 8 inputs
  let o := tally 1 inputs
  s!"{name}: {inputs.length} systems; budget 8: {t[0]!} accepted, {t[1]!} budget exhausted, " ++
    s!"{t[2]!} not converging, {t[3]!} factorization failed, {t[4]!} invalid; budget 1: {o[0]!} accepted, " ++
    s!"{o[1]!} budget exhausted, {o[2]!} not converging"

def solveCount : Nat := families.foldl (fun n (_, l) => n + l.length) 0

def claims : List Claim := [
  ⟨"acceptance_test_sound", .proven, "IterativeRefinement.accepts_sound, IterativeRefinement.cramer_err, IterativeRefinement.residual_eq, IterativeRefinement.detU_eq, IterativeRefinement.invNormU_eq",
    "for every 2x2 system A x = b with binary32 entries and det A != 0, and every binary32 x and tol: if the acceptance test holds, ||b - A x||inf * max(|a22| + |a12|, |a21| + |a11|) <= |tol| * |det A| evaluated exactly in integers on the values in units of 2^-149 (accepts), then |x_i - y_i| <= |tol| for i = 1, 2 and every real solution y of A y = b. The bound is Cramer's rule, det A (x - y) = adj(A) (A x - A y), with the infinity-norm of adj(A); it does not depend on how x was computed. Bit patterns are read as real numbers by Binary32Real.toReal"⟩,
  ⟨"exact_solution", .proven, "IterativeRefinement.exactSolution_spec",
    "when det A != 0, (n1 / d, n2 / d) from exactSolution (Cramer's rule in exact integers) solves the system over the reals, and every real solution equals it"⟩,
  ⟨"accepted_results_sound", .proven, "IterativeRefinement.refine_sound, IterativeRefinement.loop_spec",
    "for every budget and every input bit pattern, an accepted result of refine has valid input (finite entries and tolerance, tol >= 0, det A != 0), a finite x, and |x_i - y_i| <= tol for the exact real solution y. Nothing about the binary32 factorization, the inner solve or the rounding of the residual is assumed: they only choose the iterates, and the test is exact"⟩,
  ⟨"exact_solutions_accepted", .proven, "IterativeRefinement.accepts_of_solution",
    "a binary32 x that solves the system exactly over the reals passes the acceptance test for every tolerance (the test is not vacuous); an x that is only close may fail it, since the test is sufficient, not necessary"⟩,
  ⟨"outcomes_distinguished", .proven, "IterativeRefinement.refine_invalid_iff, IterativeRefinement.refine_factorizationFailed_iff, IterativeRefinement.refine_unmet, IterativeRefinement.verdict_accepted_iff, IterativeRefinement.verdict_cases, IterativeRefinement.loop_spec, IterativeRefinement.refine_eq",
    "invalid exactly when an entry or tol is not finite, tol < 0, or det A = 0 (computed exactly); factorizationFailed exactly when the input is valid and the second pivot of the binary32 factorization with partial pivoting is zero or not finite (it rounded to zero or overflowed; A is then nonsingular). factorizationFailed is not a test of the condition number: a well-conditioned matrix such as [[3e38, 3e38], [-3e38, 3e38]] gets it when the pivot overflows, and ill-conditioned matrices usually end as notConverging or budgetExhausted; budgetExhausted only after budget inner solves; for budgetExhausted and notConverging the input is valid and the returned x fails the acceptance test; notConverging when the exact residual norm did not decrease from one iterate to the next or an iterate was not finite (also when the solution is outside the binary32 range); accepted exactly when the test holds at the returned x"⟩,
  ⟨"termination_budget", .proven, "IterativeRefinement.refine_steps_le, IterativeRefinement.loop_spec (refine is structural recursion on the budget: IterativeRefinement.loop (definition))",
    "refine terminates for every input and budget, and runs at most budget inner solves (and at most budget + 1 exact residuals). This is termination by construction, not convergence"⟩,
  ⟨"escalation", .proven, "IterativeRefinement.solveOrExact_sound",
    "solveOrExact returns the refined binary32 x, which is within tol of every real solution; or, for every unmet outcome other than invalid, the exact rational solution (n1 / d, n2 / d) with d != 0; or invalid exactly for invalid input"⟩,
  ⟨"negative_controls", .proven, "IterativeRefinement.residualF32_not_sound, IterativeRefinement.residualOnly_not_sound, IterativeRefinement.err_gt, IterativeRefinement.ctl_bits, IterativeRefinement.ctl_model_bits, IterativeRefinement.outcomes_reached (the bits by decide +kernel)",
    "the acceptance test with the residual evaluated in binary32 rounded to nearest accepts x = (0x3EAAAAAB, 0) for A = diag(3, 1), b = (1, 0), tol = 2^-30, whose error |x_1 - 1/3| = 2^-25 / 3 exceeds tol (the binary32 residual is 0); the test ||b - A x||inf <= tol on the exact residual, without the conditioning factor, accepts x = (2, 0) for A = [[1, 1], [1, 1 + 2^-20]], b = (2, 2 + 2^-20), tol = 2^-10, whose error is 1. The model rejects both, returns notConverging on the first system and accepted with x = (1, 1) on the second with the budget 8; every outcome is reached on some input"⟩,
  ⟨"convergence", .unknown, "none: measured only (cost_comparison)",
    "not proven: that the iterates converge, how many inner solves an acceptance takes, or for which condition numbers the refinement reaches a given tolerance. Classical analyses of iterative refinement give such results under assumptions on the condition number and the precisions; none is proven or claimed here"⟩,
  ⟨"reference_vectors", .tested, "`generate vectors` (compiled Lean, the definitions of IterativeRefinement.Defs)",
    s!"the status, the number of inner solves and the bits of x of refine with the budgets 1 and 8 on {solveCount} systems ({edgeInputs.length} on the edges, {wellInputs.length} diagonally dominant, {uniformInputs.length} uniform, and 500 each with nearly dependent rows 2^-k apart for k in [4, 10], [11, 17] and [18, 24])"⟩,
  ⟨"prototype_matches_reference", .tested, "prototype/iterative_refinement.rs (hand-written, not generated) through vectors_cpu.rs, with rustc 1.97.1 on x86_64 Linux",
    s!"the prototype gives the status, the number of inner solves and the bits of x of the vectors on the {solveCount} systems with the budgets 1 and 8 (0 mismatched)"⟩,
  ⟨"prototype_random_sound", .tested, "vectors_cpu.rs, with rustc 1.97.1 on x86_64 Linux: the prototype's accepted results against the exact solution by Cramer's rule",
    "on 65536 pseudo-random systems generated in Rust (rows scaled by 2^r with r in [-20, 20], nearly dependent rows 2^-k apart with k in [1, 30] in about half, b = A x in f32, tol = max|x_i| * 2^-t with t in [8, 24]), refine with the budget 8 accepted 16699, and every accepted x is within tol of the exact solution, checked separately from the acceptance test (0 accepted beyond tol). This tests the Rust code; the soundness of the model is the theorem refine_sound"⟩,
  ⟨"prototype_mutants", .tested, "check.sh: mutated copies of prototype/iterative_refinement.rs, each compiled with rustc 1.97.1 on x86_64 Linux and run through vectors_cpu.rs",
    "9 mutated copies each fail vectors_cpu.rs: the conditioning factor of the test replaced by 1, the residual rounded by truncation, no pivoting, the stagnation test relaxed to a strict increase, budget exhaustion reported as accepted, a zero second pivot accepted, a carry dropped in the exact multiplication, a borrow dropped in the exact subtraction, and the residual evaluated in binary64 instead of exactly"⟩,
  ⟨"cost_comparison", .tested, "`generate vectors` (the outcomes of refine with the budgets 8 and 1, compiled Lean) and vectors_cpu.rs (the same outcomes and the work of each run, measured on the prototype and written to cost.json, which check.sh compares with the committed one), with rustc 1.97.1 on x86_64 Linux",
    s!"outcomes per family: {tallyText "edge" (familyOf "edge")}; {tallyText "well" (familyOf "well")}; {tallyText "uniform" (familyOf "uniform")}; {tallyText "ill_4_10" (familyOf "ill_4_10")}; {tallyText "ill_11_17" (familyOf "ill_11_17")}; {tallyText "ill_18_24" (familyOf "ill_18_24")}; and, measured on the prototype only, random (the systems of prototype_random_sound): 65536 systems; budget 8: 16699 accepted, 0 budget exhausted, 43103 not converging, 296 factorization failed, 5438 invalid; budget 1: 15257 accepted, 44545 budget exhausted, 0 not converging. Work measured on the prototype (limb products of the exact 64-bit-limb integers, counted on significant limbs; the always-exact baseline computes det A and Cramer's numerators, a rational result): " ++
    "well: budget 8: 1028 inner solves, 2028 exact residuals, 105708 limb products; budget 1: 1000 inner solves, 2000 exact residuals, 104000 limb products; always exact: 1000 exact solves, 54000 limb products. " ++
    "ill_11_17: budget 8: 858 inner solves, 1358 exact residuals, 80610 limb products; budget 1: 500 inner solves, 1000 exact residuals, 56982 limb products; always exact: 500 exact solves, 27000 limb products. " ++
    "random: budget 8: 128359 inner solves, 188161 exact residuals, 10936056 limb products; budget 1: 59802 inner solves, 119604 exact residuals, 6626921 limb products; always exact: 60098 exact solves, 3202379 limb products. " ++
    "These are counts on these inputs, not times; for a 2x2 system the exact solve costs fewer limb products than the exact residuals of the refinement"⟩,
  ⟨"host_arithmetic", .assumed, "the Rust reference (Arithmetic and Logical Binary Operators; floating point expressions are not contracted to fused multiply-add), IEEE 754-2019 § 4.3.1 and § 5.4.1",
    "the host's f32 + - * / round to nearest, ties to even, without flushing subnormals, and the compiler does not fuse a multiplication and an addition; the prototype's iterates rest on these (its acceptance test does not), and the tests above check it on finitely many inputs"⟩,
  ⟨"prototype_proven", .unknown, "none: prototype/iterative_refinement.rs is written by hand, not lowered from the model",
    "no theorem is about the Rust code; it is checked only by the tests above"⟩,
  ⟨"not_covered", .unknown, "none",
    "not proven or not attempted: convergence and its rate (see convergence); systems larger than 2x2, where the exact inverse norm used by the test is not cheap and a bound such as diagonal dominance would replace it; other formats for the inner solve (binary16, bfloat16) or the residual (binary64 instead of exact); a tighter or componentwise error bound; GPU targets, where WGSL may flush subnormals to zero (WGSL § 15.7.2), which changes the iterates but not the soundness of the exact test; running time"⟩
]

/-- The target and the layer of the claims of this manifest that `Report.place` does not
place. -/
def places : String → Option (Report.Target × Report.Layer)
  | "acceptance_test_sound" | "exact_solution" | "accepted_results_sound"
  | "exact_solutions_accepted" | "outcomes_distinguished" | "termination_budget" | "escalation"
  | "negative_controls" | "convergence" => some (.shared, .model)
  | "prototype_matches_reference" | "prototype_random_sound" | "prototype_mutants"
  | "cost_comparison" | "host_arithmetic" | "prototype_proven" => some (.rust, .execution)
  | _ => none

#guard Report.allPlaced places claims

def manifest : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "iterative refinement of a 2x2 linear system with binary32 entries: a binary32 LU factorization with partial pivoting, exact integer residuals, and an exact acceptance test that bounds the error by Cramer's rule, within a budget of inner solves, with outcomes accepted, budgetExhausted, notConverging, factorizationFailed and invalid, and escalation to the exact rational solution"),
    ("claims", (← Report.placedClaimsJson 1 places claims))]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["vectors"] =>
    for (fam, inputs) in families do
      for p in inputs do IO.println (solveLine fam p)
    pure 0
  | ["manifest"] => IO.println (← IO.ofExcept manifest); pure 0
  | _ =>
    IO.eprintln "usage: generate (vectors | manifest)"
    pure 2
