import ReferenceRealization.Compare
import Evidentc

/-!
Generator. `compare` runs the binary32 program of experiments/exp-f32 (its value in the IR's
semantics, `Evidentc.Ir.Exp.value Binary32.rne`) on the stated sample and compares every result
with the reference enclosure of `e^x` (`ReferenceRealization.enclose`), exactly; it prints one
line per input of the boundary and pseudo-random sets and a summary, and exits with 1 if any
result is outside the proven bound of exp-f32 or cannot be decided. `--perturb X D` adds `D` to
the bit pattern of the result for the input with bits `X` (a negative control); `--sweep`
adds every input of the binade `[1, 2)`, measured by parallel tasks and added to the summary in
the order of the inputs; it exits with 2 unless the summary received exactly the inputs of the
binade. `edge X` prints, for the input `X`, which
displacements of the result away from `e^x` the comparison confirms and refutes. `manifest` lists the claims; `check SPEC` checks
requirements against them.

The generator imports no proof (so it compiles no mathlib code); `Axioms.lean` imports the
proofs and fails if a theorem that a claim names is missing.

Usage: `lake exe generate (compare [--perturb X D] [--sweep] | edge X | manifest | check SPEC)`.
-/

open ReferenceRealization Evidentc

/-- The running summary of a comparison. -/
structure Summary where
  count : Nat := 0
  within : Nat := 0
  outside : Nat := 0
  undecided : Nat := 0
  unmeasured : Nat := 0
  relUp : Q := Q.zero
  relLow : Q := Q.zero
  ulpUp : Q := Q.zero
  ulpLow : Q := Q.zero
  argmax : Nat := 0
  /-- Where the result with the largest error lies: `above` or `below` the enclosure, or
  `inside` it. -/
  argmaxSide : String := "inside"
  resolution : Nat := 200

/-- Where the result lies against `e^x`: `above` if `z > hi`, `below` if `z < lo`, `inside` if
`z` lies in the enclosure (`measureWith_brackets`: the signed error is between `signedLow` and
`signedUp`). -/
def side (m : Measure) : String :=
  if Q.zero.lt m.signedLow then "above" else if m.signedUp.lt Q.zero then "below" else "inside"

def Summary.add (s : Summary) (m : Measure) : Summary :=
  let better := s.relUp.lt m.relUp
  { s with
    count := s.count + 1
    within := s.within + (if m.within then 1 else 0)
    outside := s.outside + (if m.outside then 1 else 0)
    undecided := s.undecided + (if !m.within && !m.outside then 1 else 0)
    relUp := Q.max s.relUp m.relUp
    relLow := Q.max s.relLow m.relLow
    ulpUp := Q.max s.ulpUp m.ulpUp
    ulpLow := Q.max s.ulpLow m.ulpLow
    argmax := if better then m.x.toNat else s.argmax
    argmaxSide := if better then side m else s.argmaxSide
    resolution := Nat.min s.resolution (resolutionBits m.widthUlp) }

def hex (n : Nat) : String :=
  let d := Nat.toDigits 16 n
  "0x" ++ String.mk (List.replicate (8 - d.length) '0' ++ d)

/-- The measure of the program's result for the input `x` against the reference, the result
moved by `perturb` if it names `x`; none if the program has no result or `measureWith` none. -/
def measureOne (perturb : Option (Nat × Int)) (x : BitVec 32) : Option Measure :=
  let z? := (kernel x).map fun z => match perturb with
    | some (px, d) => if px = x.toNat then BitVec.ofInt 32 (z.toNat + d) else z
    | none => z
  z? >>= fun z => measureWith x z

/-- Add the outcome of one input to the summary. -/
def Summary.addResult (s : Summary) : Option Measure → Summary
  | none => { s with count := s.count + 1, unmeasured := s.unmeasured + 1 }
  | some m => s.add m

/-- Compare the program with the reference on the input `x`, printing its line. -/
def runOne (perturb : Option (Nat × Int)) (s : Summary) (x : BitVec 32) : IO Summary := do
  let m? := measureOne perturb x
  match m? with
  | none => IO.println s!"{hex x.toNat} none"
  | some m =>
    IO.println s!"{hex x.toNat} {hex m.z.toNat} {m.signedLow.decimal 9 false} {m.signedUp.decimal 9 true}"
  pure (s.addResult m?)

/-- The outcomes of the `len` consecutive bit patterns from `start`, in order. -/
def measureRange (perturb : Option (Nat × Int)) (start len : Nat) : Array (Option Measure) :=
  (Array.range len).map fun i => measureOne perturb (BitVec.ofNat 32 (start + i))

/-- The sweep measures its inputs in tasks of `sweepChunk` consecutive inputs, `sweepWindow`
tasks at a time. Neither number changes a result: the summary adds the outcomes one by one in
the order of the inputs, whatever the tasks. They bound the outcomes held in memory. -/
def sweepChunk : Nat := 1024
def sweepWindow : Nat := 64

/-- The summary `s` with every input of the binade `[1, 2)` added, and the number of inputs
added. The measures (`measureOne`, a pure function of the input) are computed by parallel tasks
on the threads of the Lean runtime; this thread adds them to the summary with
`Summary.addResult`, one input at a time in increasing order of the bit patterns, and counts
them. -/
def sweepBinade (perturb : Option (Nat × Int)) (s : Summary) : Summary × Nat := Id.run do
  let mut s := s
  let mut swept := 0
  for w in [0:binadeSize:sweepChunk * sweepWindow] do
    let stop := Nat.min binadeSize (w + sweepChunk * sweepWindow)
    let mut tasks : Array (Task (Array (Option Measure))) := #[]
    for c in [w:stop:sweepChunk] do
      tasks := tasks.push (Task.spawn fun _ =>
        measureRange perturb (binadeStart + c) (Nat.min sweepChunk (stop - c)))
    for t in tasks do
      for m? in t.get do
        s := s.addResult m?
        swept := swept + 1
  pure (s, swept)

def compare (perturb : Option (Nat × Int)) (sweep : Bool) : IO UInt32 := do
  let b := boundaryInputs
  let r := randomInputs randomCount seed
  let mut s : Summary := {}
  for x in b ++ r do
    s ← runOne perturb s x
  let mut swept := 0
  if sweep then
    (s, swept) := sweepBinade perturb s
    -- The summary line states the number of inputs that the summary received from the sweep,
    -- which must be the size of the binade.
    if swept != binadeSize then
      IO.eprintln s!"the sweep added {swept} inputs, not the {binadeSize} of the binade [1, 2)"
      return 2
  IO.println s!"# inputs: {b.length} boundary, {r.length} pseudo-random, {swept} of the binade [1, 2)"
  IO.println s!"# measured: {s.count - s.unmeasured} of {s.count}"
  IO.println s!"# proven bound 6u: {s.within} confirmed, {s.outside} refuted, {s.undecided} undecided"
  IO.println s!"# relative error: largest between {s.relLow.decimal 6 false} u and {s.relUp.decimal 6 true} u, at x = {hex s.argmax} ({s.argmaxSide} e^x)"
  IO.println s!"# error in ulps of the result: largest between {s.ulpLow.decimal 6 false} and {s.ulpUp.decimal 6 true}"
  IO.println s!"# enclosure width: below 2^-{s.resolution} ulp of the result on every input"
  pure (if s.unmeasured = 0 && s.outside = 0 && s.undecided = 0 then 0 else 1)

/-- The negative control at the edge of the bound: the result for the input `x` moved by
`d = 0, …, 16` units in the last place away from `e^x`, each compared with the reference.
Prints `# x z side` and one line `d bits within outside` per displacement; exits with 1 if the
result lies inside the enclosure (no direction is away from `e^x`) or is not measured. -/
def edge (x : BitVec 32) : IO UInt32 := do
  match kernel x >>= fun z => (measureWith x z).map (z, ·) with
  | none => IO.eprintln "no measure"; pure 1
  | some (z, m) =>
    let sd := side m
    IO.println s!"# {hex x.toNat} {hex z.toNat} {sd}"
    if sd == "inside" then return 1
    let step : Int := if sd == "above" then 1 else -1
    let mut bad := false
    for d in List.range 17 do
      let zd := BitVec.ofInt 32 (z.toNat + step * d)
      match measureWith x zd with
      | none => bad := true
      | some md => IO.println s!"{d} {zd.toNat} {md.within} {md.outside}"
    pure (if bad then 1 else 0)

-- Evidence names below must exist; the build fails if a definition is renamed or removed.
-- (The theorems are in modules that depend on mathlib; Axioms.lean names them.)
example := @Evidentc.Ir.Exp.program_eval
example := @ReferenceRealization.enclose
example := @ReferenceRealization.decode
example := @ReferenceRealization.measureWith

def claims : List Claim := [
  ⟨"reference_enclosure_sound", .proven, "ReferenceRealization.enclose_sound, ReferenceRealization.expEnclose_sound, ReferenceRealization.squares_sound, ReferenceRealization.taylor_spec, ReferenceRealization.remainder_spec; from Real.exp_bound and Real.exp_add of mathlib",
    "for every dyadic number x, every finite binary32 value among them, every enclosure (lo, hi) that ReferenceRealization.enclose returns satisfies lo ≤ e^x ≤ hi, against Real.exp of mathlib; the same for expEnclose with any number of squarings, terms and bits. Says nothing about the width of an enclosure, or about whether enclose returns one"⟩,
  ⟨"reference_reading", .proven, "ReferenceRealization.decode_finite, ReferenceRealization.decode_val",
    "for every binary32 bit pattern x, ReferenceRealization.decode (written from IEEE 754 § 3.4, without evidentc) has a value exactly when Evidentc.Binary32.isFinite x, and that value is Evidentc.Binary32.signedUnits x · 2^-149, the reading of the program's semantics: the reference and the program read inputs and results alike"⟩,
  ⟨"reference_independent", .tested, "check.sh: the import lines of ReferenceRealization/Enclosure.lean and ReferenceRealization/Compare.lean, and a search of the evaluator's code outside comments for Float, Float32, toFloat, ofScientific and decimal literals",
    "ReferenceRealization/Enclosure.lean, the evaluator, imports none (Lean core only) and has no floating-point type, operation or literal outside comments: it uses no floating-point arithmetic, no part of evidentc (the IR, the program, its literals or polynomial, Evidentc.Binary32's rounding or reading) and no constant such as ln 2, only exact integer and rational arithmetic rounded outward. Only ReferenceRealization/Compare.lean imports both the evaluator and the program (Evidentc.Ir.Exp)"⟩,
  ⟨"negative_controls", .proven, "ReferenceRealization.noRemainder_not_sound, ReferenceRealization.noRemainder_bits (decide +kernel)",
    "the enclosure with the remainder bound of the series replaced by 0, with 4 terms and no squaring, misses e^1: its upper end is below the lower end of the sound enclosure with 20 terms, decided by the kernel"⟩,
  ⟨"comparison_sound", .proven, "ReferenceRealization.measureWith_within_sound, ReferenceRealization.measureWith_outside_sound, ReferenceRealization.measureWith_brackets, from ReferenceRealization.enclose_sound and ReferenceRealization.decode_val",
    "for every input x and result z on which ReferenceRealization.measureWith returns a measure m, with x and z read as signedUnits · 2^-149 and u = 2^-24: if m confirms the bound (within), |z − e^x| ≤ 6·u·e^x; if m refutes it (outside), 6·u·e^x < |z − e^x|; and each bracket of m contains what it brackets: the relative error in units of u between relLow and relUp, the error in units of ulpOf z between ulpLow and ulpUp, and the signed error in units of ulpOf z between signedLow and signedUp. It says nothing about the aggregation of the measures over a sample (largest values, argmax, counts) or the decimal printing, which are not proven, nor that ulpOf z is the unit in the last place of z (a definition)"⟩,
  ⟨"sampled_agreement", .tested, "`generate compare`, run by check.sh (compiled Lean on the machine that runs it): the program's value Evidentc.Ir.Exp.value Binary32.rne x (Evidentc.Ir.Exp.program_eval) against ReferenceRealization.enclose, compared exactly",
    s!"on the 2533 boundary inputs and 100000 pseudo-random inputs (xorshift32, seed {hex seed.toNat}), all with |x| ≤ 87, every result was measured and within the proven bound |z − e^x| ≤ 6·u·e^x of experiments/exp-f32 (102533 confirmed, 0 refuted, 0 undecided); the largest relative error was between 1.604745·u and 1.604746·u (at x = 0xc187db5a), and the largest error between 1.134726 and 1.134727 ulp of the result; every enclosure was narrower than 2^-85 ulp of the result. Observed on this sample only: a gap of more than 4.39·u to the proven 6·u, which is not a smaller bound"⟩,
  ⟨"sampled_sweep", .tested, "`generate compare --sweep`, run by check.sh --exhaustive (on pushes to main and manual runs; compiled Lean on the machine that runs it)",
    "with every one of the 8388608 inputs of the binade [1, 2) added to the sample, 8491141 inputs: every result was measured and within the proven bound (8491141 confirmed, 0 refuted, 0 undecided); the largest relative error was between 1.604745·u and 1.604746·u (at x = 0xc187db5a), and the largest error between 1.134726 and 1.134727 ulp of the result; every enclosure was narrower than 2^-85 ulp of the result. The largest error is at a pseudo-random input, outside the binade"⟩,
  ⟨"perturbation_detected", .tested, "check.sh: `generate compare --perturb X D` against `generate compare`, and `generate edge X` against Python's decimal module",
    "the result for x = 1.0 moved up by one unit in the last place changes the comparison at that input only, to a signed error bracket disjoint from the unperturbed one and moved by one ulp within 1 %; the result at the input with the largest relative error moved 12 units in the last place farther from e^x is refuted by the bound (1 refuted, all other inputs confirmed, exit code 1); at that input, the result moved by d = 0, …, 16 units away from e^x is confirmed below some D ≥ 1 and refuted from D on, and the comparison agrees on each d with |z − e^x| ≤ 6·u·e^x computed independently in Python with e^x to 60 digits"⟩,
  ⟨"universal_bound", .unknown, "none here: the universal bound is the claim bounded_numeric_error of experiments/exp-f32, the theorem Binary32Real.exp_f32_error of experiments/binary32-real, whose proof does not use this reference",
    "no claim of this experiment covers an input outside its sample: sampled agreement is not a bound on every input"⟩,
  ⟨"shared_dependencies", .assumed, "mathlib v4.19.0 (Real.exp, Real.exp_bound), used both by ReferenceRealization.enclose_sound and by Binary32Real.exp_f32_error; the Lean 4.19.0 compiler, its big integers and its task runtime, which run `generate compare`",
    "the reference and the universal bound of exp-f32 share mathlib's Real.exp and its Taylor remainder bound Real.exp_bound, so an error in those would affect both; the comparison is computed by compiled Lean, not by the kernel, so its results trust the compiler and its arithmetic on big integers, and those of the sweep also the runtime's parallel tasks, which compute the measures that one thread then adds to the summary in the order of the inputs; each measure is proven (comparison_sound), but the summary over a sample (the largest values, where they occur, the counts; Summary.add and Summary.addResult in Main.lean) and the decimal printing (Q.decimal, rounded outward by construction) are not proven; the sample inputs near (n + 1/2)·ln 2 and n·ln 2 are chosen with a 40-digit decimal of ln 2, which no claim depends on"⟩,
  ⟨"no_runtime_dependency", .tested, "check.sh: a search of crates/ and experiments/exp-f32 for the names of this experiment and its package",
    "the production kernel is unchanged and does not use the reference: no file under crates/ or experiments/exp-f32 names it; the reference runs only in check.sh, offline"⟩,
  ⟨"compiled_code", .unknown, "none here: experiments/exp-f32 proves that its Rust and WGSL ASTs return the program's value and tests the compiled Rust against it",
    "the comparison is with the program's value in compiled Lean, not with the compiled Rust or a GPU"⟩
]

def manifest : String :=
  Json.objectLines 0 [
    ("model", Json.str "certified enclosures of e^x by exact arithmetic, as a reference for the binary32 program of experiments/exp-f32"),
    ("claims", claimsJson 1 claims)]

def main (args : List String) : IO UInt32 := do
  match args with
  | "compare" :: rest =>
    let sweep := rest.contains "--sweep"
    let rest := rest.filter (· != "--sweep")
    match rest with
    | [] => compare none sweep
    | ["--perturb", x, d] =>
      match x.toNat?, d.toInt? with
      | some x, some d => compare (some (x, d)) sweep
      | _, _ => IO.eprintln "--perturb X D: X a decimal bit pattern, D an integer"; pure 2
    | _ => IO.eprintln "usage: generate compare [--perturb X D] [--sweep]"; pure 2
  | ["edge", x] =>
    match x.toNat? with
    | some x => edge (BitVec.ofNat 32 x)
    | none => IO.eprintln "edge X: X a decimal bit pattern"; pure 2
  | ["manifest"] => IO.println manifest; pure 0
  | ["check", spec] => runCheck claims spec
  | _ =>
    IO.eprintln "usage: generate (compare [--perturb X D] [--sweep] | edge X | manifest | check SPEC)"
    pure 2
