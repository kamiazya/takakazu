import LsiWitness
import Evidentc

/-!
Generator of the lsi-witness experiment: the vectors (operators with the checker's verdicts),
their counts, and the manifest. Nothing is emitted as Rust or WGSL.

`vectors` prints one line for each operator:

```
case NAME N M | OP | VERDICT
```

`OP` is the operator in prefix form: `input`, `shift K A`, `scale C A`, `add A B`, `mul A B`,
`addConst L C1 .. CL A`, `square A`, `zshift K A`, `trunc L A`. `VERDICT` is `lsi L H1 .. HL`,
`notLinear additive I L X1 .. XL L Y1 .. YL`, `notLinear homogeneous C I L X1 .. XL`,
`notShiftInvariant S I L X1 .. XL`, or `unknown`. The operators are the named controls of
`LsiWitness.Examples`, then, for each length `n` in `4, 8, 16` and modulus `m` in `17, 65521`,
200 operators of depth at most 3 drawn with a fixed xorshift32 sequence: the even ones from
`input`, `shift`, `scale` and `add` only, the odd ones from every constructor.
`vectors --mutant NAME` prints the verdicts of a mutant of the checker (`LsiWitness.Mutants`).

Usage: `lake exe generate (vectors [--mutant NAME] | stats | manifest)`.
-/

open LsiWitness Evidentc

/-! ## Operators drawn at random -/

def xorshift (s : UInt32) : UInt32 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 17)
  s ^^^ (s <<< 5)

/-- A number below `b` (`b > 0`). -/
def draw (b : Nat) : StateM UInt32 Nat := do
  let s := xorshift (← get)
  set s
  pure (s.toNat % b)

/-- A scalar: `0`, `1` or `m - 1` one time in eight each, otherwise a residue. -/
def drawScalar (m : Nat) : StateM UInt32 Nat := do
  match ← draw 8 with
  | 0 => pure 0
  | 1 => pure 1
  | 2 => pure (m - 1)
  | _ => draw m

/-- A constant sequence: all equal one time in four, otherwise residues. -/
def drawConst (n m : Nat) : StateM UInt32 (List Nat) := do
  if (← draw 4) = 0 then
    let c ← draw m
    pure (List.replicate n c)
  else
    (List.range n).mapM fun _ => draw m

/-- An operator of depth at most `d`; with `full` false, of `input`, `shift`, `scale` and `add`
only. -/
def genOp (full : Bool) (n m : Nat) : Nat → StateM UInt32 Op
  | 0 => pure .input
  | d + 1 => do
    match ← draw (if full then 10 else 5) with
    | 0 => pure .input
    | 1 => do let k ← draw (2 * n); pure (.shift k (← genOp full n m d))
    | 2 => do let c ← drawScalar m; pure (.scale c (← genOp full n m d))
    | 3 | 4 => do let a ← genOp full n m d; pure (.add a (← genOp full n m d))
    | 5 => do let a ← genOp full n m d; pure (.mul a (← genOp full n m d))
    | 6 => do let c ← drawConst n m; pure (.addConst c (← genOp full n m d))
    | 7 => do pure (.square (← genOp full n m d))
    | 8 => do let k ← draw (n + 1); pure (.zshift k (← genOp full n m d))
    | _ => do let l ← draw (n + 1); pure (.trunc l (← genOp full n m d))

def lengths : List Nat := [4, 8, 16]
def moduli : List Nat := [17, 65521]
def perPair : Nat := 200
def depth : Nat := 3

/-- A case: a name, the length, the modulus and the operator. -/
structure Case where
  name : String
  n : Nat
  m : Nat
  op : Op

def randomCases : List Case :=
  lengths.flatMap fun n => moduli.flatMap fun m =>
    let seed : UInt32 := (0x2545F491 + 7919 * n + m).toUInt32
    let ops := ((List.range perPair).mapM fun i => genOp (i % 2 == 1) n m depth).run' seed
    ops.zipIdx.map fun (op, i) => ⟨s!"random-{n}-{m}-{i}", n, m, op⟩

open Op in
/-- The named operators of `LsiWitness.Examples`, in its order. -/
def controlCases : List Case := [
  ⟨"unknown-const-cancel", 4, 17, addConst [1,1,1,1] (addConst [16,16,16,16] input)⟩,
  ⟨"unknown-const-product", 4, 17, mul input (addConst [3,3,3,3] (scale 0 input))⟩,
  ⟨"unknown-zero-nonlinear", 4, 17, scale 0 (square input)⟩,
  ⟨"unknown-boundary-cancel", 4, 17,
    add (zshift 1 input) (add (shift 1 input) (scale 16 (zshift 1 input)))⟩,
  ⟨"unknown-zshift-0", 4, 17, zshift 0 input⟩,
  ⟨"unknown-trunc-4", 4, 17, trunc 4 input⟩,
  ⟨"refuted-square", 4, 17, square input⟩,
  ⟨"refuted-addconst", 4, 17, addConst [1,0,0,0] input⟩,
  ⟨"refuted-mul", 4, 17, mul input input⟩,
  ⟨"refuted-zshift-1", 4, 17, zshift 1 input⟩,
  ⟨"refuted-zshift-2", 4, 17, zshift 2 input⟩,
  ⟨"refuted-zshift-3", 4, 17, zshift 3 input⟩,
  ⟨"refuted-trunc-1", 4, 17, trunc 1 input⟩,
  ⟨"refuted-trunc-2", 4, 17, trunc 2 input⟩,
  ⟨"refuted-trunc-3", 4, 17, trunc 3 input⟩,
  ⟨"refuted-zshift-3-n8", 8, 65521, zshift 3 input⟩,
  ⟨"refuted-trunc-5-n8", 8, 65521, trunc 5 input⟩]

def allCases : List Case := controlCases ++ randomCases

/-! ## Printing -/

def listText (l : List Nat) : String := " ".intercalate ((l.length :: l).map toString)

def LsiWitness.Op.text : Op → String
  | .input => "input"
  | .shift k a => s!"shift {k} {a.text}"
  | .scale c a => s!"scale {c} {a.text}"
  | .add a b => s!"add {a.text} {b.text}"
  | .mul a b => s!"mul {a.text} {b.text}"
  | .addConst c a => s!"addConst {listText c} {a.text}"
  | .square a => s!"square {a.text}"
  | .zshift k a => s!"zshift {k} {a.text}"
  | .trunc l a => s!"trunc {l} {a.text}"

def LsiWitness.Verdict.text : Verdict → String
  | .lsi h => s!"lsi {listText h}"
  | .notLinear (.additive x y i) => s!"notLinear additive {i} {listText x} {listText y}"
  | .notLinear (.homogeneous c x i) => s!"notLinear homogeneous {c} {i} {listText x}"
  | .notShiftInvariant w => s!"notShiftInvariant {w.s} {w.i} {listText w.x}"
  | .unknown => "unknown"

def LsiWitness.Verdict.kind : Verdict → String
  | .lsi _ => "lsi"
  | .notLinear _ => "notLinear"
  | .notShiftInvariant _ => "notShiftInvariant"
  | .unknown => "unknown"

def caseLine (mu : Option Mutant) (c : Case) : String :=
  s!"case {c.name} {c.n} {c.m} | {c.op.text} | {(analyzeWith mu c.n c.m c.op).text}"

/-! ## Counts -/

structure Stats where
  cases : Nat
  random : Nat
  controls : Nat
  fragment : Nat
  fragmentLsi : Nat
  lsi : Nat
  notLinear : Nat
  notShiftInvariant : Nat
  unknown : Nat
  routeLsi : Nat

def countKind (k : String) : Nat :=
  (allCases.filter fun c => (analyze c.n c.m c.op).kind == k).length

def stats : Stats :=
  let frag := allCases.filter (·.op.basic)
  { cases := allCases.length, random := randomCases.length, controls := controlCases.length,
    fragment := frag.length,
    fragmentLsi := (frag.filter fun c => (analyze c.n c.m c.op).kind == "lsi").length,
    lsi := countKind "lsi", notLinear := countKind "notLinear",
    notShiftInvariant := countKind "notShiftInvariant", unknown := countKind "unknown",
    routeLsi := (allCases.filter fun c =>
      c.n == 8 && c.m == 65521 && (analyze c.n c.m c.op).kind == "lsi").length }

def statsLines (s : Stats) : List String := [
  s!"cases: {s.cases}", s!"random: {s.random}", s!"controls: {s.controls}",
  s!"fragment: {s.fragment}, recognized: {s.fragmentLsi}",
  s!"verdicts: lsi {s.lsi}, notLinear {s.notLinear}, notShiftInvariant {s.notShiftInvariant}, unknown {s.unknown}",
  s!"transform route (n 8, m 65521) lsi: {s.routeLsi}"]

/-! ## Manifest -/

/-- The two counts of the oracle's sampling of the unknown verdicts, observed by check.sh and
written here: they are the oracle's, not the generator's, and tested-claims.txt requires them
to be what check.sh observes. -/
def unknownRefuted : Nat := 0
def unknownOpen : Nat := 73

def claims (s : Stats) : List Claim := [
  ⟨"definitions_home_made", .assumed, "none: by construction, not a theorem. What constrains the definitions: LsiWitness.cv_linear and LsiWitness.cv_shiftInvariant (a cyclic convolution is linear and shift invariant in the sense defined here), and the Python oracle of oracle_matches_vectors, written independently",
    "Linear n m op is additivity and homogeneity of the output on the indices below n modulo m, for inputs that are any functions on the natural numbers (sums and multiples formed as natural numbers); ShiftInvariant n m op is commutation with every cyclic delay on the indices below n. That these are the usual notions for operators on the residues modulo m is not proven against an existing formal definition"⟩,
  ⟨"recognition_sound", .proven, "LsiWitness.recognition_sound, from LsiWitness.structural_sound, LsiWitness.cv_shift, LsiWitness.sum_rotate and NttConvolution.cconv_eq",
    "for every length n, modulus m, operator op and list h: if analyze n m op = lsi h, then for every input x and every index k < n, eval n m op x k = cconv n (ofList h) x k % m, with cconv the cyclic convolution of experiments/ntt-convolution: the operator is the cyclic convolution with the impulse response h modulo m. The impulse response is built from input (δ_0), shift (a cyclic delay of the response), scale and add"⟩,
  ⟨"lsi_properties", .proven, "LsiWitness.lsi_linear, LsiWitness.lsi_shiftInvariant, LsiWitness.cv_linear, LsiWitness.cv_shiftInvariant",
    "an operator that is the cyclic convolution with some h modulo m on every input is Linear and ShiftInvariant; so an operator with the verdict lsi h is both, and a positive and a negative verdict cannot both be correct for one operator"⟩,
  ⟨"refutation_sound", .proven, "LsiWitness.refutation_sound_linear, LsiWitness.refutation_sound_shift, LsiWitness.LinWitness.breaks_not_linear, LsiWitness.SiWitness.breaks_not_shiftInvariant",
    "for every n, m and operator: if analyze returns notLinear w, the witness w breaks additivity or homogeneity when the whole operator is evaluated on it, and the operator is not Linear; if it returns notShiftInvariant w, w breaks commutation with a cyclic delay, and the operator is not ShiftInvariant. The counterexamples are searched in a fixed finite set of probes (zero, the impulses, all ones, the ramp; the scalars 2 and m - 1; the delays 1 to n - 1) and returned only after the check"⟩,
  ⟨"fragment_complete", .proven, "LsiWitness.fragment_complete, LsiWitness.structural_isSome",
    "for every n, m and every operator built from input, shift, scale and add only, analyze returns lsi h for some h. Outside that fragment the checker is incomplete (incompleteness_examples)"⟩,
  ⟨"incompleteness_examples", .proven, "LsiWitness.unknown_const_cancel, LsiWitness.unknown_const_product, LsiWitness.unknown_zero_nonlinear, LsiWitness.unknown_boundary_cancel, LsiWitness.unknown_boundary_identity (the verdicts by decide +kernel)",
    "for n = 4 and m = 17, six operators that are the cyclic convolution with a given impulse response on every input (proven for every input), and so linear and shift invariant, on which analyze returns unknown: addConst [1,1,1,1] (addConst [16,16,16,16] input), the identity; mul input (addConst [3,3,3,3] (scale 0 input)), three times the input; scale 0 (square input), zero; add (zshift 1 input) (add (shift 1 input) (scale 16 (zshift 1 input))), the cyclic delay by one; zshift 0 input and trunc 4 input, the identity. The checker does not decide cancellation, constant products or boundary parameters that make an operator trivial"⟩,
  ⟨"transform_route_exact", .proven, "LsiWitness.transform_route, LsiWitness.transform_route_instance, from NttConvolution.intt_mul_ntt and NttConvolution.instance_accepts",
    "if analyze n m op = lsi h and the parameters are admissible (experiments/ntt-convolution) with winv = w^(n-1) modulo m, then for every input x and k < n the inverse transform of the pointwise product of the transforms of h and x is eval n m op x k: replacing the operator by the convolution through the transform is exact. For the length 8 and m = 65521, w = 7669, winv = 57490, ninv = 57331 the parameters are those of that experiment's instance"⟩,
  ⟨"negative_controls", .proven, "LsiWitness.refuted_nonlinear, LsiWitness.not_linear_controls, LsiWitness.refuted_boundary, LsiWitness.not_shiftInvariant_controls, LsiWitness.zshift_linear, LsiWitness.trunc_linear, LsiWitness.mutant_dropConst_wrong, LsiWitness.mutant_zshiftCyclic_wrong, LsiWitness.mutant_uncheckedWitness_wrong (decide +kernel on the concrete operators)",
    "for n = 4 and m = 17: square input, addConst [1,0,0,0] input and mul input input get notLinear with a witness and are not Linear; zshift k input for k = 1, 2, 3 and trunc l input for l = 1, 2, 3 get notShiftInvariant with a witness, as do zshift 3 input and trunc 5 input for n = 8 and m = 65521; these are not ShiftInvariant, and every zero-padded delay and truncation of the input is Linear for every n and m. Three mutants of the checker are wrong on one operator each: with the constant of addConst dropped, addConst [1,0,0,0] input is called the identity, which it is not on the zero input; with zshift taken for the cyclic shift, zshift 1 input is called the cyclic delay, which differs on δ_3 at the index 0; with the first probe returned unchecked, zshift 1 input is called nonlinear with a witness that does not break linearity, and it is linear"⟩,
  ⟨"oracle_matches_vectors", .tested, "check.sh: check_vectors.py (Python integers; its own evaluator, cyclic convolution as a double loop, and pow-based transforms with its own root, which it checks) on `generate vectors`",
    s!"on the {s.cases} operators of `generate vectors` ({s.controls} named controls, {s.random} drawn at random for the lengths 4, 8, 16 and the moduli 17, 65521, depth at most 3): verdicts lsi {s.lsi}, notLinear {s.notLinear}, notShiftInvariant {s.notShiftInvariant}, unknown {s.unknown}. Every lsi verdict equals the double-loop convolution with its h on 20 random inputs, 0 mismatches; every negative verdict's witness breaks the stated property, 0 invalid; the {s.fragment} operators of input, shift, scale and add only are all lsi; for the {s.routeLsi} lsi verdicts with n = 8 and m = 65521 the transform route equals direct evaluation, 0 mismatches. Of the unknown verdicts, sampling (20 random inputs, scalars and delays each) refuted {unknownRefuted}, a refutation outside the checker's probes, and did not refute {unknownOpen}, which proves nothing about them. The oracle reports 0 failed lines. A test of these operators and inputs, not a proof"⟩,
  ⟨"mutants_caught", .tested, "check.sh: `generate vectors --mutant NAME` for the three mutants of LsiWitness.Mutants, each through check_vectors.py",
    "each of the 3 mutated checkers (drop-const, zshift-cyclic, unchecked-witness) makes the oracle fail (exit code 1); the unmutated checker passes"⟩,
  ⟨"approximate_properties", .unknown, "none: every value here is an exact residue modulo m",
    "linearity or shift invariance up to a rounding error, of operators on floating-point numbers, is not analysed: no approximate property is claimed, and none follows from the exact ones"⟩,
  ⟨"completeness_beyond_fragment", .unknown, "none: the checker returns unknown where neither its recognition nor its probes decide",
    "which operators outside the fragment of input, shift, scale and add are linear and shift invariant is not decided; unknown is a verdict, not a refutation"⟩,
  ⟨"not_covered", .unknown, "none",
    "not attempted: other structural properties (separability, symmetry, periodicity, sparsity, low rank), multi-dimensional sequences, the linear convolution with padding as a recognized form, operators with several inputs, recognition from programs of the evidentc IR or from unrolled scalar code, generated Rust or WGSL, cost and timing, and the choice between the direct and the transform route"⟩
]

def places : String → Option (Report.Target × Report.Layer)
  | "definitions_home_made" | "recognition_sound" | "lsi_properties" | "refutation_sound"
  | "fragment_complete" | "incompleteness_examples" | "transform_route_exact"
  | "negative_controls" | "oracle_matches_vectors" | "mutants_caught"
  | "approximate_properties" | "completeness_beyond_fragment" | "not_covered" =>
    some (.shared, .model)
  | _ => none

def emptyStats : Stats := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

-- The ids do not depend on the counts, so the check needs no vectors.
#guard Report.allPlaced places (claims emptyStats)

def manifest : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "a reified language of operators on cyclic sequences of residues modulo m and a checker that recognizes the cyclic convolution with a witness (an impulse response), refutes linearity or shift invariance with a checked counterexample, or says unknown"),
    ("claims", (← Report.placedClaimsJson 1 places (claims stats)))]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["vectors"] =>
    for c in allCases do IO.println (caseLine none c)
    pure 0
  | ["vectors", "--mutant", name] =>
    match Mutant.all.find? (·.name == name) with
    | some mu =>
      for c in allCases do IO.println (caseLine (some mu) c)
      pure 0
    | none => IO.eprintln s!"unknown mutant: {name}"; pure 2
  | ["stats"] =>
    for l in statsLines stats do IO.println l
    pure 0
  | ["manifest"] => IO.println (← IO.ofExcept manifest); pure 0
  | _ =>
    IO.eprintln "usage: generate (vectors [--mutant NAME] | stats | manifest)"
    pure 2
