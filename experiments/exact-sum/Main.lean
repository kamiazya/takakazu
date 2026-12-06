import ExactSum
import Evidentc

/-!
Generator of the test vectors and of the manifest of the exact-sum experiment.

`vectors` prints one line per list of inputs: the inputs, the ten words and the flags of the
bounded accumulator of the list (`ExactSum.Bounded.ofList`), and its final rounding
(`ExactSum.Bounded.round`), all computed by compiled Lean. It fails unless the rounding equals
the policy `ExactSum.reproSum` on every list (which `ExactSum.Bounded.round_ofList` proves for
at most `2^42` inputs). The hand-written Rust and WGSL prototypes are compared with these lines
by `vectors_cpu.rs` and by the GPU run; they are not generated from the model.

Usage: `lake exe generate (vectors | manifest)`.
-/

open ExactSum Evidentc

/-- Eight hexadecimal digits. -/
def hex8 (n : Nat) : String :=
  let s := String.mk (Nat.toDigits 16 n)
  "".pushn '0' (8 - s.length) ++ s

/-- The flags as one word: bit 0 a NaN, bit 1 `+∞`, bit 2 `-∞`, bit 3 an input, bit 4 an
input that is not `-0`. -/
def flagWord (b : Bounded) : Nat :=
  (if b.hasNaN then 1 else 0) + (if b.posInf then 2 else 0) + (if b.negInf then 4 else 0) +
    (if b.seen then 8 else 0) + (if b.nonNegZero then 16 else 0)

/-- SplitMix64 on natural numbers below `2^64`: the next state and the output. -/
def splitmix64 (s : Nat) : Nat × Nat :=
  let s := (s + 0x9E3779B97F4A7C15) % 2 ^ 64
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9 % 2 ^ 64
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB % 2 ^ 64
  (s, z ^^^ (z >>> 31))

/-- `n` draws from a SplitMix64 sequence, and the state after them. -/
def draws (n s : Nat) : List Nat × Nat :=
  (List.range n).foldl (fun (acc, s) _ => let (s, r) := splitmix64 s; (acc ++ [r], s)) ([], s)

/-- A finite value with this sign, a biased exponent in `[lo, lo + span)` and a fraction from
the draw `r`. -/
def finiteOf (r lo span : Nat) : BitVec 32 :=
  let sign := r / 2 ^ 63
  let e := lo + (r / 2 ^ 23) % span
  BitVec.ofNat 32 (sign * 2 ^ 31 + (min e 254) * 2 ^ 23 + r % 2 ^ 23)

/-- `xs` in the order of the keys `ks`. -/
def shuffle (xs : List (BitVec 32)) (ks : List Nat) : List (BitVec 32) :=
  ((xs.zip ks).mergeSort (fun a b => a.2 ≤ b.2)).map (·.1)

def f (n : Nat) : BitVec 32 := BitVec.ofNat 32 n

/-- Edge cases of the policy and of the rounding. -/
def edgeLists : List (List (BitVec 32)) := [
  [], [f 0x80000000], [f 0x80000000, f 0x80000000], [f 0], [f 0, f 0x80000000],
  [f 0x80000000, f 0x3F800000, f 0xBF800000], [f 0x3F800000, f 0xBF800000],
  [f 0x7FC00000], [f 0x3F800000, f 0x7FC00000], [f 0xFFC00001], [f 0x7F800001, f 0xFF800000],
  [f 0x7F800000], [f 0xFF800000], [f 0x7F800000, f 0xFF800000], [f 0x7F800000, f 0x7F800000],
  [f 0xFF800000, f 0x3F800000, f 0x7F7FFFFF], [f 0x7F800000, f 0x7FC00000],
  [f 0x7F7FFFFF, f 0x7F7FFFFF], [f 0xFF7FFFFF, f 0xFF7FFFFF],
  [f 0x7F7FFFFF, f 0x7F7FFFFF, f 0xFF7FFFFF], [f 0x7F7FFFFF, f 0xFF7FFFFF, f 0x7F7FFFFF],
  [f 0x7F7FFFFF, f 0x73000000], [f 0x7F7FFFFF, f 0x72FFFFFF], [f 0xFF7FFFFF, f 0xF3000000],
  [f 0x4B800000, f 0x3F800000], [f 0x4B800000, f 0x3F800000, f 0x3F800000],
  [f 0x3F800000, f 0x3F800000, f 0x4B800000], [f 0x4B800001, f 0x3F800000],
  [f 0x4B800000, f 0x3F800000, f 0x34000000],
  [f 1, f 1], [f 0x007FFFFF, f 1], [f 1, f 0x80000001], [f 0x80000001, f 0x80000001],
  [f 0x00800000, f 0x80000001], [f 0x71800000, f 0x3F800000, f 0xF1800000],
  [f 0x71800000, f 0xF1800000, f 0x3F800000], [f 0x7F7FFFFF, f 1, f 0xFF7FFFFF],
  List.replicate 1000 (f 0x3DCCCCCD), List.replicate 4097 (f 0x7F7FFFFF) ++ List.replicate 4097 (f 0xFF7FFFFF) ++ [f 1]]

/-- `count` lists of random bit patterns (NaN and infinities included), of length below 33. -/
def bitLists (count seed : Nat) : List (List (BitVec 32)) :=
  ((List.range count).foldl (fun (acc, s) _ =>
    let (s, r) := splitmix64 s
    let (rs, s) := draws (r % 33) s
    (acc ++ [rs.map (fun r => f (r % 2 ^ 32))], s)) ([], seed)).1

/-- `count` lists of random finite values of any exponent, of length 1 to 64. -/
def finiteLists (count seed : Nat) : List (List (BitVec 32)) :=
  ((List.range count).foldl (fun (acc, s) _ =>
    let (s, r) := splitmix64 s
    let (rs, s) := draws (r % 64 + 1) s
    (acc ++ [rs.map (fun r => finiteOf r 0 255)], s)) ([], seed)).1

/-- `count` lists built to cancel: up to `size` large values (biased exponent 150 to 254),
their negations, and one to three small values (biased exponent 0 to 149), shuffled. Only the
small values remain in the exact sum. -/
def cancelLists (count size seed : Nat) : List (List (BitVec 32)) :=
  ((List.range count).foldl (fun (acc, s) _ =>
    let (s, r) := splitmix64 s
    let (big, s) := draws (r % size + 1) s
    let (small, s) := draws (r / 2 ^ 32 % 3 + 1) s
    let bigs := big.map (fun r => finiteOf r 150 105)
    let xs := bigs ++ bigs.map Binary32.neg ++ small.map (fun r => finiteOf r 0 150)
    let (ks, s) := draws xs.length s
    (acc ++ [shuffle xs ks], s)) ([], seed)).1

/-- Every list of the vectors. -/
def lists : List (List (BitVec 32)) :=
  edgeLists ++ bitLists 400 0x45584143 ++ finiteLists 400 0x53554D31 ++
    cancelLists 400 32 0x43414E43 ++ cancelLists 4 2048 0x4C4F4E47

/-- One vector line, `n x1 .. xn = w0 .. w9 flags result` (`n` decimal, the rest hexadecimal), or an error when the
rounding of the bounded accumulator differs from the policy. -/
def vectorLine (xs : List (BitVec 32)) : Except String String :=
  let b := Bounded.ofList xs
  let r := b.round
  let ins := String.join (xs.map (" " ++ hex8 ·.toNat))
  if r != reproSum xs then .error s!"the bounded accumulator differs from the policy on{ins}"
  else .ok (s!"{xs.length}{ins} = " ++ " ".intercalate (b.words.map hex8) ++
    s!" {hex8 (flagWord b)} {hex8 r.toNat}")

/-- The number of input lists, and of inputs over all lists. -/
def listCount : Nat := lists.length
def inputCount : Nat := (lists.map List.length).sum

-- Evidence names below must exist; the build fails if a theorem is renamed or removed.
example := @Acc.add_assoc
example := @Acc.add_comm
example := @Acc.zero_add
example := @Acc.ofList_append
example := @Acc.ofList_perm
example := @Acc.ofList_flatten
example := @Acc.round_ofList
example := @Tree.reduce_perm
example := @reproSum_perm
example := @reproSum_pair
example := @isNegZero_iff
example := @roundBits_eq
example := @val_addWords
example := @addWords_toWords
example := @Bounded.ofAcc_add
example := @encode_eq_ofInt
example := @decode_eq_toInt
example := @Bounded.ofList_eq
example := @Bounded.ofList_perm
example := @units_lt
example := @capacity
example := @Bounded.round_ofList
example := @Tree.reduceBounded_perm
example := @overflow_beyond_capacity
example := @ties_order_dependent
example := @cancellation_order_dependent
example := @overflow_order_dependent

/-- The claims `cpu_gpu_agreement_rust` and `cpu_gpu_agreement_wesl`: one run compares the WGSL
prototype on the GPU with the vectors and the Rust prototype on the CPU, so the claim of each target
has the same text. -/
def cpuGpuAgreement (id : String) : Claim :=
  ⟨id, .tested, "experiments/gpu-conformance/run-exact-sum.sh (run by hand, not in CI), recorded in experiments/gpu-conformance/records/exact-sum.json (run of 2026-12-03): the WGSL prototype's two passes (64 invocations per workgroup, strided accumulation, a tree merge in workgroup memory, then one invocation merging the workgroups and rounding) on Mesa lavapipe (mesa-vulkan-drivers 25.2.8-0ubuntu0.24.04.5, adapter \"llvmpipe (LLVM 20.1.2, 256 bits)\", a CPU Vulkan driver) through wgpu 30.0.2, against the vectors and the Rust prototype compiled by rustc 1.97.1 (release profile) on x86_64 Linux; negative controls with the carry between words dropped in merge and with ties rounded away from zero each fail",
    "bitwise, all 12 result words: the 1243 lists of the vectors, each with chunks of 1 input per workgroup, 64 inputs per workgroup and one workgroup (3729 dispatches), and 384 pseudo-random lists of up to 65536 inputs, each with chunks of 64 and 1000 (768 dispatches, 26230826 inputs), gave 0 mismatched dispatches. Says nothing about other inputs, drivers or GPU hardware"⟩

def claims : List Claim := [
  ⟨"policy_defined", .proven, "ExactSum.reproSum (definition), ExactSum.reproSum_pair, ExactSum.isNegZero_iff",
    "the sum of a list of binary32 bit patterns is defined as one function of the inputs: the quiet NaN 0x7FC00000 if an input is a NaN or both +inf and -inf occur; otherwise +inf or -inf if one of them occurs; otherwise the exact sum S of the inputs in units of 2^-149, rounded once by Evidentc.Binary32.ofRat (the shared library's round-to-nearest-even, +inf or -inf on overflow); an exact zero sum is -0 when there is an input and every input is 0x80000000, else +0 (the empty sum is +0). On two inputs the policy is Evidentc.Binary32.add on every pair of bit patterns. The rounding is proven against that model of roundTiesToEven, which the shared library tests against the host's floating point and does not prove against the real numbers"⟩,
  ⟨"accumulator_monoid", .proven, "ExactSum.Acc.add_assoc, ExactSum.Acc.add_comm, ExactSum.Acc.zero_add, ExactSum.Acc.ofList_append, ExactSum.Acc.ofList_flatten",
    "the accumulator (the exact sum as an integer, and five flags) has an associative and commutative addition with the empty accumulator as identity; the accumulator of a concatenation, or of a list cut into any chunks, is the sum of the accumulators of the parts"⟩,
  ⟨"permutation_invariance", .proven, "ExactSum.Acc.ofList_perm, ExactSum.reproSum_perm, ExactSum.Bounded.ofList_perm",
    "the accumulator, the bounded accumulator (for any number of inputs) and the policy are the same for every permutation of the inputs"⟩,
  ⟨"partition_invariance", .proven, "ExactSum.Tree.reduce_perm, ExactSum.Tree.reduceBounded_perm",
    "every reduction tree whose leaves are chunks holding, in any order and split in any way, a permutation of the inputs, each leaf accumulated on its own and each node adding the accumulators of its subtrees, gives the accumulator of the list, unbounded or in words; rounded once it gives the policy (for the words, for at most 2^42 inputs). This is the model of a thread, workgroup and grid reduction; the scheduling, memory and barriers of a GPU are not modelled"⟩,
  ⟨"final_rounding", .proven, "ExactSum.Acc.round_ofList, ExactSum.roundBits_eq, ExactSum.Bounded.round_ofList",
    "rounding the accumulator once gives the policy, whose finite nonzero case is Evidentc.Binary32.ofRat of the exact sum; the rounding from bits (significand p >> s, round bit s - 1, sticky bit below it, ties to even, overflow at the infinity's bits) is Evidentc.Binary32.roundMag p 1 for every natural number p"⟩,
  ⟨"word_carry_chain", .proven, "ExactSum.val_addWords, ExactSum.addWords_toWords, ExactSum.Bounded.ofAcc_add, ExactSum.Bounded.ofList_eq, ExactSum.encode_eq_ofInt, ExactSum.decode_eq_toInt",
    "adding two lists of n 32-bit words least significant first, with a carry into each next word and the last carry dropped, is adding their values modulo 2^(32 n); so the bounded accumulator of a list (ten words, two's complement modulo 2^320) is the image of the exact accumulator for any number of inputs; the encoding of an integer is Lean core's BitVec.ofInt 320, and ten words read in two's complement are BitVec.toInt of their value as a BitVec 320"⟩,
  ⟨"capacity", .proven, "ExactSum.units_lt, ExactSum.capacity, ExactSum.Bounded.round_ofList, ExactSum.overflow_beyond_capacity",
    "a finite binary32 value has fewer than 2^277 units of 2^-149; for at most 2^42 inputs (a sufficient bound, not the largest: no list of up to about 2^42 + 2^18 inputs leaves the range, which is not proven here) the ten words read as a 320-bit two's complement integer are the exact sum, and the bounded accumulator rounds to the policy. A bound is needed: 2^43 copies of 0x7F7FFFFF wrap the words and round to -inf where the policy is +inf; between 2^42 and 2^43 nothing is proven either way. The words of one input, and the words modulo 2^320, are defined from the integer value of the input; the shifts by which code places a significand in the words are not modelled"⟩,
  ⟨"ordinary_sum_order_dependent", .proven, "ExactSum.ties_order_dependent, ExactSum.cancellation_order_dependent, ExactSum.overflow_order_dependent (decide +kernel)",
    "the sequential binary32 sum with round-to-nearest-even (Evidentc.Binary32.add, left to right) gives different bits for a list and a permutation of it: 2^24 + 1 + 1 (ties), 2^100 + 1 - 2^100 (cancellation), max + max - max (overflow); the policy gives the exact sum rounded once on both orders"⟩,
  ⟨"reference_matches_policy", .tested, "`generate vectors` (compiled Lean): ExactSum.Bounded.round of ExactSum.Bounded.ofList against ExactSum.reproSum",
    s!"the rounding of the bounded accumulator equals the policy on the {listCount} input lists of the vectors ({inputCount} inputs; a check of the compiled evaluation, which ExactSum.Bounded.round_ofList covers for every list of at most 2^42 inputs)"⟩,
  ⟨"reference_matches_python", .tested, "check_vectors.py: a Python implementation of the policy (exact rationals, rounded once to nearest even) and of the 320-bit words with integers, sharing no code with the Lean model, against `generate vectors`",
    s!"the words, flags and results of the vectors equal the Python implementation on {listCount} input lists"⟩,
  ⟨"prototype_matches_reference", .tested, "prototype/exact_sum.rs (hand-written, not generated) through vectors_cpu.rs, with rustc 1.97.1 on x86_64 Linux",
    s!"the Rust accumulator gives the words, flags and result of the vectors on the {listCount} input lists in each of 6 orders and partitions (in order, reversed, a pseudo-random permutation, and chunks of 1, 7 and 64 inputs, each accumulated on its own and merged pairwise as a tree)"⟩,
  ⟨"prototype_rounding_matches_hardware", .tested, "vectors_cpu.rs, with rustc 1.97.1 on x86_64 Linux: the Rust prototype against the host's f32 addition and the host's conversion of an f64 sum to f32",
    "the prototype's result agrees with the host's f32 sum a + b on 4194304 pseudo-random pairs of bit patterns under bit equality up to NaN (scripts/f32_results.rs: the same bits, the sign of zero included, on results that are not NaN, and a NaN for a NaN whatever its bits; 0 mismatched): 33120 results were NaN on both sides, 33120 of them with different bits, so plain bit equality does not hold on these pairs; and it has the bits of the host's conversion to f32 of the f64 sum on 1048576 pseudo-random lists of 1 to 16 finite values whose biased exponents lie in a window of 25, whose f64 sum is therefore exact (0 mismatched; 0 results were NaN on both sides). Says nothing about other inputs or hosts"⟩,
  ⟨"ordinary_sum_comparison", .tested, "vectors_cpu.rs, with rustc 1.97.1 on x86_64 Linux: ordinary f32 sums in 4 orders (in order, reversed, pairwise halves, chunks of 64 summed in order) and the Rust prototype in 4 orders and partitions (in order, reversed, chunks of 1 and of 64 merged pairwise) on pseudo-random lists",
    "on 4096 lists of 1 to 1024 finite values of any exponent, the 4 ordinary sums are not all equal on 2510 lists and the ordinary sum in order differs from the exact sum on 1995; on 4096 lists of up to 512 values, their negations and 1 to 3 small values, shuffled, the figures are 4089 and 4092; the accumulator gives the same words and bits in its 4 orders and partitions on every list (0 lists differ)"⟩,
  ⟨"wesl_output_validates", .tested, "check.sh: naga --input-kind wgsl (naga-cli 30.0.2) on prototype/exact_sum.wesl (hand-written, not generated)",
    "the WGSL prototype parses and validates as a WGSL module with the naga version used"⟩,
  cpuGpuAgreement "cpu_gpu_agreement_rust",
  cpuGpuAgreement "cpu_gpu_agreement_wesl",
  ⟨"gpu_values_other_platforms", .unknown, "none",
    "the values the WGSL prototype computes on other drivers or on GPU hardware, its speed, and its behaviour with more than 2^32 inputs are not tested"⟩,
  ⟨"prototypes_proven_rust", .unknown, "none: prototype/exact_sum.rs is written by hand, not lowered from the model",
    "no theorem is about the Rust code; it is checked only by the tests above. In particular the shifts that place a significand in the words, the borrow chain of a negative input, the two's complement negation, the leading-bit search and the extraction of the round and sticky bits are tested, not proven"⟩,
  ⟨"prototypes_proven_wesl", .unknown, "none: prototype/exact_sum.wesl is written by hand, not lowered from the model",
    "no theorem is about the WGSL code; it is checked only by the tests above. In particular the shifts that place a significand in the words, the borrow chain of a negative input, the two's complement negation, the leading-bit search and the extraction of the round and sticky bits are tested, not proven"⟩,
  ⟨"test_oracles", .assumed, "Rust reference (Arithmetic and Logical Binary Operators; Numeric cast: casting from f64 to f32 produces the closest possible f32, rounding to nearest, ties to even) and IEEE 754-2019 § 5.4.1",
    "the host's f32 + and the conversion of f64 to f32 by `as`, used as oracles by vectors_cpu.rs, are IEEE 754 binary32 operations with roundTiesToEven (a NaN result of + is any NaN, its sign and payload unspecified; Evidentc.Binary32, section NaN results), and f32::to_bits and f32::from_bits keep every bit pattern except possibly the payload of a NaN"⟩,
  ⟨"other_formats", .unknown, "none",
    "binary16, binary64, other rounding directions, flushing subnormals to zero, dot products and other reductions are not defined here"⟩
]

/-- The target and the layer of the claims of this manifest that `Report.place` does not
place. -/
def places : String → Option (Report.Target × Report.Layer)
  | "policy_defined" | "accumulator_monoid" | "permutation_invariance" | "partition_invariance"
  | "final_rounding" | "word_carry_chain" | "capacity" | "ordinary_sum_order_dependent"
  | "reference_matches_policy" | "other_formats" => some (.shared, .model)
  | "prototype_matches_reference" | "prototype_rounding_matches_hardware"
  | "ordinary_sum_comparison" | "test_oracles" | "cpu_gpu_agreement_rust"
  | "prototypes_proven_rust" => some (.rust, .execution)
  | "cpu_gpu_agreement_wesl" | "prototypes_proven_wesl" => some (.wesl, .execution)
  | _ => none

#guard Report.allPlaced places claims

def manifest : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "the sum of binary32 values as one function of the inputs: an exact accumulator in units of 2^-149 (ten 32-bit words and five flags), whose addition is associative and commutative, rounded once to nearest even, with a fixed policy for NaN, infinities and the sign of zero"),
    ("claims", (← Report.placedClaimsJson 1 places claims))]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["vectors"] =>
    for xs in lists do
      match vectorLine xs with
      | .ok s => IO.println s
      | .error e => IO.eprintln e; return 1
    pure 0
  | ["manifest"] => IO.println (← IO.ofExcept manifest); pure 0
  | _ =>
    IO.eprintln "usage: generate (vectors | manifest)"
    pure 2
