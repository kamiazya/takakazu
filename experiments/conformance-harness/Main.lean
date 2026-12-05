import ConformanceHarness
import Evidentc

/-!
`lake exe generate manifest` prints the claims of the experiment (`Evidentc.Claim`); the tested
ones are verified by check.sh against what it observes (`tested-claims.txt`,
`scripts/tested-claims.py`).

`lake exe generate table` prints the decisions of the Lean definitions on fixed inputs, one per line,
for the Rust runner (`runner/harness.rs`, `self-test`) to compare with its own:

* `word CONTRACT A B D`: `Contract.word` on two words (hexadecimal), `D` 1 or 0;
* `obs CONTRACT WANT GOT D`: `Contract.accepts`; an observation is `fail` or `v:` followed by
  words separated by commas;
* `classify AVAILABLE SUPPORTED SELECTED CONTRACT WANT GOT OUTCOME`: `classify`, with `GOT`
  `none` for a case that was not executed;
* `verdict REQUIRED RESULTS VERDICT`: `verdict`, with operations separated by commas and results
  `op:outcome` separated by commas, `-` for an empty list.
-/

open ConformanceHarness Evidentc

def hex (w : UInt32) : String :=
  let s := (Nat.toDigits 16 w.toNat).asString
  "0x" ++ "".pushn '0' (8 - s.length) ++ s

def ConformanceHarness.Contract.name : Contract → String
  | .exactBits => "exact-bits"
  | .nanEqual => "nan-equal"
  | .ulps k => s!"ulps:{k}"
  | .declaredFailure => "declared-failure"

def ConformanceHarness.Obs.name : Obs → String
  | .failure => "fail"
  | .value ws => "v:" ++ ",".intercalate (ws.map hex)

def ConformanceHarness.Outcome.name : Outcome → String
  | .passed => "passed"
  | .failed => "failed"
  | .unsupported => "unsupported"
  | .skipped => "skipped"
  | .unavailable => "unavailable"

def ConformanceHarness.Verdict.name : Verdict → String
  | .pass => "pass"
  | .fail => "fail"
  | .incomplete => "incomplete"

def bit (b : Bool) : String := if b then "1" else "0"

def list (xs : List String) : String := if xs.isEmpty then "-" else ",".intercalate xs

def contracts : List Contract :=
  [.exactBits, .nanEqual, .ulps 0, .ulps 1, .ulps 4, .declaredFailure]

/-- The boundary patterns of the self-test of `scripts/f32_results.rs`, and pairs around zero,
the subnormals and infinity for the tolerance. -/
def wordPairs : List (UInt32 × UInt32) :=
  [(0x7fc00000, 0x7fc00000), (0x7fc00000, 0xffc00001), (0x7f800001, 0x7fc00000),
   (0x7fc00000, 0x7f800000), (0x7f800000, 0x7fc00000), (0x7fc00000, 0x00000000),
   (0x3f800000, 0xffc00000), (0x00000000, 0x80000000), (0x7f800000, 0x7f800000),
   (0x00000001, 0x00000001), (0x3f800000, 0x3f800001), (0x7f7fffff, 0x7f800000),
   (0x80000001, 0x00000001), (0x80000001, 0x00000000), (0x3f800000, 0x3f800005),
   (0x3f800004, 0x3f800000), (0xbf800000, 0x3f800000), (0xff800000, 0x7f800000),
   (0x80000000, 0x80000000), (0x00000005, 0x80000000)]

def observations : List (Obs × Obs) :=
  [(.value [1, 2], .value [1, 2]), (.value [1, 2], .value [1, 3]), (.value [1, 2], .value [1]),
   (.value [1], .value [1, 2]), (.value [], .value []), (.value [0x7fc00000], .value [0xffc00001]),
   (.value [1], .failure), (.failure, .value [1]), (.failure, .failure), (.failure, .value [])]

def classifyRows : List (Bool × Bool × Bool × Contract × Obs × Option Obs) :=
  let w := Obs.value [0x3f800000]
  let x := Obs.value [0x3f800001]
  [(false, true, true, .exactBits, w, some w), (true, false, true, .exactBits, w, some w),
   (true, true, false, .exactBits, w, some w), (true, true, true, .exactBits, w, none),
   (true, true, true, .exactBits, w, some w), (true, true, true, .exactBits, w, some x),
   (true, true, true, .ulps 1, w, some x), (true, true, true, .declaredFailure, .failure, some .failure),
   (true, true, true, .declaredFailure, .failure, some w), (false, false, false, .nanEqual, w, none)]

def verdictRows : List (List String × List Result) :=
  let r (op : String) (o : Outcome) : Result := ⟨op, o⟩
  [([], []), (["a"], []), ([], [r "a" .passed]), (["a"], [r "a" .passed]),
   (["a", "b"], [r "a" .passed]), (["a", "b"], [r "a" .passed, r "b" .passed]),
   (["a"], [r "a" .passed, r "a" .failed]), (["a"], [r "a" .passed, r "a" .skipped]),
   (["a"], [r "a" .passed, r "a" .unavailable]), (["a"], [r "a" .passed, r "b" .unsupported]),
   (["a"], [r "a" .passed, r "a" .unsupported]), (["a"], [r "a" .skipped, r "b" .failed]),
   (["a"], [r "a" .unsupported]), (["a", "b"], [r "b" .passed, r "a" .passed, r "c" .passed])]

def claims : List Claim := [
  ⟨"contract_properties", .proven, "ConformanceHarness.sameUpToNaN_refl, ConformanceHarness.sameUpToNaN_symm, ConformanceHarness.eq_of_sameUpToNaN, ConformanceHarness.sameUpToNaN_nan_value, ConformanceHarness.withinUlps_nan, ConformanceHarness.withinUlps_mono, ConformanceHarness.wordsAgree_length, ConformanceHarness.wordsAgree_mono, ConformanceHarness.accepts_value_length, ConformanceHarness.accepts_exactBits_nanEqual, ConformanceHarness.declaredFailure_rejects_value, ConformanceHarness.accepts_failure",
    "of the Lean definitions of the contracts: nan-equal is reflexive and symmetric, is bit equality where one word is not a NaN, and never equates a NaN with a value; a tolerance never accepts a NaN and grows with its bound; no contract accepts word lists of different lengths; what exact-bits accepts, nan-equal accepts; a declared failure is never met by a value, and only a declared failure accepts a failure"⟩,
  ⟨"outcomes_and_verdict", .proven, "ConformanceHarness.classify_passed, ConformanceHarness.classify_none, ConformanceHarness.verdict_pass_iff, ConformanceHarness.verdict_pass_covers, ConformanceHarness.verdict_pass_nonempty, ConformanceHarness.verdict_nil, ConformanceHarness.verdict_pass_outcomes, ConformanceHarness.verdict_skipped, ConformanceHarness.verdict_failed",
    "of the Lean definitions of classify and verdict: a case is passed only if the target was available, supported the operation, selected the case, made an observation and the contract accepted it, and a case that was not executed is never passed; the verdict is pass exactly when no case failed, some operation is required, every case passed or is unsupported for an operation that is not required, and every required operation has a passed case; so no run of zero cases passes, a passing run has no failed, skipped or unavailable case, and a failed case makes the verdict fail"⟩,
  ⟨"rust_runner_is_a_port", .assumed, "none: runner/harness.rs and verify_record.py are written by hand to follow the Lean definitions",
    "no theorem is about the Rust runner or the record verifier. What is tested is the runner's agreement with the Lean definitions on the rows of the table (runner_matches_lean)"⟩,
  ⟨"oracles_trusted", .assumed, "the check_vectors.py of experiments/two-sum (exact rational arithmetic written from IEEE 754) and of experiments/splitmix64 (written from the reference C code), reused unchanged",
    "the expected words of a specification are the Lean model's vectors, used only after the model's independent oracle accepts the same file; an error shared by the model and its oracle is not detected"⟩,
  ⟨"runner_matches_lean", .tested, "check.sh: the self-test of each Rust adapter on the output of `generate table`, with rustc 1.97.1 on x86_64 Linux",
    "the Rust runner decides each of the 204 rows of the table that the Lean definitions print (word comparisons, observations, outcomes, verdicts) alike, and rejects the table with one decision changed; it also reads back the dump lines it writes, an empty observation and a failure among them. Agreement on these rows only"⟩,
  ⟨"two_sum_rust", .tested, "check.sh: runner/rust_two_sum.rs on the emitted Rust of experiments/two-sum and its vectors, with rustc 1.97.1 on x86_64 Linux",
    "on the 20576 lines of the vectors, accepted first by check_vectors.py of two-sum (20576 lines equal): 123456 cases in six operations, 123456 passed, verdict pass. Words compared 123456, NaN on both sides 4367, mismatched 0; experiments/two-sum/vectors_cpu.rs on the same vectors and the same emitted crate counts 123456 words, 4367 NaN on both sides and 0 mismatched. One run on these inputs, not a statement about other inputs"⟩,
  ⟨"splitmix64_rust", .tested, "check.sh: runner/rust_splitmix64.rs on the emitted Rust of experiments/splitmix64 and its vectors, with rustc 1.97.1 on x86_64 Linux",
    "on the 1017 lines of the vectors, accepted first by check_vectors.py of splitmix64 (1017 lines equal): 2034 cases in two operations, 2034 passed, verdict pass, 4068 words compared, 0 mismatched; experiments/splitmix64/vectors_cpu.rs matches the same 1017 lines. One run on these inputs, not a statement about other inputs"⟩,
  ⟨"nan_bits_reproduced", .refuted, "check.sh: the two-sum adapter and experiments/two-sum/vectors_cpu.rs on the same vectors and the same emitted crate, with rustc 1.97.1 on x86_64 Linux",
    "refuted: that the adapter reproduces the count of NaN words with different bits that vectors_cpu.rs reports. The adapter observes 4089, vectors_cpu.rs 4081. The bits of a NaN result depend on code generation (scripts/f32_results.rs), and the two programs call the functions from different code; under nan-equal the difference changes no outcome. Which operations account for it was not determined"⟩,
  ⟨"negative_controls", .tested, "check.sh: verify_record.py, scripts/tested-claims.py same and the Rust adapters, with rustc 1.97.1 on x86_64 Linux",
    "a record whose vectors changed after the run, a record with one count raised, a record whose verdict pass contradicts a failed case, and a record checked against a specification with another contract are each rejected by verify_record.py for that reason, and a changed record differs from the fresh one under tested-claims.py same. Runs: every second case selected gives 61728 skipped cases and verdict incomplete; the operands of two-sum exchanged give 14691 failed cases of fast_two_sum_err and the halves of the splitmix64 state exchanged 2030 failed cases, verdict fail; the target without fma_err, an empty vectors file and an unavailable target each give verdict incomplete"⟩,
  ⟨"agreeing_mutants", .tested, "check.sh: mutants of the emitted Rust, each compiled with rustc 1.97.1 at opt-level 0 and 3 on x86_64 Linux, and the agree command of the runner",
    "FastTwoSum with z = s - b and SplitMix64 with the carry of the lower sum dropped: the two builds of each mutant agree on all of their cases (123456 and 2034), and each fails against the model (20403 and 982 failed cases). The two builds come from one compiler and are not independent targets: this shows that agreement is not an input of the verdict, not how often independent targets share a fault. A tolerance of 2^32 steps for fast_two_sum_err leaves 176 of the 20403 failures of the two-sum mutant, which is why the contract is part of the specification and checked with the record"⟩,
  ⟨"not_shown", .unknown, "none",
    "not shown: a WGSL adapter; random inputs and relations through the runner (they stay in each experiment's own check); whether the split reduces the work of adding a model or a target"⟩
]

-- Every claim id is used once.
#guard claimsWellFormed claims []

def manifest : String :=
  Json.objectLines 0 [
    ("model", Json.str "a shared conformance runner: test specifications, comparator contracts, outcomes and verdicts, with Rust adapters for two-sum and splitmix64"),
    ("claims", claimsJson 1 claims)]

def printTable : IO Unit := do
  for c in contracts do
    for (a, b) in wordPairs do
      IO.println s!"word {c.name} {hex a} {hex b} {bit (c.word a b)}"
  for c in contracts do
    for (e, g) in observations do
      IO.println s!"obs {c.name} {e.name} {g.name} {bit (c.accepts e g)}"
  for (av, su, se, c, e, g) in classifyRows do
    let gs := match g with | none => "none" | some o => o.name
    IO.println s!"classify {bit av} {bit su} {bit se} {c.name} {e.name} {gs} {(classify av su se c e g).name}"
  for (req, rs) in verdictRows do
    let results := rs.map fun r => s!"{r.op}:{r.outcome.name}"
    IO.println s!"verdict {list req} {list results} {(verdict req rs).name}"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["table"] => printTable; pure 0
  | ["manifest"] => IO.println manifest; pure 0
  | _ => IO.eprintln "usage: generate (table | manifest)"; pure 2
