import EndToEndReuse
import Evidentc

/-!
Report. Prints the manifest of the experiment; for a suite (the requests of one model for one
target), the test specification of `conformance-harness` whose contracts are the requests'
guarantees, and the source text of the artifacts that `compile` returns, or the reason a
request is refused (exit code 1).

Usage: `lake exe report (manifest | spec SUITE | source SUITE)`.

`Suite`, `spec`, `source` and `describe` repeat those of `Main.lean` of `end-to-end-request`,
an executable root that cannot be imported; they are not model-specific and are counted in the
group `glue` of `reuse.txt`.
-/

open Evidentc EndToEndRequest EndToEndReuse

def describe {t : Target} : Unsupported t → String
  | .guarantee req prov =>
    s!"unsupported: the guarantee {req.name} is not implied by the adapter's {prov.name}"
  | .frontend d => s!"unsupported: {d}"
  | .precondition d is => s!"unsupported: {d} ({is.length} issues of the adapter)"

/-- The requests of one model for one target, with the layout of the model's vectors file. -/
structure Suite where
  model : String
  fields : Nat
  inputs : List Nat
  ops : List (CompilationRequest × List Nat)

def nums (xs : List Nat) : String := " ".intercalate (xs.map toString)

def spec (s : Suite) : String :=
  "\n".intercalate ([s!"model {s.model}", s!"fields {s.fields}", s!"inputs {nums s.inputs}"] ++
    s.ops.map fun (r, fs) => s!"op {r.name} {r.guarantee.name} {nums fs}")

def source (s : Suite) : Except String String := do
  let texts ← s.ops.mapM fun (r, _) =>
    match compile r with
    | .ok a => pure a.text
    | .error u => throw s!"{r.name}: {describe u}"
  pure ("\n\n".intercalate texts)

def xorshiftRustSuite : Suite := ⟨"integer-prng", 2, [0], [(xorshiftRust, [1])]⟩

def xorshiftWgslSuite : Suite := ⟨"integer-prng", 2, [0], [(xorshiftWgsl, [1])]⟩

def crcRustSuite : Suite := ⟨"crc16", 3, [0, 1], [(crcRust, [2])]⟩

def crcWgslSuite : Suite := ⟨"crc16", 3, [0, 1], [(crcWgsl, [2])]⟩

def mutantRustSuite : Suite := ⟨"integer-prng", 2, [0], [(xorshiftMutantRust, [1])]⟩

def mutantWgslSuite : Suite := ⟨"integer-prng", 2, [0], [(xorshiftMutantWgsl, [1])]⟩

def suites : List (String × Suite) := [
  ("integer-prng.rust", xorshiftRustSuite), ("integer-prng.wgsl", xorshiftWgslSuite),
  ("crc16.rust", crcRustSuite), ("crc16.wgsl", crcWgslSuite),
  ("mutant.rust", mutantRustSuite), ("mutant.wgsl", mutantWgslSuite)]

def claims : List Claim := [
  ⟨"instances_by_composition", .proven, "EndToEndReuse.xorshiftRust_e2e, EndToEndReuse.xorshiftWgsl_e2e, EndToEndReuse.crcRust_e2e, EndToEndReuse.crcWgsl_e2e, EndToEndReuse.xorshift32Step_ok, EndToEndReuse.crc_ok, EndToEndReuse.xorshift32Step_eq_reference, EndToEndReuse.crc_eq_reference, EndToEndReuse.xorshift32StepModel.denote_eq, EndToEndReuse.crcModel.denote_eq, citing EndToEndRequest.compile_ok, EndToEndRequest.compile_sound, Crc16.stepU32_eq, Crc16.bytes_eq",
    "the requests of the xorshift32 step of integer-prng and of the CRC-16/CCITT-FALSE kernel of crc16, each written once as a Lean definition and read by model_frontend, for the Rust and WGSL targets of end-to-end-request with the guarantee exact bits, compile; their ASTs return the existing references IntegerPrng.step and Crc16.crcMagicId on every input; by the request's theorems, the frontend's denote_eq, the definition equal to IntegerPrng.step by rfl, and for crc16 the existing lemmas about the reference Crc16.stepU32_eq and Crc16.bytes_eq, with no proof about a program or an AST and no target defined here. The crc16 theorems trust Lean.ofReduceBool through those lemmas (bv_decide); the others do not"⟩,
  ⟨"mutant_agreement", .proven, "EndToEndReuse.xorshift32MutantModel.denote_eq, EndToEndReuse.xorshiftMutant_agree, EndToEndReuse.xorshift32Mutant_ne, citing EndToEndRequest.compile_agree",
    "the xorshift32 step with the last shift 6 instead of 5 compiles for Rust and WGSL, whose ASTs agree on every input, and it differs from IntegerPrng.step on 1"⟩,
  ⟨"refusals", .tested, "lake build of EndToEndReuse.Refused (Lean 4.19.0): three #guard_msgs blocks that require the stated errors; check.sh shows that the block of two-sum fails once its definition is replaced by a + b",
    "model_frontend refuses Splitmix64.mix, naming its result type BitVec 64, Splitmix64.next, naming its result type BitVec 64 × BitVec 64, and the TwoSum error term on Binary32.rne, naming the call as a term outside the fragment; no model and so no request exists for them, and nothing weaker is substituted, with Lean 4.19.0. An elaboration error is not a theorem and not a value of Unsupported, and the message text is that of this Lean version"⟩,
  ⟨"execution", .tested, "check.sh: the Rust text that compile returns, compiled by rustc and run by the conformance runner of conformance-harness (runner/harness.rs, included unchanged, with the adapters runner/rust_integer_prng.rs and runner/rust_crc16.rs), the records checked by its verify_record.py; the WGSL text validated by scripts/check-generated.sh wgsl; with rustc 1.97.1 and naga-cli 30.0.2 on x86_64 Linux",
    "on the 100064 lines of the oracle file of integer-prng (generate oracle: 64 boundary inputs and 100000 splitmix64 inputs from seed 20240601), each equal to xorshift32 computed in Python by xorshift_vectors.py (100064 lines equal), the xorshift32 step in Rust: 100064 cases, 100064 passed, verdict pass; its WGSL text validated by naga. On the 1006 lines of the vectors of crc16, accepted first by its check_vectors.py (1006 lines equal), the CRC in Rust: 1006 cases, 1006 passed, verdict pass; its WGSL text validated by naga. The contracts are those of the requests (exact-bits). The WGSL artifacts are not executed, on a GPU or in Lean. One run on these inputs, not a statement about other inputs"⟩,
  ⟨"mutant_control", .tested, "check.sh: the requests of the mutant (the xorshift32 step with the last shift 6) for Rust and WGSL, run as in the claim execution against the vectors of integer-prng, with rustc 1.97.1 and naga-cli 30.0.2 on x86_64 Linux",
    "the mutant in Rust: 100063 of 100064 cases of xorshift32_step failed, verdict fail; its WGSL text validated by naga"⟩,
  ⟨"reuse_counts", .tested, "check.sh: count.py of end-to-end-request on the declarations listed in reuse.txt, the non-comment lines of the runner adapters, the non-empty lines of xorshift_vectors.py, and the values of EndToEndRequest.Target defined in this package",
    "xorshift32 step: before 247 lines and 25 theorems in 43 declarations, after 32 lines and 4 theorems in 10 declarations. CRC-16: before 80 lines and 12 theorems in 20 declarations, after 55 lines and 4 theorems in 10 declarations, citing lemmas about the reference of 16 lines and 2 theorems in 4 declarations. Targets defined here: 0; the Rust runner adapters have 28 (xorshift32) and 30 (CRC-16) lines; the oracle and conversion script of integer-prng has 44 lines; the code repeated from the report of end-to-end-request has 19 lines. Before is what the model's experiment writes to reach Rust and WGSL, a lower bound for integer-prng whose inductive types and instances are not counted; after is what this package adds. The counts are a proxy for the work of writing them, not a measurement of it"⟩,
  ⟨"rust_semantics_faithful", .assumed, "the claim of the same name in the manifests of the experiments that use the shared lowering, for example xoshiro128-output",
    "Evidentc.Rust.U32FnDef.eval agrees with rustc on the emitted subset, and the printer prints the AST; the end-to-end theorems are about the AST"⟩,
  ⟨"wgsl_semantics_faithful", .assumed, "the claim of the same name in the manifests of the experiments that use the shared lowering, for example xoshiro128-output",
    "Evidentc.Wgsl.U32FnDef.eval agrees with WGSL on the emitted subset, and the printer prints the AST; the end-to-end theorems are about the AST"⟩,
  ⟨"not_shown", .unknown, "none",
    "not shown: execution of the WGSL artifacts, on a GPU or in Lean; requests for splitmix64 and two-sum, or for any 64-bit, binary32, several-result or looping model; integer-prng's nonzero contract and NonZeroU32 API, which a request cannot state (its guarantee is a comparator contract); whether the counts measure the work of adding a model; that four models represent the experiments"⟩
]

-- Every claim id is used once.
#guard claimsWellFormed claims []

def manifest : String :=
  Json.objectLines 0 [
    ("model", Json.str "the strict compilation request of end-to-end-request applied to existing models outside it, with the counts of what each model and target adds"),
    ("claims", claimsJson 1 claims)]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["manifest"] => IO.println manifest; pure 0
  | [cmd, name] =>
    match suites.lookup name, cmd with
    | some s, "spec" => IO.println (spec s); pure 0
    | some s, "source" =>
      match source s with
      | .ok t => IO.println t; pure 0
      | .error e => IO.eprintln e; pure 1
    | _, _ => IO.eprintln s!"unknown suite or command: {cmd} {name}"; pure 2
  | _ => IO.eprintln "usage: report (manifest | spec SUITE | source SUITE)"; pure 2
