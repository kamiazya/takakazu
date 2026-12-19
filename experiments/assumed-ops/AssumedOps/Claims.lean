import AssumedOps.Channel

/-!
# The claims of the experiment and its manifest

The manifest lists the claims (`Evidentc.Claim`: id, status, evidence, scope) and, as a member
of this experiment's own manifest, `assumed_operations`: for each assumed operation and target,
the operation, its arity, its reference, its domain, the stated bound, its source and the id of
the claim that assumes it.

A claim about the generated code that rests on an assumption is *derived* with evident-std's
`Evident.Verification.Assurance.derive` from its premises, so its status is computed, not written: the
channel's bound on Rust (`channel_error_bound_rust`) is `assumed` because three of its premises
are. The manifest renders a derived claim with the extra key `assumptions`, the ids it carries.

`refuses_assumed_for_proven`: the requirement check refuses `channel_error_bound_rust=proven`,
the model's choice of a proven bound where the realization calls an assumed `exp`. The check
reads what is known of the assumptions of each claim from `assumptionsOf`, which says "none"
for five proven claims only and "not known" for every other claim, the derived one included; a
claim whose assumptions are not known meets no requirement.

The texts of the tested claims are verified by `scripts/tested-claims.py` against what
`check.sh` observes and against the committed records in `records/` (`tested-claims.txt`).

This module depends on Lean core, evident-std and evidentc only.
-/

namespace AssumedOps.Claims

open Evidentc

/-- The proven, assumed, tested and unknown claims made directly. -/
def base : List Claim := [
  ⟨"conservative_extension", .proven,
    "AssumedOps.AProgram.checked_ofCore, AssumedOps.permits_ofCore, AssumedOps.AProgram.print_toRust_ofCore, AssumedOps.AProgram.print_toWgsl_ofCore",
    "a program of the f32 IR without assumed calls (AssumedOps.AProgram.ofCore of a library F32Program) passes the check exactly when the library program does, permits under every contract exactly the library program's value over every binary32 interface (none when it has none), and lowers to the library's Rust and WGSL text"⟩,
  ⟨"rust_lowering_relative", .proven,
    "AssumedOps.AProgram.toRust_results_iff, AssumedOps.AProgram.toRust_sound (reusing Evidentc.Ir.FExpr.toRust_evalF32, Evidentc.Ir.bindParams_toRust, Evidentc.Ir.execStmts_stmtsToRust, Evidentc.Ir.execLet_rel)",
    "for every checked program, every binary32 interface and every contract B, the results of the Rust AST under B (each call of an assumed operation returning any result that B permits, each call independently) are exactly the results the IR program permits under B; if B permits at most what the IR's contract C permits, every result of the Rust AST under B is permitted by the IR under C"⟩,
  ⟨"wgsl_lowering_relative", .proven,
    "AssumedOps.AProgram.toWgsl_results_iff, AssumedOps.AProgram.toWgsl_sound, AssumedOps.AProgram.toWgsl_noConstArith",
    "the same for the WGSL AST, and no +, -, *, /, sqrt or trunc of the WGSL is a const-expression"⟩,
  ⟨"program_checked", .proven,
    "AssumedOps.Channel.program_checked, AssumedOps.Channel.expNative_checked, AssumedOps.Channel.program_permits (decide and a proof by cases)",
    "the channel paper * wash * exp(0 - v * k) and exp alone pass the check; over every binary32 interface and every contract, the channel permits exactly (paper * wash) * e for each e that the contract permits for exp at y = 0.0 - v * k"⟩,
  ⟨"contract_instances", .proven,
    "AssumedOps.Bound.rustExp_sub_wgslExp, AssumedOps.Bound.poly_meets_wgslExp (from Binary32Real.exp_f32_error), AssumedOps.Bound.three_not_wgslExp, AssumedOps.Bound.three_not_rustExp; proven in kamiazya/takakazu-retained at 3c1be83050ec17cca25cb949b26e66677c30db98, path assumed-ops-bound",
    "the predicates of the stated bounds of exp over BitVec 32, against Real.exp of mathlib, on the domain D (finite x with |x| ≤ 87; outside D they permit every result and say nothing): the Rust bound (|z − e^x| ≤ 2u·e^x, z finite) permits at most what the WGSL bound (|z − e^x| ≤ 2·(3 + 2|x|)·u·e^x) permits; the library's proven exp program (Evidentc.Ir.Exp.program) returns on every x in D a result that the WGSL bound permits, so that bound has a proven realization; 3.0 is not a permitted exp(1.0) under either bound"⟩,
  ⟨"channel_bound_under_rust_contract", .proven, "AssumedOps.Bound.channel_error_rust; proven in kamiazya/takakazu-retained at 3c1be83050ec17cca25cb949b26e66677c30db98, path assumed-ops-bound",
    "for finite paper, wash in [2^-8, 1] and finite v, k ≥ 0 with v·k ≤ 16 (real product), every result that the channel permits in the IR's semantics (Binary32.rne) with exp under the Rust bound is finite and within 21·u relative of paper·wash·e^(−v·k), u = 2^-24, the inputs taken as exact; the hypotheses keep the argument of exp in D"⟩,
  ⟨"channel_bound_under_wgsl_contract", .proven, "AssumedOps.Bound.channel_error_wgsl; proven in kamiazya/takakazu-retained at 3c1be83050ec17cca25cb949b26e66677c30db98, path assumed-ops-bound",
    "on the same domain, with exp under the WGSL bound, within 89·u relative; in the IR's semantics (round-to-nearest-even arithmetic), not in a WGSL implementation's"⟩,
  ⟨"exp_polynomial_error_bound", .proven, "Binary32Real.exp_f32_error",
    "the library's exp program Evidentc.Ir.Exp.program, the proven alternative to the assumed exp: for finite |x| ≤ 87, a finite result within 6·u relative of e^x"⟩,
  ⟨"rust_exp_within_bound", .assumed,
    "none in Rust's documentation (Rust 1.97.1, f32::exp, section Unspecified precision: the precision may differ between platforms, Rust versions and calls); stated by this experiment for Rust 1.97.1 on x86_64-unknown-linux-gnu, where f32::exp calls the C library's expf (glibc); tested on one machine (rust_exp_exhaustive)",
    "Rust's f32::exp returns, for every finite f32 x with |x| ≤ 87, a finite result within 1 ULP (WGSL's ULP of e^x, at most 2^-23·e^x) of e^x, on every call; read in Lean as AssumedOps.Bound.rustExp"⟩,
  ⟨"wgsl_exp_within_bound", .assumed,
    "WGSL specification (W3C Candidate Recommendation Draft, 28 November 2026, https://www.w3.org/TR/2026/CRD-WGSL-20261128/) § 15.7.4.1, row exp (3 + 2·|x| ULP), and § 17.5.23, as cited in docs/transcendentals.md; that the implementation the generated WGSL runs on meets it is assumed of that implementation only: it does not hold in general, since one driver does not meet it (lavapipe_exp_within_wgsl_bound, refuted)",
    "the WGSL implementation on which the generated WGSL runs returns from exp(x) on f32, for every finite x with |x| ≤ 87, a finite result within 3 + 2·|x| ULP of e^x (the specification's bound). The Lean predicate AssumedOps.Bound.wgslExp is weaker than that bound: it reads a ULP as at most 2^-23·e^x, which over-approximates the specification's ULP by up to about 2 times at the bottom of a binade, so it permits results the specification excludes; lavapipe's results are within the predicate on the inputs run (lavapipe_exp_within_relative_reading)"⟩,
  ⟨"rust_f32_is_ieee_binary32", .assumed,
    "Rust reference of Rust 1.97.1 (f32 is IEEE 754 binary32)",
    "Rust's f32 +, - and * of the channel are binary32 with round-to-nearest-even (Evidentc.Binary32.rne)"⟩,
  ⟨"target_semantics_faithful", .assumed,
    "the assumptions written in Evidentc.Rust, Evidentc.Wgsl and AssumedOps.Target",
    "the Rust and WGSL AST semantics (the call of an assumed operation included: x.exp() and exp(x) return one result, which the target's contract describes) and their printers match rustc and WGSL implementations"⟩,
  ⟨"rust_output_parses", .tested,
    "check.sh, through scripts/check-generated.sh rust: rustc --edition=2021 --crate-type lib -Dwarnings (full library build) on `generate rust` and `generate rust-poly`",
    "the emitted Rust of exp_native, beer_lambert, exp_poly and beer_lambert_poly compiles without warnings"⟩,
  ⟨"wesl_output_validates", .tested,
    "check.sh, through scripts/check-generated.sh wgsl: naga --input-kind wgsl (naga-cli 30.0.2) on `generate wesl`",
    "the emitted WGSL of exp_native and beer_lambert parses and validates"⟩,
  ⟨"reference_matches_python", .tested,
    "check_vectors.py (Python, products of two f32 values exact in binary64 and rounded once to f32): the Lean vectors of `generate vectors` (y = 0.0 - v * k and pw = paper * wash of the channel) equal the Python implementation on 216 lines, 0 mismatches, a NaN equal to any NaN; a copy with one y changed by one unit in the last place is rejected",
    "the core part of the channel's Lean model (the arithmetic around the call) against an independent implementation, on 3 values of paper, 2 of wash, 6 of v and 6 of k"⟩,
  ⟨"cpu_matches_vectors", .tested,
    "vectors_cpu.rs, compiled with rustc 1.97.1 (-O -C overflow-checks=on, scripts/check-generated.sh harness) on x86_64 Linux against the emitted Rust: beer_lambert equals pw * exp_native(y) of the Lean vectors under bit equality up to NaN (scripts/f32_results.rs): 216 results compared, 42 both NaN (6 of them with different bits), 0 mismatched; on the 138 lines in the domain of the channel's theorem, 0 outside 21u, the largest error 1.2371 u against e^x in f64",
    "the compiled Rust channel computes y and pw as the Lean model does and calls the same exp as exp_native, on these inputs and this platform only"⟩,
  ⟨"rust_exp_exhaustive", .tested,
    "run-rust-sweep.sh (run by hand, not in CI), recorded in records/rust-exp.json (run of 2026-12-06): sweep_cpu.rs compiled with rustc 1.97.1 (-O) on x86_64 Linux, glibc 2.39, the binary importing expf@GLIBC_2.27; on every one of the 2237399042 f32 values x with |x| ≤ 87 (both signs), 0 outside 1 ULP, 0 outside the relative form, 0 undecided by the f64 reference; the largest error 0.5016 ULP; 170410 results not the nearest f32",
    "Rust's f32::exp through the emitted exp_native on that binary, C library and machine; it is not a guarantee for another platform, C library, Rust version or call, which Rust's documentation allows to differ"⟩,
  ⟨"rust_exp_sample", .tested,
    "check.sh: sweep_cpu.rs compiled with rustc 1.97.1 (-O -C overflow-checks=on, scripts/check-generated.sh harness) on x86_64 Linux, glibc 2.43, importing expf@GLIBC_2.27, on every 4096th magnitude of the domain with both signs: 546242 inputs, 0 outside 1 ULP, 0 undecided, the largest error 0.5012 ULP",
    "the part of rust_exp_exhaustive that CI repeats on its own machine"⟩,
  ⟨"cpu_controls", .tested,
    "check.sh on every 4096th magnitude (546242 inputs): M1 (exp_native(x) * 1.0000004) has 546242 inputs outside 1 ULP and M2 (exp_native of the next f32 above |x|) 26418; run-rust-sweep.sh on every 64th magnitude (records/rust-exp.json): M1 34959362 and M2 1687753 of 34959362 inputs",
    "the CPU checker detects realizations that violate the Rust bound (control 1)"⟩,
  ⟨"reference_within_margin", .tested,
    "check_reference.py (Python decimal, 60 significant digits): Rust's f64::exp on every 65536th magnitude of the domain with both signs, 34142 inputs, within 2^-50 relative of e^x, the largest difference 1.000 units of 2^-53; a copy with one value changed by 2^-40 relative is rejected",
    "the f64 reference of the sweeps on these inputs, which the margin of the classification assumes on all inputs"⟩,
  ⟨"lavapipe_exp_within_wgsl_bound", .refuted,
    "run-gpu.sh (run by hand, not in CI), recorded in records/gpu-exp.json (run of 2026-12-06): on Mesa lavapipe (mesa-vulkan-drivers 25.2.8-0ubuntu0.24.04.5, adapter \"llvmpipe (LLVM 20.1.2, 256 bits)\", a CPU Vulkan driver) through wgpu 30.0.2, on x86_64 Linux: of 69918722 inputs (every magnitude of the domain with the low 5 bits zero, both signs) 322, and of 16777216 pseudo-random inputs 65, are outside 3 + 2|x| ULP, all 387 confirmed with Python's decimal module; they lie in x from -0.0667962 to -0.0305637; the largest error/bound 1.1017 on the strided inputs and 1.1197 on the random ones",
    "WGSL's exp(x) on that driver meets the WGSL statement (3 + 2|x| ULP) on the domain |x| ≤ 87"⟩,
  ⟨"lavapipe_exp_within_relative_reading", .tested,
    "run-gpu.sh, records/gpu-exp.json (run of 2026-12-06), on the same driver and inputs: 0 outside the relative form (3 + 2|x|)·2^-23·e^x, 0 undecided; the largest error 64.3339 ULP",
    "WGSL's exp on that driver and those inputs is within the predicate AssumedOps.Bound.wgslExp, which reads a ULP as at most 2^-23·e^x and so permits more than the WGSL statement for e^x just above a power of two"⟩,
  ⟨"gpu_control", .tested,
    "run-gpu.sh, records/gpu-exp.json (run of 2026-12-06): the copy whose exp_native returns exp(x) * 1.00000095 has 84056967 of 86695938 inputs outside 3 + 2|x| ULP",
    "the GPU checker detects a realization that violates the WGSL bound near 0 (control 2); since the unmutated exp also has inputs outside the bound on this driver, the control shows detection, not a difference from a passing run"⟩,
  ⟨"time_measurements", .unknown,
    "run-timing.sh, run by hand on a shared machine; its record records/timing.json is one run of 31 repetitions, which CI does not repeat or compare",
    "the time of the native exp against the proven polynomial on the CPU (information only)"⟩,
  ⟨"wgsl_channel_tolerance", .unknown, "none: no tolerance is derived for WGSL's arithmetic",
    "a bound of the channel's result on a WGSL implementation, whose +, - and * may round up or down and may be reassociated"⟩,
  ⟨"other_platforms", .unknown, "none",
    "Rust's f32::exp on other targets, C libraries or Rust versions; WGSL's exp on other drivers or GPU hardware"⟩]

/-- The claims of `base` as claims of the assurance model. -/
def baseStd : List Evident.Verification.Assurance.Claim := base.map Claim.toStd

/-- The channel's bound on the Rust code: derived from the proven theorem and the assumptions
it rests on. -/
def channelRust : Evident.Verification.Assurance.Claim :=
  match Evident.Verification.Assurance.deriveFrom baseStd "channel_error_bound_rust"
    "derived (Evident.Verification.Assurance.derive) from channel_bound_under_rust_contract, rust_lowering_relative, rust_exp_within_bound, rust_f32_is_ieee_binary32 and target_semantics_faithful"
    "the compiled Rust beer_lambert returns, for finite paper, wash in [2^-8, 1] and finite v, k ≥ 0 with v·k ≤ 16, a finite result within 21·u relative of paper·wash·e^(−v·k); it rests on the assumptions rust_exp_within_bound, rust_f32_is_ieee_binary32 and target_semantics_faithful"
    ["channel_bound_under_rust_contract", "rust_lowering_relative", "rust_exp_within_bound",
      "rust_f32_is_ieee_binary32", "target_semantics_faithful"] with
  | some c => c
  | none =>
    ⟨"channel_error_bound_rust", .unknown, "a premise is missing", "", [], [], none, none⟩

/-- A derived claim as a manifest claim (its premises and assumptions are rendered separately). -/
def ofStd (c : Evident.Verification.Assurance.Claim) : Claim := ⟨c.id, c.status, c.evidence, c.scope⟩

/-- Every claim, as the requirement checker reads them. -/
def all : List Claim := base ++ [ofStd channelRust]

theorem channelRust_assumed : channelRust.status = .assumed := by decide

/-- **The refusal.** The requirement check refuses a proven bound for the channel whose `exp`
is the assumed native one: `channel_error_bound_rust` is `assumed`, which does not meet the
level `proven`. -/
theorem refuses_assumed_for_proven : Level.proven.satisfiedBy channelRust.status = false := by
  decide

/-- The claims of `base` that are confirmed to rest on no named assumption. The criterion: the
claim is `proven`, its evidence is a Lean theorem that the CI of this repository builds and
whose axioms it checks (in this experiment's own build, or in another experiment of this
repository against whose list of theorems `check.sh` verifies the name, as for
`exp_polynomial_error_bound`), and neither its evidence nor its scope states a dependence. -/
def confirmedNoAssumption : List String := [
  "conservative_extension", "rust_lowering_relative", "wgsl_lowering_relative",
  "program_checked", "exp_polynomial_error_bound"]

/-- The assumptions of each claim, as the requirement checker reads them
(`Evidentc.AssumptionTable`):

* a claim of `confirmedNoAssumption` is stated to rest on no named assumption (`some []`);
* the derived claim rests on the assumptions it carries when the entry of each of its premises
  is known, and its entry is not known otherwise. It is computed from the premises, and it is
  not known (`none`): `channel_bound_under_rust_contract` and the three assumed premises are
  not known;
* every other id is not known (`none`): the other claims of `base`, and any id that the
  experiment does not list.

"Named assumptions" are the names that a derivation carries. They do not cover a dependence
that only the evidence or the scope of a claim states, a proof at a pinned commit that the CI of
this repository does not check (`contract_instances`, `channel_bound_under_rust_contract`,
`channel_bound_under_wgsl_contract`), or a test. For such claims, and for the claims that are
`assumed`, `refuted` or `unknown`, this table does not say "none": their assumptions are not
known, and the check refuses them for every requirement that reads them. -/
def assumptionsOf : AssumptionTable := fun id =>
  let ofBase : AssumptionTable := fun id =>
    if confirmedNoAssumption.contains id then some [] else none
  if id == channelRust.id then
    if channelRust.premises.all fun p => (ofBase p).isSome then some channelRust.assumptions
    else none
  else ofBase id

#guard (unmetRequirements all "channel_error_bound_rust=proven").toOption.map (·.length) == some 1
#guard unmetRequirements all "exp_polynomial_error_bound=proven" matches .ok []
#guard claimsWellFormed base []
-- The table: the five confirmed claims are claims of `base` and are proven; every other claim
-- of `base`, the derived claim and an id that is not listed are not known.
#guard confirmedNoAssumption.all fun id =>
  base.any (fun c => c.id == id && c.status == .proven) && assumptionsOf id == some []
#guard base.all fun c => confirmedNoAssumption.contains c.id || assumptionsOf c.id == none
-- The criterion of `confirmedNoAssumption`, as far as the claim records decide it: no confirmed
-- claim has evidence that names the retained repository, whose proofs the CI of this repository
-- does not check. The marker is not vacuous: exactly the three claims of the bound layer carry
-- it. Not checked here: that each theorem an evidence names is in a build and an axiom check of
-- this repository's CI (`check.sh` verifies the names against the lists of `Axioms.lean`), and
-- that neither the evidence nor the scope states a dependence, which is a reading of the text.
#guard confirmedNoAssumption.all fun id => base.any fun c =>
  c.id == id && c.status == .proven && (c.evidence.splitOn "takakazu-retained").length == 1
#guard (base.filter fun c => (c.evidence.splitOn "takakazu-retained").length != 1).map (·.id) ==
  ["contract_instances", "channel_bound_under_rust_contract", "channel_bound_under_wgsl_contract"]
#guard assumptionsOf "channel_error_bound_rust" == none
#guard channelRust.premises.filter (fun p => assumptionsOf p == none) ==
  ["channel_bound_under_rust_contract", "rust_exp_within_bound", "rust_f32_is_ieee_binary32",
    "target_semantics_faithful"]
#guard assumptionsOf "not_a_claim" == none
-- With the table, as `generate check` reads the claims: the same two verdicts. The derived
-- claim is below the level and its assumptions are not known, also when the requirement allows
-- the three assumptions that the manifest lists for it; a tested claim is not known.
#guard (unmetRequirementsWith assumptionsOf all "channel_error_bound_rust=proven").toOption.map
  (·.map (·.startsWith ("channel_error_bound_rust: required proven, actual assumed; " ++
    "the assumptions of the claim are not known ("))) == some [true]
#guard (unmetRequirementsWith assumptionsOf all "rust_exp_exhaustive=tested").toOption.map
  (·.map (·.startsWith ("rust_exp_exhaustive: required tested, " ++
    "assumptions of the claim are not known ("))) == some [true]
-- A claim that the table does not know is refused, whatever its status.
#guard (unmetRequirementsWith assumptionsOf (all ++ [⟨"not_a_claim", .proven, "", ""⟩])
  "not_a_claim=tested").toOption.map (·.length) == some 1
#guard (unmetRequirementsWith assumptionsOf all "channel_error_bound_rust=proven").toOption.map
  (·.length) == some 1
#guard unmetRequirementsWith assumptionsOf all "exp_polynomial_error_bound=proven" matches .ok []
#guard (unmetRequirementsWith assumptionsOf all "channel_error_bound_rust=tested").toOption.map
  (·.length) == some 1
#guard (unmetRequirementsWith assumptionsOf all
  ("channel_error_bound_rust=proven/rust_exp_within_bound+rust_f32_is_ieee_binary32+" ++
    "target_semantics_faithful")).toOption.map (·.length) == some 1

/-- One assumed operation on one target, as recorded in the manifest. -/
structure AssumedRecord where
  target : String
  bound : String
  source : String
  claim : String

def assumedRecords : List AssumedRecord := [
  ⟨"rust", "|z − e^x| ≤ 1 ULP of e^x (read as 2^-23·e^x) for finite x with |x| ≤ 87; nothing outside",
    "none in Rust's documentation; stated for Rust 1.97.1 on x86_64-unknown-linux-gnu (glibc expf)",
    "rust_exp_within_bound"⟩,
  ⟨"wgsl", "|z − e^x| ≤ (3 + 2·|x|) ULP of e^x (read as (3 + 2·|x|)·2^-23·e^x) for finite x with |x| ≤ 87; nothing outside",
    "WGSL CRD 28 November 2026, § 15.7.4.1 and § 17.5.23", "wgsl_exp_within_bound"⟩]

def assumedJson (r : AssumedRecord) : String :=
  Json.inlineObject [("operation", Json.str expOp.name), ("arity", toString expOp.arity),
    ("reference", Json.str expOp.reference), ("domain", Json.str expOp.domain),
    ("target", Json.str r.target), ("bound", Json.str r.bound), ("source", Json.str r.source),
    ("status", Json.str "assumed"), ("claim", Json.str r.claim)]

/-- A derived claim with its premises and the assumptions it carries. -/
def derivedJson (c : Evident.Verification.Assurance.Claim) : String :=
  Json.inlineObject [("claim", Json.str c.id), ("status", Json.str (Status.text c.status)),
    ("evidence", Json.str c.evidence), ("scope", Json.str c.scope),
    ("premises", "[" ++ ", ".intercalate (c.premises.map Json.str) ++ "]"),
    ("assumptions", "[" ++ ", ".intercalate (c.assumptions.map Json.str) ++ "]")]

def manifest : String :=
  Json.objectLines 0 [
    ("model", Json.str "exp as an assumed operation of the f32 IR, with a stated bound per target, and one Beer–Lambert channel paper * wash * exp(0 - v * k) that calls it"),
    ("assumed_operations", Json.arrayLines 1 (assumedRecords.map assumedJson)),
    ("claims", Json.arrayLines 1 (base.map Claim.json ++ [derivedJson channelRust]))]

end AssumedOps.Claims
