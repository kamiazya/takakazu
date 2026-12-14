import RealizationRelations
import Evidentc

/-!
Generator. This package emits no Rust and no WESL: its subject is the theorems of
`RealizationRelations`. `examples` prints values of the two rounding models of this package
(`RealizationRelations.rne`, `RealizationRelations.truncTo`) and of two of them in sequence,
which check.sh compares with Python; `manifest` lists the claims, among them the four links of
`RealizationRelations.links` and the end-to-end claim derived from them, with the statuses
that the Lean definitions have; `check SPEC` is the requirement checker.

Usage: `lake exe generate (examples | manifest | check SPEC)`.
-/

open RealizationRelations Evidentc

/-- The exponents and the numbers of the examples. -/
def exampleExps : List Nat := [1, 2, 3, 4, 5]
def exampleNumbers : List Nat := List.range 257

/-- The lines of `examples`: `rne K N = V`, `trunc K N = V`, and for `J < K`
`rne_rne J K N = V` (first to a multiple of `2^J`) and `trunc_trunc J K N = V`. -/
def exampleLines : List String :=
  (exampleExps.flatMap fun k => exampleNumbers.flatMap fun n =>
    [s!"rne {k} {n} = {rne k n}", s!"trunc {k} {n} = {truncTo k n}"]) ++
  (exampleExps.flatMap fun j => (exampleExps.filter (j < ·)).flatMap fun k =>
    exampleNumbers.flatMap fun n =>
      [s!"rne_rne {j} {k} {n} = {rne k (rne j n)}",
       s!"trunc_trunc {j} {k} {n} = {truncTo k (truncTo j n)}"])

-- Evidence names below must exist; the build fails if a theorem is renamed or removed.
example := @Realization.Preserves₂.comp
example := @Realization.Preserves₂.mono
example := @Realization.comm_of_leftUnique
example := @Realization.converts_ofReading_iff
example := @Realization.Converts.preserves
example := @mod32_add
example := @mod32_mul
example := @mod32_sub
example := @mod32_many
example := @natBelow_add
example := @natBelow_add_wraps
example := @natBelow_add_needs_valid
example := @natBelow_partial
example := @bits32_xor
example := @bits32_and
example := @add_not_symmDiff
example := @f32_partial_many
example := @one_word_four_readings
example := @bitcast_not_converts
example := @zeroExtend_converts
example := @mod64_add
example := @nat64_add
example := @pairWord_add
example := @pairMod64_add
example := @pairNat64_add
example := @pairNat64_add_wraps
example := @pairNat64_add_needs_valid
example := @pairAdd_comm
example := @approx_zero
example := @isRounded_iff
example := @IsRounded.comp
example := @u32_f32_int_rounded
example := @approx_step
example := @approx_two_steps
example := @rne_multiple
example := @rne_nearest
example := @rne_tie_even
example := @rne_rounded
example := @double_rounding
example := @rne_rne_ne
example := @double_rounding_error
example := @rne_rne_rounded
example := @trunc_trunc
example := @IsChecked.comp
example := @uChecked_isChecked
example := @through_narrower_isChecked
example := @checked_through_narrower
example := @mod32_total
example := @natInt_add
example := @u32Int_add
example := @u32Int_add_wraps
example := @u32Int_add_needs_valid
example := @doubleRne_rounded
example := @double_lipschitz
example := @double_rne_step
example := @double_rne_attained
example := @double_rne_two_steps
example := @program_add
example := @program_realizes
example := @rust_ast_realizes
example := @wgsl_ast_realizes
example := @endToEnd_status
example := @endToEnd_tested
example := @chain_proven_iff
example := @endToEnd_not_proven
example := @Conversions.bitcast_not_value
example := @Conversions.zeroExtend_exact
example := @Conversions.ofU32_rounded
example := @Conversions.truncScaled_rounded
example := @Evidentc.Ir.U64.add_append
example := @OverflowPolicy.u32WrappingAdd_eval
example := @OverflowPolicy.rust_eval
example := @OverflowPolicy.wgsl_eval
example := @OverflowPolicy.programs_checked
example := @Evidentc.Ir.Program.toRust?_eval
example := @Evidentc.Ir.Program.toWgsl?_eval
example := @Evident.Verification.Assurance.combineStatus_le
example := @Evident.Verification.Assurance.le_combineStatus

/-- A claim of the assurance model as a manifest claim. -/
def ofStd (c : Evident.Verification.Assurance.Claim) : Claim := ⟨c.id, c.status, c.evidence, c.scope⟩

def theoremClaims : List Claim := [
  ⟨"one_machine_type_several_domains", .proven,
    "RealizationRelations.mod32_add, RealizationRelations.mod32_mul, RealizationRelations.mod32_sub, RealizationRelations.natBelow_add, RealizationRelations.bits32_xor, RealizationRelations.bits32_and, RealizationRelations.f32_partial_many, RealizationRelations.one_word_four_readings",
    "one definition (RealizationRelations.Realization: a relation between a representation and a domain) is instantiated four times on BitVec 32: as integers modulo 2^32 (+, * and - of words preserve those of Int, with no condition), as natural numbers below a bound b ≤ 2^32 (+ preserved where the sum is below b), as sets of bit positions below 32 (xor and and of words are the symmetric difference and the intersection), and as binary32 values in units of 2^-149 (the reading Evidentc.Binary32.signedUnits on finite patterns; no operation of binary32 is shown to preserve anything here). The word 0xFFFFFFFF stands for -1, for 4294967295, for the set of all 32 positions and for no binary32 value"⟩,
  ⟨"relation_not_function", .proven,
    "RealizationRelations.mod32_many, RealizationRelations.mod32_total, RealizationRelations.natBelow_partial, RealizationRelations.f32_partial_many",
    "neither direction of the interpretation is a total function in every instance. From words to domain values: under mod32 every word stands for an integer and the word 0 for both 0 and 2^32 (many values); with the bound 10 the word 10 stands for no natural number, and the NaN 0x7FC00000 for no binary32 value (no value). From domain values to words: +0 and -0 both stand for the binary32 value 0. Single instances are functions in one direction: mod32 is a total function from integers to words. One example about order: 0xFFFFFFFF stands for -1, which is below 0, while the unsigned comparison of the words says otherwise. NaN payloads are not given a domain value"⟩,
  ⟨"one_domain_two_representations", .proven,
    "RealizationRelations.mod64_add, RealizationRelations.pairWord_add (from Evidentc.Ir.U64.add_append), RealizationRelations.pairMod64_add, RealizationRelations.pairAdd_comm (from RealizationRelations.Realization.comm_of_leftUnique)",
    "the integers modulo 2^64 are realized by BitVec 64 and by a pair of u32 words (upper half first); + of BitVec 64 and the pair sum with a carry both preserve + of Int with no condition. The commutativity of the pair sum follows from that of Int, because an integer has one representative. Only + is shown for the pair, and only commutativity is carried back"⟩,
  ⟨"wrong_readings_rejected", .proven,
    "RealizationRelations.bitcast_not_converts (from Conversions.bitcast_not_value), RealizationRelations.zeroExtend_converts (from Conversions.zeroExtend_exact), RealizationRelations.Realization.converts_ofReading_iff, RealizationRelations.add_not_symmDiff",
    "negative controls: the bitcast from u32 to binary32 is not a value-keeping conversion between the u32 reading and the binary32 reading (word 1), while zero extension between natural number readings is one; between total readings, value-keeping is Conversions.IsExact. + of words (1 + 1 = 2) does not preserve the symmetric difference of sets (1 xor 1 = 0)"⟩,
  ⟨"exact_realizations_compose", .proven,
    "RealizationRelations.Realization.Preserves₂.comp, RealizationRelations.Realization.Preserves₂.mono, used for RealizationRelations.pairMod64_add, RealizationRelations.pairNat64_add (with RealizationRelations.nat64_add) and RealizationRelations.u32Int_add (with RealizationRelations.natInt_add); RealizationRelations.Realization.Converts.preserves",
    "for binary operations: if impl preserves opM on validM under a realization of M by R, and opM preserves opD on validD under a realization of D by M, then impl preserves opD under the composite relation, on the arguments where validD holds and every pair of intermediate values that stand for them is in validM. The theorem has no other hypothesis. Three chains use it: pair of u32 to BitVec 64 to integers modulo 2^64 (no condition), and to natural numbers (sum below 2^64, a condition of the outer link; the inner link, shared by both, has none), and u32 to natural numbers to integers (sum below 2^32, a condition of the inner link carried back). A value-keeping conversion that commutes with the operations carries preservation to the other representation. Operations of other arities, and predicates such as an order, are not treated"⟩,
  ⟨"validity_condition_needed", .proven,
    "RealizationRelations.natBelow_add_wraps, RealizationRelations.natBelow_add_needs_valid, RealizationRelations.pairNat64_add_wraps, RealizationRelations.pairNat64_add_needs_valid, RealizationRelations.u32Int_add_wraps, RealizationRelations.u32Int_add_needs_valid",
    "negative controls: without its domain of validity the natural number reading is not preserved. 0xFFFFFFFF + 1 = 0 as words, which stands for 0 and not for 2^32; (0xFFFFFFFF, 0xFFFFFFFF) + (0, 1) = (0, 0) as pairs, which stands for 0 and not for 2^64; and in the chain through the natural numbers to the integers, the word 0 stands for the integer 0 and not for 4294967296, so the inner condition cannot be dropped"⟩,
  ⟨"rounded_obligations_compose", .proven,
    "RealizationRelations.isRounded_iff, RealizationRelations.approx_zero, RealizationRelations.IsRounded.comp, RealizationRelations.u32_f32_int_rounded (from Conversions.ofU32_rounded and Conversions.truncScaled_rounded), RealizationRelations.approx_step, RealizationRelations.approx_two_steps, RealizationRelations.double_lipschitz, RealizationRelations.doubleRne_rounded, RealizationRelations.double_rne_step, RealizationRelations.double_rne_attained, RealizationRelations.double_rne_two_steps",
    "values are integers in a unit fixed per statement. Two rounded conversions (Conversions.IsRounded) in sequence are rounded on the first domain and the second domain at the converted value, within the sum of the two errors; the instance u32 to binary32 to integer keeps the condition that the binary32 value is finite as a hypothesis, which is not discharged here. For a unary operation with a Lipschitz constant L, an implementation within err applied to a value within e gives a value within L * e + err, and two operations in sequence within L2 * (L1 * e + err1) + err2. One instance: doubling a natural number and rounding to a multiple of 2^k (RealizationRelations.doubleRne, a model of this package) gives 2 * e + 2^k / 2, attained at k = 2 where 3 stands for 2 within 1 and the result 8 is 4 away from 4; twice, 2 * (2 * e + 2^k / 2) + 2^k / 2, not shown to be attained, as the bound of the conversions is not. No bound of a binary32 operation is derived; operations of two arguments are not treated"⟩,
  ⟨"double_rounding", .proven,
    "RealizationRelations.rne_multiple, RealizationRelations.rne_nearest, RealizationRelations.rne_tie_even, RealizationRelations.rne_rounded, RealizationRelations.double_rounding, RealizationRelations.rne_rne_ne, RealizationRelations.double_rounding_error, RealizationRelations.rne_rne_rounded, RealizationRelations.trunc_trunc",
    "RealizationRelations.rne k rounds a natural number to a multiple of 2^k that no other multiple is closer than, a tie to the multiple with an even quotient, within half a step. 5 rounded to a multiple of 4 and then of 8 is 0, and rounded to a multiple of 8 directly is 8: the error of the composite is 5, above the half step 4 and within the composed bound 6. Truncation to a multiple of 2^j and then of 2^k, j ≤ k, equals truncation to a multiple of 2^k. That rounding to nearest fails to compose for other pairs of steps, or why, is not proven: one counterexample. A model of this package on natural numbers, not the rounding of a binary format"⟩,
  ⟨"checked_obligations_compose", .proven,
    "RealizationRelations.IsChecked.comp, RealizationRelations.uChecked_isChecked, RealizationRelations.through_narrower_isChecked, RealizationRelations.checked_through_narrower",
    "two checked conversions (Conversions.IsChecked) in sequence are the checked form of the composite on the first domain and the second domain at the converted value, so checked conversions are closed under composition. That domain can be smaller than the domain of a direct conversion: a natural number to 16 bits through 8 bits rejects 256, which the direct checked conversion accepts"⟩,
  ⟨"status_of_a_chain", .proven,
    "RealizationRelations.endToEnd_status, RealizationRelations.endToEnd_tested, RealizationRelations.chain_proven_iff, RealizationRelations.endToEnd_not_proven (from Evident.Verification.Assurance.combineStatus_le and Evident.Verification.Assurance.le_combineStatus)",
    "a statement about the records RealizationRelations.links in the assurance model of evident-std, not about any target: the claim derived from the four links is assumed and carries the assumption link_target_ast_to_tool; with that link tested it is tested; and a claim derived from premises is proven exactly when every premise is"⟩]

/-- The number of example lines, for the tested claim. -/
def exampleCount : Nat := exampleLines.length

def otherClaims (provenCount : Nat) : List Claim := [
  ⟨"rounding_models_match_python", .tested,
    "check_examples.py against `generate examples`: Python's round on fractions.Fraction (ties to even) and integer floor division",
    s!"RealizationRelations.rne, RealizationRelations.truncTo and two of each in sequence, evaluated by compiled Lean, equal the Python values on {exampleCount} example lines, 0 mismatches: the exponents 1 to 5 and the numbers 0 to 256. Not a statement about other arguments"⟩,
  ⟨"proven_claims_name_no_tool", .tested,
    "check_tool_names.py on this manifest: a search for the words rustc, naga, cargo, wgpu, GPU, driver and compiler in the claims of status proven; a copy with one such word added to a proven claim must be reported",
    s!"none of the {provenCount} claims of status proven in this manifest names a tool or its behaviour in its evidence or scope. A search for words, not a review of meaning"⟩,
  ⟨"other_experiments_links", .unknown, "none",
    "whether the manifests of other experiments state the four links with these statuses was not examined here; this package states them for one function only"⟩,
  ⟨"double_rounding_between_formats", .unknown, "none",
    "a double rounding between two binary floating-point formats (for example a value rounded to binary64 and then to binary32) is not exhibited; the counterexample is on natural numbers rounded to multiples of powers of two"⟩,
  ⟨"not_covered", .unknown, "none",
    "not proven or not attempted: a record that bundles all operations and laws of a domain (preservation is stated per operation, and is vacuous for a relation that relates nothing); operations with other than two arguments in the exact case and other than one in the approximate case; preservation of predicates and of an order; transfer of laws other than commutativity; binary32 arithmetic as a realization of real or rational arithmetic; error terms that are not integers in a common unit (relative errors, ulps); realizations whose representation is a program state or a buffer; target types and APIs, which are left to planned separate experiments (docs/type-realization-plan.md)"⟩]

def claims : List Claim :=
  let proven := theoremClaims ++ (links.map ofStd) ++ [ofStd endToEnd]
  proven ++ otherClaims (proven.filter (·.status == .proven)).length

-- Every claim id is used once.
#guard claimsWellFormed claims []
-- The fourth link and the end-to-end claim are not proven.
#guard (claims.filter (·.status == .assumed)).map (·.id) ==
  ["link_target_ast_to_tool", "target_execution_realizes_domain"]

def manifest : String :=
  Json.objectLines 0 [
    ("model", Json.str "realizations: a mathematical domain, an executable representation and an interpretation relation between them; exact realizations of integers modulo 2^32 and 2^64, natural numbers below a bound and bit sets by u32 words and pairs of them, and their composition; rounded and checked conversions with explicit domain conditions and error terms, and a double rounding counterexample; and the chain of evidence from a domain to a target AST, with the link to tool behaviour kept as an assumption. No Rust and no WESL is emitted"),
    ("claims", claimsJson 1 claims)]

def usage : String := "usage: generate (examples | manifest | check SPEC)"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["examples"] =>
    for l in exampleLines do IO.println l
    pure 0
  | ["manifest"] => IO.println manifest; pure 0
  | ["check", spec] => runCheck claims spec
  | _ => IO.eprintln usage; pure 2
