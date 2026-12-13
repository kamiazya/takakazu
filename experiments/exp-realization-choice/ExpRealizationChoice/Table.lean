import ExpRealizationChoice.Choice

/-!
# The table of the channel's realizations, the claims, and the outcomes

* `table`: the four rows of section 2.3 of the pre-registration. On Rust, `native` (the channel
  with the assumed call, bound `21·u` under `rust_exp_within_bound`) and `polynomial` (the channel
  with the library's `exp` program inlined, bound `25·u`, proven up to the baseline); on WGSL,
  both without a bound, since no bound of the generated WGSL is derived.
* `claims`: the claims of assumed-ops (`AssumedOps.Claims.baseStd`) and this experiment's.
* H9: the outcomes of the requests of the pre-registration, by `decide`.
* H6 for this table: `table_wellFormed`, `provenOnlySafe`.
* The Lean halves of the negative controls: the mutants of `Mode` each violate the property
  that the real selector has, on a stated request; a table whose WGSL row rests on the refuted
  claim that lavapipe meets the WGSL bound refuses every request on WGSL.

This module depends on Lean core, evident-std, evidentc and the core of assumed-ops only.
-/

namespace ExpRealizationChoice

open Evidentc Evidentc.Ir Evidentc.Assumed AssumedOps

/-- The channel with the call of the target's `exp`. -/
def nativeProgram : AProgram := Channel.program

/-- The channel with the library's `exp` program inlined: a program without assumed calls. -/
def polyProgram : AProgram := AProgram.ofCore Channel.polyProgram

def rustNative : Candidate :=
  ⟨.rust, "native", nativeProgram, .libraryBacked, some 21,
    ["channel_bound_under_rust_contract", "rust_lowering_relative", "rust_exp_within_bound",
      "rust_f32_is_ieee_binary32", "target_semantics_faithful"]⟩

def rustPoly : Candidate :=
  ⟨.rust, "polynomial", polyProgram, .emulated, some 25,
    ["channel_bound_polynomial", "rust_lowering_relative", "rust_f32_is_ieee_binary32",
      "target_semantics_faithful"]⟩

def wgslNative : Candidate :=
  ⟨.wgsl, "native", nativeProgram, .native, none,
    ["wgsl_channel_tolerance", "wgsl_exp_within_bound", "target_semantics_faithful"]⟩

def wgslPoly : Candidate :=
  ⟨.wgsl, "polynomial", polyProgram, .emulated, none,
    ["wgsl_polynomial_tolerance", "target_semantics_faithful"]⟩

def table : List Candidate := [rustNative, rustPoly, wgslNative, wgslPoly]

/-- This experiment's proven claims that the rows' bounds rest on. -/
def ownProven : List Claim := [
  ⟨"polynomial_inlining", .proven,
    "ExpRealizationChoice.poly_iff_permits, ExpRealizationChoice.polyProgram_eq, ExpRealizationChoice.polyProgram_evalWith",
    "over every binary32 interface and every argument list, the channel with the library's exp program inlined (AssumedOps.Channel.polyProgram) returns z exactly when the channel with the assumed call (AssumedOps.Channel.program) permits z under the contract whose exp at x is exactly Evidentc.Ir.Exp.value at x"⟩,
  ⟨"channel_bound_polynomial", .proven,
    "ExpRealizationChoice.Bound.poly_channel_error (from Binary32Real.exp_f32_error, AssumedOps.Bound.channel_error with cm = 6, and ExpRealizationChoice.poly_iff_permits)",
    "for finite paper, wash in [2^-8, 1] and finite v, k ≥ 0 with v·k ≤ 16 (real product), the channel with the library's exp program inlined has a value in the IR's semantics (Binary32.rne), and it is finite and within 25·u relative of paper·wash·e^(−v·k), u = 2^-24"⟩,
  ⟨"wgsl_polynomial_tolerance", .unknown,
    "none: no tolerance is derived for WGSL's arithmetic (experiments/exp-f32 derives one for exp alone by hand, gpu_tolerance_from_wgsl, unknown)",
    "a bound of the channel with the inlined exp program on a WGSL implementation, whose +, - and * may round up or down and may be reassociated"⟩]

/-- The claims the rows' premises are looked up in. -/
def claims : List SClaim := AssumedOps.Claims.baseStd ++ ownProven.map Claim.toStd

/-! ## H9: the outcomes -/

def req (t : Target) (n : Nat) (tr : Trust) : Request := ⟨t, .requirement n tr⟩

/-- The refusal of a selection, if it is one. -/
def refusal : Except Refusal Choice → Option Refusal
  | .error ds => some ds
  | .ok _ => none

/-- The name of the row a request chooses, or none if it is refused. -/
def chosen (m : Mode) (tbl : List Candidate) (r : Request) : Option String :=
  (selectWith m tbl claims r).toOption.map (·.cand.name)

theorem cost_native : rustNative.cost = 5 := by decide
theorem cost_poly : rustPoly.cost = 30 := by decide

theorem rustNative_assumptions :
    (rustNative.derived claims).map (·.assumptions) =
      some ["rust_exp_within_bound", "rust_f32_is_ieee_binary32", "target_semantics_faithful"] := by
  decide

theorem rustPoly_assumptions :
    (rustPoly.derived claims).map (·.assumptions) =
      some ["rust_f32_is_ieee_binary32", "target_semantics_faithful"] := by
  decide

theorem rust30_assumed : chosen .real table (req .rust 30 .assumedAllowed) = some "native" := by
  decide
theorem rust30_proven : chosen .real table (req .rust 30 .provenOnly) = some "polynomial" := by
  decide
theorem rust22_assumed : chosen .real table (req .rust 22 .assumedAllowed) = some "native" := by
  decide

theorem rust22_proven :
    refusal (select table claims (req .rust 22 .provenOnly)) =
      some [("native", [.assumptionNotGranted "rust_exp_within_bound"]),
        ("polynomial", [.boundTooLoose 22 25])] := by
  decide

theorem rust20_assumed :
    refusal (select table claims (req .rust 20 .assumedAllowed)) =
      some [("native", [.boundTooLoose 20 21]), ("polynomial", [.boundTooLoose 20 25])] := by
  decide

theorem rust20_proven :
    refusal (select table claims (req .rust 20 .provenOnly)) =
      some [("native", [.boundTooLoose 20 21, .assumptionNotGranted "rust_exp_within_bound"]),
        ("polynomial", [.boundTooLoose 20 25])] := by
  decide

/-- On WGSL every requirement is refused: no row has a bound. -/
theorem wgsl_filter : table.filter (·.target == .wgsl) = [wgslNative, wgslPoly] := by decide

/-- On WGSL every requirement is refused, for every bound and trust level: no row has a bound,
and each row's diagnostics say so. -/
theorem wgsl_refused (n : Nat) (tr : Trust) :
    ∃ ds, select table claims (req .wgsl n tr) = .error ds ∧
      ds.map (·.1) = ["native", "polynomial"] ∧ ∀ e ∈ ds, Diagnostic.noBound ∈ e.2 := by
  have hall : ∀ c ∈ table, c.target = .wgsl → c.admissible claims n tr = false := by
    intro c hc ht
    simp only [table, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp_all [Candidate.admissible, Candidate.boundOk, rustNative, rustPoly, wgslNative, wgslPoly]
  refine ⟨_, select_error_iff.2 ⟨hall, rfl⟩, ?_, ?_⟩
  · rw [wgsl_filter]; rfl
  · rw [wgsl_filter]
    intro e he
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp [Candidate.diagnose, wgslNative, wgslPoly]

/-- The diagnostics on WGSL for one bound, with each trust level. -/
theorem wgsl_diagnostics :
    refusal (select table claims (req .wgsl 100 .assumedAllowed)) =
      some [("native", [.noBound, .weakStatus .unknown ["wgsl_channel_tolerance"]]),
        ("polynomial", [.noBound, .weakStatus .unknown ["wgsl_polynomial_tolerance"]])] ∧
    refusal (select table claims (req .wgsl 100 .provenOnly)) =
      some [("native", [.noBound, .weakStatus .unknown ["wgsl_channel_tolerance"],
          .assumptionNotGranted "wgsl_exp_within_bound"]),
        ("polynomial", [.noBound, .weakStatus .unknown ["wgsl_polynomial_tolerance"]])] := by
  decide

theorem byName_all :
    (selectWith .real table claims ⟨.rust, .byName "native"⟩).toOption.map (·.cand) = some rustNative ∧
    (selectWith .real table claims ⟨.rust, .byName "polynomial"⟩).toOption.map (·.cand) = some rustPoly ∧
    (selectWith .real table claims ⟨.wgsl, .byName "native"⟩).toOption.map (·.cand) = some wgslNative ∧
    (selectWith .real table claims ⟨.wgsl, .byName "polynomial"⟩).toOption.map (·.cand) = some wgslPoly := by
  decide

/-- Tightening the trust level can choose a less accurate row: on Rust the assumed native `exp`
is stated more accurate (`21·u`) than the proven polynomial (`25·u`). -/
theorem trust_tightening_less_accurate :
    (select table claims (req .rust 30 .assumedAllowed)).toOption.map (·.cand.bound) = some (some 21) ∧
    (select table claims (req .rust 30 .provenOnly)).toOption.map (·.cand.bound) = some (some 25) := by
  decide

/-! ### The existing requirement check cannot express "proven only" -/

/-- The bound claims of both Rust rows, as the requirement checker reads them. -/
def rowClaims : List Claim :=
  [rustNative, rustPoly].filterMap fun c =>
    (c.derived claims).map fun d => ⟨d.id, d.status, d.evidence, d.scope⟩

/-- Both claims are `assumed`, because of the baseline assumptions, so the requirement level
`proven` refuses both: a status cannot express "proven only". -/
theorem status_requirement_refuses_both :
    rowClaims.map (·.status) = [.assumed, .assumed] ∧
      rowClaims.all (fun c => !Level.proven.satisfiedBy c.status) = true := by
  decide

#guard (unmetRequirements rowClaims "channel_error_bound_rust_native=proven").toOption.map (·.length) == some 1
#guard (unmetRequirements rowClaims "channel_error_bound_rust_polynomial=proven").toOption.map (·.length) == some 1

/-! ## H6 for this table -/

/-- Every row that calls an assumed operation carries the target's contract of it (decided on
the table). -/
theorem table_wellFormed_dec :
    table.all (fun c => (assumedOpsOf c.program).all fun op =>
      (c.derived claims).all fun d => opContract c.target op ∈ d.assumptions) = true := by
  decide

theorem table_wellFormed : WellFormed table claims := by
  intro c hc d hd op hop
  have h := List.all_eq_true.1 table_wellFormed_dec c hc
  have h2 := List.all_eq_true.1 h op hop
  rw [hd] at h2
  simpa using h2

theorem table_calls_exp_only : ∀ c ∈ table, ∀ op ∈ assumedOpsOf c.program, op = expOp := by
  have : table.all (fun c => (assumedOpsOf c.program).all (· == expOp)) = true := by decide
  intro c hc op hop
  have := List.all_eq_true.1 (List.all_eq_true.1 this c hc) op hop
  simpa using this

/-- **H6 for this table.** A choice under `provenOnly` calls no assumed operation. -/
theorem provenOnlySafe : ProvenOnlySafe (select table claims) :=
  provenOnlySafe_select table_wellFormed table_calls_exp_only

end ExpRealizationChoice
