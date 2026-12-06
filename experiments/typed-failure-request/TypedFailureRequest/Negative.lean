import TypedFailureRequest.Instances

/-!
# Negative controls

1. **Zero divisor not allowed.** `a / b` under a requirement that allows no failure is refused
   with `failureNotAllowed`, the name, the kind and the witness `[0, 0]` (`divEmpty_refused`).
2. **Kind differs.** Under a requirement that allows `zeroDivisor` as a `realization` failure,
   the same refusal (`divKind_refused`).
3. **Unguarded value program.** The frontend's own program of `a / b`, which divides by `b`
   with no guard, is refused by `end-to-end-request` for both targets with the IR check's
   diagnostic and the adapter's issue `divisorNotNonZero` (`unguarded_refused`), and by
   `compileProgram` here (`unguardedProgram_refused`).
4. **A select that hides the failure, Lean's zero, always an error.** Each is a status program
   and a value program that pass the IR check, so the target alone does not refuse them
   (`hide_assembles`, `leanZero_assembles`, `alwaysErr_assembles`); the outcome each reads back
   at one input is not the one the declaration of `a / b` admits (`hide_not_admitted`,
   `leanZero_not_admitted`, `alwaysErr_not_admitted`), so no `compile` returns them
   (`compile_admits`). The checks of `check.sh` run them against the oracle's vectors.
5. **Reordered failures.** For `(a / b) / c`, a value program that checks the outer divisor
   `c` before the failure of `a / b`, with the dividend computed as `BitVec.udiv`:
   `reversed_assembles`, `reversed_not_admitted` at `[1, 0, 0]`.
6. **Wider space.** `a / b` under a requirement whose space is the argument lists of length 2 or
   3 is refused with `spaceNotCovered 3 2`, and the declaration does not cover it, at
   `[0, 0, 0]` (`divWide_refused`).
-/

namespace TypedFailureRequest.Negative

open Evidentc Evidentc.Ir Evidentc.Outcomes ModelFrontend
open EndToEndRequest (Target rustTarget wgslTarget)

/-! ## 1, 2, 6. Typed refusal -/

theorem divEmpty_refused (t : Target) :
    compile { divRequest t with allowed := ⟨fun x => x.length == 2, [], true⟩ } =
      .error (.failureNotAllowed zeroDivisor .mathematical [0, 0]) := rfl

theorem divKind_refused (t : Target) :
    compile { divRequest t with allowed := ⟨fun x => x.length == 2,
      [(zeroDivisor, .realization)], true⟩ } =
      .error (.failureNotAllowed zeroDivisor .mathematical [0, 0]) := rfl

/-- The argument lists of length 2 or 3, with `zeroDivisor` allowed. -/
def wideAllowed : Requirement (List W) :=
  ⟨fun x => x.length == 2 || x.length == 3, [(zeroDivisor, .mathematical)], true⟩

def wideRequest (t : Target) : Request :=
  { divRequest t with
    allowed := wideAllowed
    lengths := [2, 3]
    space_lengths := fun x h => by simpa [wideAllowed] using h
    lengths_space := fun n h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨[0, 0], rfl, rfl⟩
      · exact ⟨[0, 0, 0], rfl, rfl⟩ }

theorem divWide_refused (t : Target) :
    compile (wideRequest t) = .error (.spaceNotCovered 3 2) ∧
      wideAllowed.space [0, 0, 0] = true ∧ divModel.decl.space [0, 0, 0] = false ∧
      ¬ divModel.decl.Covers wideAllowed :=
  ⟨(compile_spaceNotCovered (r := wideRequest t) rfl rfl
      (show unmet wideAllowed divModel.decl = [] by decide) rfl).1, rfl, rfl,
    fun h => absurd (h [0, 0, 0] rfl) (by decide)⟩

/-! ## 3. Unguarded value program -/

theorem unguarded_refused :
    EndToEndRequest.compile ⟨divModel, rustTarget, "checked_div", .exactBits⟩ =
        .error (.precondition Ir.Program.uncheckedMessage [⟨.div, .divisorNotNonZero⟩]) ∧
      EndToEndRequest.compile ⟨divModel, wgslTarget, "checked_div", .exactBits⟩ =
        .error (.precondition Ir.Program.uncheckedMessage [⟨.div, .divisorNotNonZero⟩]) :=
  ⟨rfl, rfl⟩

/-- The frontend's program of `a / b`. -/
def unguarded : Program := ⟨["a", "b"], [], .div (.var "a") (.var "b")⟩

theorem unguarded_toProgram : divModel.toProgram = .ok unguarded := rfl

theorem unguardedProgram_refused :
    compileProgram (t := rustTarget) "value" "checked_div" unguarded =
        .error (.precondition "value" Ir.Program.uncheckedMessage [⟨.div, .divisorNotNonZero⟩]) ∧
      compileProgram (t := wgslTarget) "value" "checked_div" unguarded =
        .error (.precondition "value" Ir.Program.uncheckedMessage [⟨.div, .divisorNotNonZero⟩]) :=
  ⟨rfl, rfl⟩

/-! ## 4, 5. Implementations that the target accepts and the declaration does not -/

def ab : List String := ["a", "b"]
def abc : List String := ["a", "b", "c"]

/-- The guard `select(b == 0, 1, b)` with a status that always reports success. -/
def hideStatus : Program := statusProgram ab (.lit 0)
def hideValue : Program := ⟨ab, [], .div (.var "a") (nz (.var "b"))⟩

/-- `0` for a zero divisor, as `BitVec.udiv`, reported as a success. -/
def leanZeroValue : Program :=
  ⟨ab, [], .select .eq (.var "b") (.lit 0) (.lit 0) (.div (.var "a") (nz (.var "b")))⟩

/-- A status that always reports the failure, with the dividend as its payload. -/
def alwaysErrStatus : Program := statusProgram ab (.lit 1)
def alwaysErrValue : Program := ⟨ab, [], pad ab (.var "a")⟩

/-- `a / b` as `BitVec.udiv`, `0` for `b = 0`. -/
def leanQuot : Expr := .select .eq (.var "b") (.lit 0) (.lit 0) (.div (.var "a") (nz (.var "b")))

/-- The status of `(a / b) / c`, and a value that checks `c` before the failure of `a / b`. -/
def reversedStatus : Program := statusProgram abc (.or (isZero (.var "b")) (isZero (.var "c")))
def reversedValue : Program :=
  ⟨abc, [], .select .eq (.var "c") (.lit 0) leanQuot
    (.select .eq (.var "b") (.lit 0) (.var "a") (.div leanQuot (nz (.var "c"))))⟩

/-- The outcome that the ASTs of two assembled programs read back is that of the programs. -/
theorem assemble_outcome {t : Target} {name : String} {s v : Program} {art : Artifact t}
    (h : assemble t name s v = .ok art) (args : List W) :
    art.outcome args = (do pure (readback (← s.eval args) (← v.eval args))) := by
  obtain ⟨-, -, hs, hv, hsa, hva, -⟩ := assemble_ok h
  rw [Artifact.outcome, hsa, hva,
    (compileProgram_sound (name := statusName name) hs (g := .exactBits) rfl args).1,
    (compileProgram_sound (name := name) hv (g := .exactBits) rfl args).1]

theorem hide_assembles :
    (∃ art, assemble rustTarget "checked_div" hideStatus hideValue = .ok art) ∧
      ∃ art, assemble wgslTarget "checked_div" hideStatus hideValue = .ok art :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem leanZero_assembles :
    (∃ art, assemble rustTarget "checked_div" hideStatus leanZeroValue = .ok art) ∧
      ∃ art, assemble wgslTarget "checked_div" hideStatus leanZeroValue = .ok art :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem alwaysErr_assembles :
    (∃ art, assemble rustTarget "checked_div" alwaysErrStatus alwaysErrValue = .ok art) ∧
      ∃ art, assemble wgslTarget "checked_div" alwaysErrStatus alwaysErrValue = .ok art :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem reversed_assembles :
    (∃ art, assemble rustTarget "checked_div_div" reversedStatus reversedValue = .ok art) ∧
      ∃ art, assemble wgslTarget "checked_div_div" reversedStatus reversedValue = .ok art :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- The status says success at `b = 0`: `ok 1` at `[1, 0]`, where `zeroDivisor` is declared. -/
theorem hide_not_admitted {t : Target} {art : Artifact t}
    (h : assemble t "checked_div" hideStatus hideValue = .ok art) :
    art.outcome [1, 0] = some (.ok 1) ∧ ¬ divModel.decl.Admits [1, 0] (.ok 1) := by
  refine ⟨by rw [assemble_outcome h]; rfl, fun ha => ?_⟩
  have := admits_eq ha
  revert this; decide

theorem leanZero_not_admitted {t : Target} {art : Artifact t}
    (h : assemble t "checked_div" hideStatus leanZeroValue = .ok art) :
    art.outcome [1, 0] = some (.ok 0) ∧ ¬ divModel.decl.Admits [1, 0] (.ok 0) := by
  refine ⟨by rw [assemble_outcome h]; rfl, fun ha => ?_⟩
  have := admits_eq ha
  revert this; decide

theorem alwaysErr_not_admitted {t : Target} {art : Artifact t}
    (h : assemble t "checked_div" alwaysErrStatus alwaysErrValue = .ok art) :
    art.outcome [7, 2] = some (.err zeroDivisor 7) ∧
      ¬ divModel.decl.Admits [7, 2] (.err zeroDivisor 7) := by
  refine ⟨by rw [assemble_outcome h]; rfl, fun ha => ?_⟩
  have := admits_eq ha
  revert this; decide

/-- At `[1, 0, 0]` the first failure is that of `a / b`, with the dividend `1`; the reversed
order reports `c`'s, with the dividend `1 / 0 = 0` of `BitVec.udiv`. -/
theorem reversed_not_admitted {t : Target} {art : Artifact t}
    (h : assemble t "checked_div_div" reversedStatus reversedValue = .ok art) :
    art.outcome [1, 0, 0] = some (.err zeroDivisor 0) ∧
      ¬ divDivModel.decl.Admits [1, 0, 0] (.err zeroDivisor 0) := by
  refine ⟨by rw [assemble_outcome h]; rfl, fun ha => ?_⟩
  have := admits_eq ha
  revert this; decide

end TypedFailureRequest.Negative
