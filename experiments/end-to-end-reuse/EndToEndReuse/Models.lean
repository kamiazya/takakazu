import EndToEndRequest.Targets
import IntegerPrng.Model
import Crc16.Kernel

/-!
# Requests for existing models outside end-to-end-request

Two existing models, each written once as a Lean definition, read by the command
`model_frontend`, and compiled for the Rust and WGSL targets of `end-to-end-request` with the
guarantee exact bits:

* the xorshift32 step of `integer-prng`, which reaches Rust and WGSL there through an IR and
  lowerings of its own; the definition here is the reference `IntegerPrng.step` by `rfl`;
* the CRC-16/CCITT-FALSE kernel of `crc16`. Its hand-written program reassigns variables,
  which the frontend never generates, so the generated program is not the hand-written one and
  the existing lowering theorems do not apply to it. The definition here names each byte update
  once; that it is the reference `Crc16.crcMagicId` is `crc_eq_reference`, which cites the
  existing lemmas about the reference `Crc16.stepU32_eq` and `Crc16.bytes_eq`. They are proven
  with `bv_decide`, so `crc_eq_reference` and the crc16 instance theorems trust
  `Lean.ofReduceBool`.

Each instance theorem applies `compile_ok` and `compile_sound` of `end-to-end-request`, the
`denote_eq` theorem that the command adds, and the theorem to the reference. Nothing about a
program or an AST is proven here, and no target is defined here.
-/

namespace EndToEndReuse

open Evidentc ModelFrontend EndToEndRequest

/-! ## xorshift32 step (integer-prng) -/

/-- The xorshift32 step, shifts (13, 17, 5). -/
def xorshift32Step (state : BitVec 32) : BitVec 32 :=
  let y := state ^^^ (state <<< 13)
  let z := y ^^^ (y >>> 17)
  z ^^^ (z <<< 5)

model_frontend xorshift32StepModel from xorshift32Step

/-- The definition is the reference of integer-prng. -/
theorem xorshift32Step_eq_reference (x : BitVec 32) : xorshift32Step x = IntegerPrng.step x :=
  rfl

/-- The checked translation accepts the model. -/
theorem xorshift32Step_ok : ∃ p, xorshift32StepModel.toChecked = .ok p := by
  have hc : xorshift32StepModel.toChecked.isOk = true := rfl
  cases hp : xorshift32StepModel.toChecked with
  | error e => rw [hp] at hc; cases hc
  | ok p => exact ⟨p, rfl⟩

def xorshiftRust : CompilationRequest :=
  ⟨xorshift32StepModel, rustTarget, "xorshift32_step", .exactBits⟩

def xorshiftWgsl : CompilationRequest :=
  ⟨xorshift32StepModel, wgslTarget, "xorshift32_step", .exactBits⟩

/-- The xorshift32 request for Rust compiles, and its artifact returns `IntegerPrng.step`. -/
theorem xorshiftRust_e2e : ∃ art, compile xorshiftRust = .ok art ∧
    ∀ x, xorshiftRust.target.adapter.eval art.ast [x] = some (IntegerPrng.step x) := by
  obtain ⟨p, hp⟩ := xorshift32Step_ok
  have h := compile_ok (r := xorshiftRust) rfl (Model.toChecked_toProgram hp)
    (Model.toChecked_checked hp)
  exact ⟨_, h, fun x => ((compile_sound h).1 [x] rfl).1.trans
    (congrArg some ((xorshift32StepModel.denote_eq x).trans (xorshift32Step_eq_reference x)))⟩

/-- The xorshift32 request for WGSL compiles, and its artifact returns `IntegerPrng.step`. -/
theorem xorshiftWgsl_e2e : ∃ art, compile xorshiftWgsl = .ok art ∧
    ∀ x, xorshiftWgsl.target.adapter.eval art.ast [x] = some (IntegerPrng.step x) := by
  obtain ⟨p, hp⟩ := xorshift32Step_ok
  have h := compile_ok (r := xorshiftWgsl) rfl (Model.toChecked_toProgram hp)
    (Model.toChecked_checked hp)
  exact ⟨_, h, fun x => ((compile_sound h).1 [x] rfl).1.trans
    (congrArg some ((xorshift32StepModel.denote_eq x).trans (xorshift32Step_eq_reference x)))⟩

/-! ## CRC-16/CCITT-FALSE (crc16) -/

/-- CRC-16/CCITT-FALSE over the low 16 bits of `magic` and the 32 bits of `id`, big-endian, with
the branch-free byte update of crc16 (`Crc16.stepU32`) written out for each of the six bytes. -/
def crc (magic id : BitVec 32) : BitVec 32 :=
  let c0 : BitVec 32 := 0xFFFF
  let x1 := (c0 >>> 8) ^^^ ((magic <<< 16) >>> 24)
  let y1 := x1 ^^^ (x1 >>> 4)
  let c1 := (((c0 <<< 24) >>> 16) ^^^ ((y1 <<< 28) >>> 16)) ^^^ ((y1 <<< 5) ^^^ y1)
  let x2 := (c1 >>> 8) ^^^ ((magic <<< 24) >>> 24)
  let y2 := x2 ^^^ (x2 >>> 4)
  let c2 := (((c1 <<< 24) >>> 16) ^^^ ((y2 <<< 28) >>> 16)) ^^^ ((y2 <<< 5) ^^^ y2)
  let x3 := (c2 >>> 8) ^^^ (id >>> 24)
  let y3 := x3 ^^^ (x3 >>> 4)
  let c3 := (((c2 <<< 24) >>> 16) ^^^ ((y3 <<< 28) >>> 16)) ^^^ ((y3 <<< 5) ^^^ y3)
  let x4 := (c3 >>> 8) ^^^ ((id <<< 8) >>> 24)
  let y4 := x4 ^^^ (x4 >>> 4)
  let c4 := (((c3 <<< 24) >>> 16) ^^^ ((y4 <<< 28) >>> 16)) ^^^ ((y4 <<< 5) ^^^ y4)
  let x5 := (c4 >>> 8) ^^^ ((id <<< 16) >>> 24)
  let y5 := x5 ^^^ (x5 >>> 4)
  let c5 := (((c4 <<< 24) >>> 16) ^^^ ((y5 <<< 28) >>> 16)) ^^^ ((y5 <<< 5) ^^^ y5)
  let x6 := (c5 >>> 8) ^^^ ((id <<< 24) >>> 24)
  let y6 := x6 ^^^ (x6 >>> 4)
  (((c5 <<< 24) >>> 16) ^^^ ((y6 <<< 28) >>> 16)) ^^^ ((y6 <<< 5) ^^^ y6)

model_frontend crcModel from crc

/-- The definition is the reference of crc16, by its lemmas about the reference
(`Crc16.stepU32_eq`, `Crc16.bytes_eq`, both `bv_decide`). -/
theorem crc_eq_reference (magic id : BitVec 32) : crc magic id = Crc16.crcMagicId magic id := by
  have h : crc magic id =
      Crc16.stepU32 (Crc16.stepU32 (Crc16.stepU32 (Crc16.stepU32 (Crc16.stepU32 (Crc16.stepU32
        0xFFFF ((magic <<< 16) >>> 24)) ((magic <<< 24) >>> 24)) (id >>> 24))
        ((id <<< 8) >>> 24)) ((id <<< 16) >>> 24)) ((id <<< 24) >>> 24) := rfl
  obtain ⟨m0, m1, -, -⟩ := Crc16.bytes_eq magic
  obtain ⟨i0, i1, i2, i3⟩ := Crc16.bytes_eq id
  rw [h]
  simp only [Crc16.crcMagicId, Crc16.crc16, Crc16.magicIdBytes, List.foldl, Crc16.stepU32_eq,
    m0, m1, i0, i1, i2, i3]
  rfl

/-- The checked translation accepts the model. -/
theorem crc_ok : ∃ p, crcModel.toChecked = .ok p := by
  have hc : crcModel.toChecked.isOk = true := rfl
  cases hp : crcModel.toChecked with
  | error e => rw [hp] at hc; cases hc
  | ok p => exact ⟨p, rfl⟩

def crcRust : CompilationRequest := ⟨crcModel, rustTarget, Crc16.crcFnName, .exactBits⟩

def crcWgsl : CompilationRequest := ⟨crcModel, wgslTarget, Crc16.crcFnName, .exactBits⟩

/-- The CRC request for Rust compiles, and its artifact returns `Crc16.crcMagicId`. -/
theorem crcRust_e2e : ∃ art, compile crcRust = .ok art ∧
    ∀ m i, crcRust.target.adapter.eval art.ast [m, i] = some (Crc16.crcMagicId m i) := by
  obtain ⟨p, hp⟩ := crc_ok
  have h := compile_ok (r := crcRust) rfl (Model.toChecked_toProgram hp)
    (Model.toChecked_checked hp)
  exact ⟨_, h, fun m i => ((compile_sound h).1 [m, i] rfl).1.trans
    (congrArg some ((crcModel.denote_eq m i).trans (crc_eq_reference m i)))⟩

/-- The CRC request for WGSL compiles, and its artifact returns `Crc16.crcMagicId`. -/
theorem crcWgsl_e2e : ∃ art, compile crcWgsl = .ok art ∧
    ∀ m i, crcWgsl.target.adapter.eval art.ast [m, i] = some (Crc16.crcMagicId m i) := by
  obtain ⟨p, hp⟩ := crc_ok
  have h := compile_ok (r := crcWgsl) rfl (Model.toChecked_toProgram hp)
    (Model.toChecked_checked hp)
  exact ⟨_, h, fun m i => ((compile_sound h).1 [m, i] rfl).1.trans
    (congrArg some ((crcModel.denote_eq m i).trans (crc_eq_reference m i)))⟩

/-! ## A mutant that the targets agree on -/

/-- The xorshift32 step with the last shift 6 instead of 5: a wrong model, read like the right
one. -/
def xorshift32Mutant (state : BitVec 32) : BitVec 32 :=
  let y := state ^^^ (state <<< 13)
  let z := y ^^^ (y >>> 17)
  z ^^^ (z <<< 6)

model_frontend xorshift32MutantModel from xorshift32Mutant

def xorshiftMutantRust : CompilationRequest :=
  ⟨xorshift32MutantModel, rustTarget, "xorshift32_step", .exactBits⟩

def xorshiftMutantWgsl : CompilationRequest :=
  ⟨xorshift32MutantModel, wgslTarget, "xorshift32_step", .exactBits⟩

/-- The mutant compiles for both targets, whose ASTs agree on every input. -/
theorem xorshiftMutant_agree : ∃ ar aw, compile xorshiftMutantRust = .ok ar ∧
    compile xorshiftMutantWgsl = .ok aw ∧
    ∀ x, xorshiftMutantRust.target.adapter.eval ar.ast [x] =
      xorshiftMutantWgsl.target.adapter.eval aw.ast [x] := by
  have hc : xorshift32MutantModel.toChecked.isOk = true := rfl
  cases hp : xorshift32MutantModel.toChecked with
  | error e => rw [hp] at hc; cases hc
  | ok p =>
    have hr := compile_ok (r := xorshiftMutantRust) rfl (Model.toChecked_toProgram hp)
      (Model.toChecked_checked hp)
    have hw := compile_ok (r := xorshiftMutantWgsl) rfl (Model.toChecked_toProgram hp)
      (Model.toChecked_checked hp)
    exact ⟨_, _, hr, hw, fun x =>
      compile_agree (r₁ := xorshiftMutantRust) (r₂ := xorshiftMutantWgsl) rfl hr hw [x] rfl⟩

/-- The mutant is not the reference: on `1` it returns another value. -/
theorem xorshift32Mutant_ne : xorshift32Mutant 1 ≠ IntegerPrng.step 1 := by decide

end EndToEndReuse
