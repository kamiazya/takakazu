import ModelFrontend
import Xoshiro128Output
import SwarByteEq

/-!
# Existing models through the frontend

Three functions of two existing experiments, each written once as an ordinary Lean definition
and read by the command `model_frontend` of the experiment `model-frontend`:

* the xoshiro128++ and xoshiro128** output functions of `xoshiro128-output`;
* the SWAR byte comparison of `swar-byte-eq`.

For each, the program that the checked translation generates is the hand-written program of
the existing experiment (`plusPlus_toChecked`, `starStar_toChecked`, `byteEq_toChecked`, by
`rfl`), so every existing theorem about that program, its checked lowerings and its kernels
applies to the generated program unchanged. That the program returns the definition on every
input follows from the frontend alone (`Model.toProgram_eval` and the theorem `denote_eq` that
the command adds), with no proof about the program written here.

What stays written by hand:

* The definitions read by the frontend. xoshiro128-output's reference writes the rotation as
  `rotl(x, k) = (x << k) | (x >> (32 - k))`, a function of its own, which the frontend refuses
  rather than unfolds (unfolding would put two shifts and an `|` in the IR, not the rotation
  that the hand-written program uses). The definitions here use `BitVec.rotateLeft`, and
  `plusPlus_eq_reference` and `starStar_eq_reference` connect them to the reference with the
  existing lemma `Xoshiro128Output.rotateLeft_eq_rotl`.
* The specification of the SWAR comparison. The frontend shows that the program computes the
  SWAR algorithm as written in Lean; that the algorithm computes the byte mask `matchMask` is
  the existing theorem `SwarByteEq.program_eval` about the hand-written program, which applies
  to the generated program because the two programs are equal; no theorem here cites it.
-/

namespace ModelFrontendModels

open Evidentc ModelFrontend

/-! ## xoshiro128 output functions -/

/-- The xoshiro128++ output: `rotl(s0 + s3, 7) + s0`. -/
def plusPlus (s0 s3 : BitVec 32) : BitVec 32 := (s0 + s3).rotateLeft 7 + s0

model_frontend plusPlusModel from plusPlus

/-- The xoshiro128** output: `rotl(s1 * 5, 7) * 9`. -/
def starStar (s1 : BitVec 32) : BitVec 32 := (s1 * 5).rotateLeft 7 * 9

model_frontend starStarModel from starStar

/-- The generated program is the hand-written one of xoshiro128-output. -/
theorem plusPlus_toChecked : plusPlusModel.toChecked = .ok Xoshiro128Output.plusPlusProgram := rfl

/-- The generated program is the hand-written one of xoshiro128-output. -/
theorem starStar_toChecked : starStarModel.toChecked = .ok Xoshiro128Output.starStarProgram := rfl

/-- The definition is the reference of xoshiro128-output (the one proof written by hand). -/
theorem plusPlus_eq_reference (s0 s3 : BitVec 32) :
    plusPlus s0 s3 = Xoshiro128Output.plusPlus s0 s3 := by
  rw [plusPlus, Xoshiro128Output.plusPlus, Xoshiro128Output.rotateLeft_eq_rotl _ 7 (by decide)]

/-- The definition is the reference of xoshiro128-output (the one proof written by hand). -/
theorem starStar_eq_reference (s1 : BitVec 32) :
    starStar s1 = Xoshiro128Output.starStar s1 := by
  rw [starStar, Xoshiro128Output.starStar, Xoshiro128Output.rotateLeft_eq_rotl _ 7 (by decide)]

/-- The hand-written program returns the reference, by the frontend: the statement of
`Xoshiro128Output.plusPlusProgram_eval`, without its proof. -/
theorem plusPlusProgram_eval (s0 s3 : BitVec 32) :
    Xoshiro128Output.plusPlusProgram.eval [s0, s3] = some (Xoshiro128Output.plusPlus s0 s3) := by
  rw [Model.toProgram_eval (Model.toChecked_toProgram plusPlus_toChecked) [s0, s3] rfl,
    plusPlusModel.denote_eq, plusPlus_eq_reference]

/-- The hand-written program returns the reference, by the frontend: the statement of
`Xoshiro128Output.starStarProgram_eval`, without its proof. -/
theorem starStarProgram_eval (s1 : BitVec 32) :
    Xoshiro128Output.starStarProgram.eval [s1] = some (Xoshiro128Output.starStar s1) := by
  rw [Model.toProgram_eval (Model.toChecked_toProgram starStar_toChecked) [s1] rfl,
    starStarModel.denote_eq, starStar_eq_reference]

/-- The existing Rust kernel returns the reference: the existing checked lowering theorem,
applied to the generated program. -/
theorem plusPlusRust_eval (s0 s3 : BitVec 32) :
    Xoshiro128Output.plusPlusRust.eval [s0, s3] = some (Xoshiro128Output.plusPlus s0 s3) := by
  rw [Model.toRust_eval _ plusPlus_toChecked Xoshiro128Output.plusPlusProgram_toRust? [s0, s3] rfl,
    plusPlusModel.denote_eq, plusPlus_eq_reference]

/-- The existing WGSL kernel returns the reference: the existing checked lowering theorem,
applied to the generated program. -/
theorem plusPlusWgsl_eval (s0 s3 : BitVec 32) :
    Xoshiro128Output.plusPlusWgsl.eval [s0, s3] = some (Xoshiro128Output.plusPlus s0 s3) := by
  rw [Model.toWgsl_eval _ plusPlus_toChecked Xoshiro128Output.plusPlusProgram_toWgsl? [s0, s3] rfl,
    plusPlusModel.denote_eq, plusPlus_eq_reference]

theorem starStarRust_eval (s1 : BitVec 32) :
    Xoshiro128Output.starStarRust.eval [s1] = some (Xoshiro128Output.starStar s1) := by
  rw [Model.toRust_eval _ starStar_toChecked Xoshiro128Output.starStarProgram_toRust? [s1] rfl,
    starStarModel.denote_eq, starStar_eq_reference]

theorem starStarWgsl_eval (s1 : BitVec 32) :
    Xoshiro128Output.starStarWgsl.eval [s1] = some (Xoshiro128Output.starStar s1) := by
  rw [Model.toWgsl_eval _ starStar_toChecked Xoshiro128Output.starStarProgram_toWgsl? [s1] rfl,
    starStarModel.denote_eq, starStar_eq_reference]

/-- The xoshiro128++ output with its parameters declared in the other order: the generated
program differs from the hand-written one (its parameters are `s3`, `s0`), so the equality of
programs detects the order of the parameters. -/
def plusPlusSwapped (s3 s0 : BitVec 32) : BitVec 32 := (s0 + s3).rotateLeft 7 + s0

model_frontend plusPlusSwappedModel from plusPlusSwapped

theorem plusPlusSwapped_ne :
    plusPlusSwappedModel.toChecked ≠ .ok Xoshiro128Output.plusPlusProgram := by
  intro h
  have hs : plusPlusSwappedModel.toChecked =
      .ok { Xoshiro128Output.plusPlusProgram with params := ["s3", "s0"] } := rfl
  exact absurd (Except.ok.inj (hs.symm.trans h)) (by decide)

/-- The generated program of `plusPlusSwapped` returns another value than the hand-written one on
the input `[1, 0]` (`129` by the hand-written program, `128` by the swapped one). -/
theorem plusPlusSwapped_eval_ne (p : Ir.Program) (h : plusPlusSwappedModel.toChecked = .ok p) :
    p.eval [1, 0] ≠ Xoshiro128Output.plusPlusProgram.eval [1, 0] := by
  have hs : plusPlusSwappedModel.toChecked =
      .ok { Xoshiro128Output.plusPlusProgram with params := ["s3", "s0"] } := rfl
  cases Except.ok.inj (hs.symm.trans h)
  decide

/-! ## SWAR byte comparison -/

/-- The SWAR comparison of the low byte of `c` with each byte of `w`, as swar-byte-eq computes
it. -/
def byteEq (w c : BitVec 32) : BitVec 32 :=
  let t := w ^^^ ((c &&& 0xFF) * 0x01010101)
  let m := ~~~((((t &&& 0x7F7F7F7F) + 0x7F7F7F7F) ||| t) ||| 0x7F7F7F7F)
  (((m >>> 7) &&& 1) ||| ((m >>> 14) &&& 2)) ||| (((m >>> 21) &&& 4) ||| ((m >>> 28) &&& 8))

model_frontend byteEqModel from byteEq

/-- The generated program is the hand-written one of swar-byte-eq, with its names `t` and
`m`. -/
theorem byteEq_toChecked : byteEqModel.toChecked = .ok SwarByteEq.program := rfl

/-- The hand-written program returns the definition, by the frontend. -/
theorem byteEqProgram_eval (w c : BitVec 32) :
    SwarByteEq.program.eval [w, c] = some (byteEq w c) := by
  rw [Model.toProgram_eval (Model.toChecked_toProgram byteEq_toChecked) [w, c] rfl,
    byteEqModel.denote_eq]

/-- The existing Rust kernel returns the definition. -/
theorem byteEqRust_eval (w c : BitVec 32) :
    SwarByteEq.byteEqRust.eval [w, c] = some (byteEq w c) := by
  rw [Model.toRust_eval _ byteEq_toChecked SwarByteEq.program_toRust? [w, c] rfl,
    byteEqModel.denote_eq]

/-- The existing WGSL kernel returns the definition. -/
theorem byteEqWgsl_eval (w c : BitVec 32) :
    SwarByteEq.byteEqWgsl.eval [w, c] = some (byteEq w c) := by
  rw [Model.toWgsl_eval _ byteEq_toChecked SwarByteEq.program_toWgsl? [w, c] rfl,
    byteEqModel.denote_eq]

end ModelFrontendModels
