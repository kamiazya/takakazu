import Evidentc.Realization.F32
import Evidentc.Ir.F32Rewrite

/-!
# Example: one binary32 model, two realizations, two plans, Rust and WGSL

The model is the real function `x / 4` on finite binary32 inputs, stated exactly
(`quarterExact`: the value of a finite `x` is `±units x` units of `2^-149`, so `x / 4` is
`±units x / 4` units), and encoded as the position of the nearest binary32 value (`quarter`,
through `Exact.nearestKey`). Two implementations realize it for the plain binary32 interface:

* `divideImpl`, `x / 4.0`: the correctly rounded quotient, `0` units in the last place from the
  nearest value on every finite input (`divide_realizes`, proven in `Binary32.rne`);
* `multiplyImpl`, `x * 0.25`: the same bits as `divideImpl` on **every** input, NaN, infinities,
  signed zeros and subnormals included (`multiply_eq_divide`, from the existing theorem
  `rne_divByReciprocalLit`), so it realizes the model with the same accuracy.

The two plans name their choice: `planRust` serves an exact need in Rust with `divide`,
`planWgsl` serves a need within `1` unit in the last place in WGSL with `multiply`. The program
of `multiply`'s lowering is not written by hand: it is the program of `divide`'s lowering after
the existing rewrite of a division by a power of two (`Ir.F32Program.rewriteDivPow2`), and its
`agrees` comes from that rewrite's theorem.

What is a theorem: the realizations (`divide_realizes`, `multiply_realizes`), the bit agreement
(`multiply_eq_divide`), the lowerings' `agrees`, and for every name, that a function generated
for either plan meets its need (`planRust_meets`, `planWgsl_meets`, instances of
`Plan.f32Code?_meets`). What is evaluated (`#guard`): that generation succeeds, the printed text,
and the static cost. The text of a WGSL function is a statement about the idealized WGSL of
`Evidentc.Wgsl` (binary32 with round to nearest): a WGSL implementation may flush a subnormal
result to zero, which is not within `1` unit of a subnormal quotient, so `planWgsl_meets` says
nothing about such an implementation.
-/

namespace Evidentc.Realization.F32Examples

open Evidentc Evidentc.Realization Evident.Computation Evident.Numerics

/-! ## The model -/

/-- The real model: `x / 4` of a finite binary32 `x`, exactly. -/
def quarterExact (x : BitVec 32) : Exact := ⟨Binary32.signBit x, Binary32.units x, 4⟩

/-- The model, encoded into `Nat`: the position of the binary32 value nearest to `x / 4`. -/
def quarter (x : BitVec 32) : Nat := (quarterExact x).nearestKey

/-! ## Implementations -/

/-- `4.0`, rounded once. -/
def four : BitVec 32 := Binary32.ofDecimal 4 0

/-- `0.25`, rounded once. -/
def oneQuarter : BitVec 32 := Binary32.ofDecimal 25 2

def divideImpl (x : BitVec 32) : BitVec 32 := Binary32.div x four

def multiplyImpl (x : BitVec 32) : BitVec 32 := Binary32.mul x oneQuarter

theorem four_parts :
    Binary32.isNaN four = false ∧ Binary32.isInf four = false ∧ Binary32.isZero four = false ∧
      Binary32.signBit four = false ∧ Binary32.units four = 4 * 2 ^ 149 := by
  decide

theorem not_isNaN_of_isFinite {x : BitVec 32} (h : Binary32.isFinite x = true) :
    Binary32.isNaN x = false := by
  simp only [Binary32.isFinite, Binary32.isNaN, bne_iff_ne, ne_eq] at *
  simp [h]

theorem not_isInf_of_isFinite {x : BitVec 32} (h : Binary32.isFinite x = true) :
    Binary32.isInf x = false := by
  simp only [Binary32.isFinite, Binary32.isInf, bne_iff_ne, ne_eq] at *
  simp [h]

/-- **The division is the correctly rounded quotient** on every finite input, in
`Binary32.rne`: the binary32 value nearest to `x / 4`, bit for bit. -/
theorem divide_eq_nearest {x : BitVec 32} (h : Binary32.isFinite x = true) :
    divideImpl x = Binary32.ofRat (Binary32.signBit x) (Binary32.units x) 4 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := four_parts
  simp only [divideImpl, Binary32.div, Binary32.divWith, not_isNaN_of_isFinite h,
    not_isInf_of_isFinite h, h1, h2, h3, h4, h5, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte]
  unfold Binary32.ofRat
  rw [Binary32.roundMag_mul_right _ _ _ (Nat.two_pow_pos 149)]
  cases Binary32.signBit x <;> rfl

/-- **Bit agreement with the reference**: the multiplication by `0.25` returns the bits of the
division by `4.0` on every input (the existing `rne_divByReciprocalLit`). -/
theorem multiply_eq_divide (x : BitVec 32) : multiplyImpl x = divideImpl x :=
  (Ir.rne_divByReciprocalLit 4 0 25 2 (by decide) x).symm

/-! ## Realizations -/

theorem divide_realizes :
    Realizes quarter binary32Interface.readIn binary32Interface.readOut
      (fun x => Binary32.isFinite x = true) .exact divideImpl := by
  refine ⟨fun a _ => ⟨a, rfl⟩, fun (x : BitVec 32) (h : Binary32.isFinite x = true) => ?_⟩
  show bitsKey (divideImpl x) = quarter x
  rw [divide_eq_nearest h]
  rfl

theorem multiply_realizes :
    Realizes quarter binary32Interface.readIn binary32Interface.readOut
      (fun x => Binary32.isFinite x = true) .exact multiplyImpl := by
  have : multiplyImpl = divideImpl := funext multiply_eq_divide
  rw [this]
  exact divide_realizes

def divide : Realization Site quarter binary32Interface where
  name := "divide"
  site := .rust
  claim := "quarter.divide.realizes"
  domain := fun x => Binary32.isFinite x = true
  accuracy := .exact
  impl := divideImpl
  realizes := divide_realizes

def multiply : Realization Site quarter binary32Interface where
  name := "multiply"
  site := .wgsl
  claim := "quarter.multiply.realizes"
  domain := fun x => Binary32.isFinite x = true
  accuracy := .exact
  impl := multiplyImpl
  realizes := multiply_realizes

/-! ## Needs and plans -/

/-- Every finite input, correctly rounded, in Rust. -/
def needRust : Need Site (BitVec 32) where
  interface := binary32Interface
  space := fun x => Binary32.isFinite x = true
  accuracy := .exact
  sites := fun s => s == .rust

/-- Every finite input, within `1` unit in the last place of the correctly rounded value, in
WGSL. -/
def needWgsl : Need Site (BitVec 32) where
  interface := binary32Interface
  space := fun x => Binary32.isFinite x = true
  accuracy := .within 1
  sites := fun s => s == .wgsl

def planRust : Plan quarter needRust where
  chosen := divide
  fit := { covers := fun _ h => h, accuracy := rfl, site := rfl }

def planWgsl : Plan quarter needWgsl where
  chosen := multiply
  fit := { covers := fun _ h => h, accuracy := rfl, site := rfl }

/-! ## Lowerings -/

/-- `x / 4.0`. -/
def divideProgram : Ir.F32Program where
  params := [("x", .f32)]
  body := []
  decls := []
  result := .div (.var "x") (.lit 4 0)

/-- The program of `divideProgram` after the existing rewrite of a division by a power of
two. -/
def multiplyProgram : Ir.F32Program := divideProgram.rewriteDivPow2.1

theorem divideProgram_eval (x : BitVec 32) :
    divideProgram.eval [.inr x] = some (divideImpl x) := by
  simp only [Ir.F32Program.eval, Ir.F32Program.evalWith, divideProgram]
  rfl

def divideLowering : F32Lowering binary32Convention divide where
  program := divideProgram
  agrees := fun (x : BitVec 32) => by
    show (divideProgram.eval [.inr x]).map id = some (divideImpl x)
    rw [divideProgram_eval]
    rfl

def multiplyLowering : F32Lowering binary32Convention multiply where
  program := multiplyProgram
  agrees := fun (x : BitVec 32) => by
    show (multiplyProgram.eval [.inr x]).map id = some (multiplyImpl x)
    rw [multiplyProgram, Ir.F32Program.rewriteDivPow2_eval, divideProgram_eval,
      multiply_eq_divide]
    rfl

/-! ## Generated code -/

/-- **The generated Rust function meets the need**: on every finite input it returns the
correctly rounded `x / 4` (in `Binary32.rne`). -/
theorem planRust_meets {name : String} {code : F32Code}
    (h : planRust.f32Code? divideLowering name = .ok code) (x : BitVec 32)
    (hx : Binary32.isFinite x = true) :
    ∃ w, code.eval [.inr x] = some w ∧ bitsKey w = quarter x :=
  Plan.f32Code?_meets h x hx

/-- **The generated WGSL function meets the need**: on every finite input it returns a value
at most `1` unit in the last place from the correctly rounded `x / 4` (in `Binary32.rne`). -/
theorem planWgsl_meets {name : String} {code : F32Code}
    (h : planWgsl.f32Code? multiplyLowering name = .ok code) (x : BitVec 32)
    (hx : Binary32.isFinite x = true) :
    ∃ w, code.eval [.inr x] = some w ∧
      (Accuracy.within 1).Holds (quarter x) (bitsKey w) :=
  Plan.f32Code?_meets h x hx

def rustCode : Except Refusal F32Code := planRust.f32Code? divideLowering "quarter"

def wgslCode : Except Refusal F32Code := planWgsl.f32Code? multiplyLowering "quarter"

def printed : Except Refusal F32Code → String
  | .ok c => c.print
  | .error _ => ""

def costJson : Except Refusal F32Code → String
  | .ok c => c.cost.json
  | .error _ => ""

#guard multiplyProgram.result = .mul (.var "x") (.lit 25 2)

-- The text generated for each plan, and its static cost: one `f32` division in Rust, one `f32`
-- multiplication in WGSL.
#guard printed rustCode = "pub fn quarter(x: f32) -> f32 {\n    (x) / (4.)\n}"
#guard printed wgslCode = "fn quarter(x: f32) -> f32 {\n    return (x) * (0.25);\n}"
#guard costJson rustCode =
  "{\"static\": {\"f32.div\": 1}, \"per_call\": {\"f32.div\": 1}, \"loops\": []}"
#guard costJson wgslCode =
  "{\"static\": {\"f32.mul\": 1}, \"per_call\": {\"f32.mul\": 1}, \"loops\": []}"

-- An invalid name is refused before anything is generated.
#guard match planRust.f32Code? divideLowering "Quarter" with
  | .error (.invalidName _) => true
  | _ => false

-- The model agrees with the build machine's `Float32` division on a few inputs (evaluated, not
-- proven): `1.0`, `-3.0`, the smallest subnormal, the largest finite value.
#guard [0x3F800000, 0xC0400000, 0x00000001, 0x7F7FFFFF].all fun (b : UInt32) =>
  (Float32.ofBits b / 4.0).toBits.toBitVec == divideImpl b.toBitVec

end Evidentc.Realization.F32Examples
