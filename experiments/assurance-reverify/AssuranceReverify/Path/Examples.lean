import Evidentc.Frontend.Reify
import AssuranceReverify.Path.Plan

/-!
# Examples: one model, three realizations, plans that choose between them

The model is an ordinary definition on natural numbers, `scale x = 7 * x / 10`. Three
implementations on `BitVec 32` realize it for the plain interface (`wordInterface`: a word in
and a word out, each read as its number). The needs state that interface, so no realization
chooses how its input or result is read:

* `direct`, `x * 7 / 10`: exact where the product does not wrap, `7 * x < 2 ^ 32`;
* `split`, `x / 10 * 7 + x % 10 * 7 / 10`: exact on every word, `x < 2 ^ 32`;
* `fixed`, `(x * 45875) >>> 16`: within `2` of the model for `x < 65536`, without a division.

Each has its theorem `Realizes scale …`, whose statement names `scale`. The plans name their
choice: `planFull` serves the full range of a word with `split` (`direct` does not fit it,
`Negative.direct_not_fit_full`), `planSmall` serves `x < 65536` with `direct`, and
`planApprox` serves a use that accepts an error of `2`, on the other target, with `fixed`.

Each implementation is read by `model_frontend`, which gives its `Lowering` for the plain
convention (`wordConvention`) with the theorem `denote_eq` as the proof of `agrees`. Code is
generated with the claims and the available sites, and only for a plan that passes the check.
The printed Rust and WGSL are pinned by `#guard`, and
`planFull_rust_meets`, `planSmall_rust_meets` and `planApprox_wgsl_meets` state that a
function is generated and what it returns: the returned word, as a number, relates to
`scale x.toNat`. `scale_plan_nonvacuous` shows that
those statements are not vacuous: a plan exists, passes the check, generates a function, and
the function returns the model's value on an input.
-/

namespace AssuranceReverify.Path.Examples

open Evidentc AssuranceReverify.Computation Evident.Verification

/-- The model. -/
def scale (x : Nat) : Nat := 7 * x / 10

/-! ## Implementations -/

def directImpl (x : BitVec 32) : BitVec 32 := x * 7 / 10

def splitImpl (x : BitVec 32) : BitVec 32 := x / 10 * 7 + x % 10 * 7 / 10

def fixedImpl (x : BitVec 32) : BitVec 32 := (x * 45875) >>> 16

/-- Every natural number below `2 ^ 32` is the value of a word. -/
theorem representable (a : Nat) (h : a < 2 ^ 32) : ∃ x : BitVec 32, x.toNat = a :=
  ⟨BitVec.ofNat 32 a, by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]⟩

theorem direct_realizes :
    Realizes scale BitVec.toNat BitVec.toNat (fun a => 7 * a < 2 ^ 32) .exact directImpl := by
  refine ⟨fun a h => representable a (by omega), fun x h => ?_⟩
  simp only [Guarantee.Holds, scale, directImpl, BitVec.toNat_udiv, BitVec.toNat_mul,
    BitVec.reduceToNat]
  omega

theorem split_realizes :
    Realizes scale BitVec.toNat BitVec.toNat (fun a => a < 2 ^ 32) .exact splitImpl := by
  refine ⟨representable, fun x _ => ?_⟩
  have := x.isLt
  have hq : x.toNat / 10 * 7 % 2 ^ 32 = x.toNat / 10 * 7 := Nat.mod_eq_of_lt (by omega)
  have hr : x.toNat % 10 * 7 % 2 ^ 32 = x.toNat % 10 * 7 := Nat.mod_eq_of_lt (by omega)
  simp only [Guarantee.Holds, scale, splitImpl, BitVec.toNat_add, BitVec.toNat_udiv,
    BitVec.toNat_umod, BitVec.toNat_mul, BitVec.reduceToNat, hq, hr]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem fixed_realizes :
    Realizes scale BitVec.toNat BitVec.toNat (fun a => a < 65536) (.within 2) fixedImpl := by
  refine ⟨fun a h => representable a (by omega), fun x h => ?_⟩
  have hw : x.toNat * 45875 % 2 ^ 32 = x.toNat * 45875 := Nat.mod_eq_of_lt (by omega)
  simp only [Guarantee.Holds, scale, fixedImpl, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.reduceToNat, Nat.shiftRight_eq_div_pow, hw]
  omega

/-! ## Realizations -/

def direct : Realization Site scale wordInterface where
  name := "direct"
  site := .rust
  claim := "scale.direct.realizes"
  domain := fun a => 7 * a < 2 ^ 32
  guarantee := .exact
  impl := directImpl
  realizes := direct_realizes

def split : Realization Site scale wordInterface where
  name := "split"
  site := .rust
  claim := "scale.split.realizes"
  domain := fun a => a < 2 ^ 32
  guarantee := .exact
  impl := splitImpl
  realizes := split_realizes

def fixed : Realization Site scale wordInterface where
  name := "fixed"
  site := .wgsl
  claim := "scale.fixed.realizes"
  domain := fun a => a < 65536
  guarantee := .within 2
  impl := fixedImpl
  realizes := fixed_realizes

/-! ## Needs and plans -/

/-- Every word, exactly, in Rust, with the evidence for the chosen realization proven. -/
def needFull : Need Site Nat where
  interface := wordInterface
  space := fun a => a < 2 ^ 32
  guarantee := .exact
  sites := fun s => s == .rust
  evidence := .proven
  profile := []

/-- Inputs below `65536`, exactly, in Rust, with the evidence for the chosen realization
proven. -/
def needSmall : Need Site Nat where
  interface := wordInterface
  space := fun a => a < 65536
  guarantee := .exact
  sites := fun s => s == .rust
  evidence := .proven
  profile := []

/-- Inputs below `65536`, within `2`, in WGSL, with the evidence for the chosen realization
proven. -/
def needApprox : Need Site Nat where
  interface := wordInterface
  space := fun a => a < 65536
  guarantee := .within 2
  sites := fun s => s == .wgsl
  evidence := .proven
  profile := []

/-- The full range is served by `split`. -/
def planFull : Plan scale needFull where
  chosen := split
  fit := { covers := fun _ h => h, guarantee := rfl, site := rfl }

/-- The small range is served by `direct`. -/
def planSmall : Plan scale needSmall where
  chosen := direct
  fit := { covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega,
           guarantee := rfl, site := rfl }

/-- The approximate use is served by `fixed`. -/
def planApprox : Plan scale needApprox where
  chosen := fixed
  fit := { covers := fun _ h => h, guarantee := rfl, site := rfl }

/-- The small range is also served by `split`: the plan, not the need, says which one. -/
def planSmallSplit : Plan scale needSmall where
  chosen := split
  fit := { covers := fun a (h : a < 65536) => show a < 2 ^ 32 by omega,
           guarantee := rfl, site := rfl }

/-! ## Checking the plans -/

def proven (id : String) : Assurance.Claim :=
  { id, status := .proven, evidence := "", scope := "", premises := [], assumptions := [] }

/-- The claims of the three theorems above. -/
def claims : List Assurance.Claim :=
  [proven "scale.direct.realizes", proven "scale.split.realizes", proven "scale.fixed.realizes"]

theorem planFull_check : Plan.check claims [.rust, .wgsl] planFull = .ok () := rfl

theorem planSmall_check : Plan.check claims [.rust] planSmall = .ok () := rfl

theorem planApprox_check : Plan.check claims [.wgsl] planApprox = .ok () := rfl

/-! ## Generated code -/

model_frontend directModel from directImpl
model_frontend splitModel from splitImpl
model_frontend fixedModel from fixedImpl

def directLowering : Lowering wordConvention direct where
  model := directModel
  arity := fun _ => rfl
  agrees := directModel.denote_eq

def splitLowering : Lowering wordConvention split where
  model := splitModel
  arity := fun _ => rfl
  agrees := splitModel.denote_eq

def fixedLowering : Lowering wordConvention fixed where
  model := fixedModel
  arity := fun _ => rfl
  agrees := fixedModel.denote_eq

-- The printed code, computed by compiled code.
#guard (match Plan.toRust? claims [.rust, .wgsl] planFull splitLowering "scale" with
  | .ok f => f.print
  | .error _ => "refused") ==
  "pub fn scale(x: u32) -> u32 {\n    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)\n}"

#guard (match Plan.toRust? claims [.rust] planSmall directLowering "scale" with
  | .ok f => f.print
  | .error _ => "refused") == "pub fn scale(x: u32) -> u32 {\n    x.wrapping_mul(7u32) / 10u32\n}"

#guard (match Plan.toWgsl? claims [.wgsl] planApprox fixedLowering "scale" with
  | .ok f => f.print
  | .error _ => "refused") == "fn scale(x: u32) -> u32 {\n    return (x * 45875u) >> 16u;\n}"

/-- The Rust function of `planFull` returns the model's value on every word. -/
theorem planFull_rust_meets :
    ∃ f, Plan.toRust? claims [.rust, .wgsl] planFull splitLowering "scale" = .ok f ∧
      ∀ x : BitVec 32, ∃ w, f.eval [x] = some w ∧ w.toNat = scale x.toNat :=
  ⟨_, rfl, fun x => Plan.toRust?_meets (claims := claims) (available := [.rust, .wgsl]) planFull
    splitLowering "scale" rfl x x.isLt⟩

/-- The Rust function of `planSmall` returns the model's value on every word below `65536`. -/
theorem planSmall_rust_meets :
    ∃ f, Plan.toRust? claims [.rust] planSmall directLowering "scale" = .ok f ∧
      ∀ x : BitVec 32, x.toNat < 65536 →
        ∃ w, f.eval [x] = some w ∧ w.toNat = scale x.toNat :=
  ⟨_, rfl, fun x hx => Plan.toRust?_meets (claims := claims) (available := [.rust]) planSmall
    directLowering "scale" rfl x hx⟩

/-- The WGSL function of `planApprox` returns a value within `2` of the model's on every word
below `65536`. -/
theorem planApprox_wgsl_meets :
    ∃ f, Plan.toWgsl? claims [.wgsl] planApprox fixedLowering "scale" = .ok f ∧
      ∀ x : BitVec 32, x.toNat < 65536 →
        ∃ w, f.eval [x] = some w ∧
          w.toNat ≤ scale x.toNat + 2 ∧ scale x.toNat ≤ w.toNat + 2 :=
  ⟨_, rfl, fun x hx => Plan.toWgsl?_meets (claims := claims) (available := [.wgsl]) planApprox
    fixedLowering "scale" rfl x hx⟩

/-- **Non-vacuity.** A plan exists for the model, it passes the check, a function is generated
from it, and that function returns the model's value on an input: `scale 1000 = 700`. -/
theorem scale_plan_nonvacuous :
    Plan.check claims [.rust, .wgsl] planFull = .ok () ∧
      ∃ f, Plan.toRust? claims [.rust, .wgsl] planFull splitLowering "scale" = .ok f ∧
        f.eval [1000] = some 700 := by
  refine ⟨rfl, ?_⟩
  obtain ⟨f, hf, h⟩ := planFull_rust_meets
  obtain ⟨w, hw, hv⟩ := h 1000
  refine ⟨f, hf, ?_⟩
  rw [hw]
  congr 1
  exact BitVec.eq_of_toNat_eq (by simpa [scale] using hv)

end AssuranceReverify.Path.Examples
