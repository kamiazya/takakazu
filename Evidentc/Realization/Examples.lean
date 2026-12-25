import Evidentc.Frontend.Reify
import Evidentc.Realization.Plan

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
choice, its site and the id of its claim (a realization names neither): `planFull` serves
the full range of a word with `split` (`direct` does not fit it,
`Negative.direct_not_fit_full`), `planSmall` serves `x < 65536` with `direct`, and
`planApprox` serves a use that accepts an error of `2`, on the other target, with `fixed`.

Each implementation is read by `model_frontend`, which gives its `Lowering` for the plain
convention (`wordConvention`) with the theorem `denote_eq` as the proof of `agrees`. The
bounds of each use on its one argument word are stated with their proof (`boundsFull`,
`boundsSmall`, `boundsApprox`). What is asked of the evidence is stated
beside the needs, as a request (`askProven`): the claim of the chosen realization, proven.
Code is generated with the request, the claims and the available sites, and only for a plan
that passes the check.

The claims (`claims`) are written as an issuer would write them: each names the claim id that
a plan states for its realization, the site and the full text of the function it is about
(`directRust`, `splitRust`, `fixedWgsl`), and the range of the parameter `x` on which it
holds. The check computes the subject it requires from the function it generates, so a plan
passes only when the text in the claim is the text that is printed.

What is checked by the kernel, and what is evaluated: the printer is not evaluated by the
kernel, so that a plan passes with `claims`, and the text that is printed, are evaluated
(`#guard`). `planFull_rust_meets`, `planSmall_rust_meets` and `planApprox_wgsl_meets` are
theorems for every list of claims and of sites: a function returned for the plan returns a
word that, as a number, relates to `scale x.toNat`. `scale_plan_nonvacuous` is a theorem
too: for the claim that the plan's requirement asks for (`ownClaim`, built from the term of
the generated function and not from its text), `planFull` passes the check, a function is
returned, and it returns the model's value on an input.
-/

namespace Evidentc.Realization.Examples

open Evidentc Evident.Computation Evident.Verification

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
  simp only [Accuracy.Holds, scale, directImpl, BitVec.toNat_udiv, BitVec.toNat_mul,
    BitVec.reduceToNat]
  omega

theorem split_realizes :
    Realizes scale BitVec.toNat BitVec.toNat (fun a => a < 2 ^ 32) .exact splitImpl := by
  refine ⟨representable, fun x _ => ?_⟩
  have := x.isLt
  have hq : x.toNat / 10 * 7 % 2 ^ 32 = x.toNat / 10 * 7 := Nat.mod_eq_of_lt (by omega)
  have hr : x.toNat % 10 * 7 % 2 ^ 32 = x.toNat % 10 * 7 := Nat.mod_eq_of_lt (by omega)
  simp only [Accuracy.Holds, scale, splitImpl, BitVec.toNat_add, BitVec.toNat_udiv,
    BitVec.toNat_umod, BitVec.toNat_mul, BitVec.reduceToNat, hq, hr]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem fixed_realizes :
    Realizes scale BitVec.toNat BitVec.toNat (fun a => a < 65536) (.within 2) fixedImpl := by
  refine ⟨fun a h => representable a (by omega), fun x h => ?_⟩
  have hw : x.toNat * 45875 % 2 ^ 32 = x.toNat * 45875 := Nat.mod_eq_of_lt (by omega)
  simp only [Accuracy.Holds, scale, fixedImpl, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.reduceToNat, Nat.shiftRight_eq_div_pow, hw]
  omega

/-! ## Realizations -/

def direct : Realization scale wordInterface where
  impl := { impl := directImpl, label := "direct" }
  contract := { domain := fun a => 7 * a < 2 ^ 32, accuracy := .exact }
  realizes := direct_realizes

def split : Realization scale wordInterface where
  impl := { impl := splitImpl, label := "split" }
  contract := { domain := fun a => a < 2 ^ 32, accuracy := .exact }
  realizes := split_realizes

def fixed : Realization scale wordInterface where
  impl := { impl := fixedImpl, label := "fixed" }
  contract := { domain := fun a => a < 65536, accuracy := .within 2 }
  realizes := fixed_realizes

/-! ## Needs and plans -/

/-- Every word, exactly, in Rust. -/
def needFull : Need Site Nat where
  interface := wordInterface
  space := fun a => a < 2 ^ 32
  accuracy := .exact
  sites := fun s => s == .rust

/-- Inputs below `65536`, exactly, in Rust. -/
def needSmall : Need Site Nat where
  interface := wordInterface
  space := fun a => a < 65536
  accuracy := .exact
  sites := fun s => s == .rust

/-- Inputs below `65536`, within `2`, in WGSL. -/
def needApprox : Need Site Nat where
  interface := wordInterface
  space := fun a => a < 65536
  accuracy := .within 2
  sites := fun s => s == .wgsl

/-- What the examples ask of the evidence: the claim of the chosen realization proven, and
nothing further. -/
def askProven : Request := { evidence := .proven, further := [] }

/-- The full range is served by `split`. -/
def planFull : Plan scale needFull where
  chosen := split
  site := .rust
  claim := "scale.split.realizes"
  fit := { covers := fun _ h => h, accuracy := rfl, site := rfl }

/-- The small range is served by `direct`. -/
def planSmall : Plan scale needSmall where
  chosen := direct
  site := .rust
  claim := "scale.direct.realizes"
  fit := { covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega,
           accuracy := rfl, site := rfl }

/-- The approximate use is served by `fixed`. -/
def planApprox : Plan scale needApprox where
  chosen := fixed
  site := .wgsl
  claim := "scale.fixed.realizes"
  fit := { covers := fun _ h => h, accuracy := rfl, site := rfl }

/-- The small range is also served by `split`: the plan, not the need, says which one. -/
def planSmallSplit : Plan scale needSmall where
  chosen := split
  site := .rust
  claim := "scale.split.realizes"
  fit := { covers := fun a (h : a < 65536) => show a < 2 ^ 32 by omega,
           accuracy := rfl, site := rfl }

/-! ## Lowerings and bounds -/

model_frontend directModel from directImpl
model_frontend splitModel from splitImpl
model_frontend fixedModel from fixedImpl

def directLowering : Lowering wordConvention direct.impl.impl where
  model := directModel
  arity := fun _ => rfl
  agrees := directModel.denote_eq

def splitLowering : Lowering wordConvention split.impl.impl where
  model := splitModel
  arity := fun _ => rfl
  agrees := splitModel.denote_eq

def fixedLowering : Lowering wordConvention fixed.impl.impl where
  model := fixedModel
  arity := fun _ => rfl
  agrees := fixedModel.denote_eq

/-- The one argument word of the plain convention is inside one interval. -/
theorem within_word {lo hi : Int} (x : BitVec 32) (h : lo ≤ x.toNat ∧ (x.toNat : Int) ≤ hi) :
    Within [⟨lo, hi⟩] (wordConvention.args x) :=
  ⟨h, trivial⟩

/-- Every word is passed. -/
def boundsFull : Bounds needFull wordConvention where
  intervals := [⟨0, 4294967295⟩]
  inside := fun x _ => within_word x ⟨by omega, by have := x.isLt; omega⟩

/-- The words below `65536` are passed. -/
def boundsSmall : Bounds needSmall wordConvention where
  intervals := [⟨0, 65535⟩]
  inside := fun x (h : x.toNat < 65536) => within_word x ⟨by omega, by omega⟩

/-- The words below `65536` are passed. -/
def boundsApprox : Bounds needApprox wordConvention where
  intervals := [⟨0, 65535⟩]
  inside := fun x (h : x.toNat < 65536) => within_word x ⟨by omega, by omega⟩

/-! ## Claims -/

/-- The text printed for `direct` in Rust under the name `scale`. -/
def directRust : String := "pub fn scale(x: u32) -> u32 {\n    x.wrapping_mul(7u32) / 10u32\n}"

/-- The text printed for `split` in Rust under the name `scale`. -/
def splitRust : String :=
  "pub fn scale(x: u32) -> u32 {\n    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)\n}"

/-- The text printed for `fixed` in WGSL under the name `scale`. -/
def fixedWgsl : String := "fn scale(x: u32) -> u32 {\n    return (x * 45875u) >> 16u;\n}"

/-- The inputs from `lo` to `hi` of the parameter `x`. -/
def inputs (lo hi : Int) : Assurance.Domain := ⟨[("x", ⟨lo, hi⟩)]⟩

/-- A proven claim with the id `id`, as an issuer writes it: about the text `code` at `site`,
for the parameter `x` from `lo` to `hi`. -/
def provenAbout (id : String) (site : Site) (code : String) (lo hi : Int) : Assurance.Claim :=
  { id, status := .proven, evidence := "", scope := "", premises := [], assumptions := [],
    subject := some (subject site code), domain := some (inputs lo hi) }

/-- The claims of the three theorems above, each about the text of its function and over the
inputs of its theorem: `direct` where `7 * x` does not wrap, `split` on every word, `fixed`
below `65536`. -/
def claims : List Assurance.Claim :=
  [provenAbout "scale.direct.realizes" .rust directRust 0 613566756,
   provenAbout "scale.split.realizes" .rust splitRust 0 4294967295,
   provenAbout "scale.fixed.realizes" .wgsl fixedWgsl 0 65535]

/-! ## Generated code -/

-- Each plan passes the check with `claims`, and the text that is printed is the text that
-- its claim is about. Evaluated by compiled code.
#guard (match Plan.toRust? askProven claims [.rust, .wgsl] planFull splitLowering boundsFull
    "scale" with
  | .ok f => f.print
  | .error _ => "refused") == splitRust

#guard (match Plan.toRust? askProven claims [.rust] planSmall directLowering boundsSmall
    "scale" with
  | .ok f => f.print
  | .error _ => "refused") == directRust

#guard (match Plan.toWgsl? askProven claims [.wgsl] planApprox fixedLowering boundsApprox
    "scale" with
  | .ok f => f.print
  | .error _ => "refused") == fixedWgsl

/-- A Rust function returned for `planFull` returns the model's value on every word, for
every request and every list of claims and of sites. -/
theorem planFull_rust_meets {req : Request} {claims : List Assurance.Claim}
    {available : List Site} {name : String} {f : Rust.U32FnDef}
    (h : Plan.toRust? req claims available planFull splitLowering boundsFull name = .ok f)
    (x : BitVec 32) : ∃ w, f.eval [x] = some w ∧ w.toNat = scale x.toNat :=
  Plan.toRust?_meets h x x.isLt

/-- A Rust function returned for `planSmall` returns the model's value on every word below
`65536`. -/
theorem planSmall_rust_meets {req : Request} {claims : List Assurance.Claim}
    {available : List Site} {name : String} {f : Rust.U32FnDef}
    (h : Plan.toRust? req claims available planSmall directLowering boundsSmall name = .ok f)
    (x : BitVec 32) (hx : x.toNat < 65536) : ∃ w, f.eval [x] = some w ∧ w.toNat = scale x.toNat :=
  Plan.toRust?_meets h x hx

/-- A WGSL function returned for `planApprox` returns a value within `2` of the model's on
every word below `65536`. -/
theorem planApprox_wgsl_meets {req : Request} {claims : List Assurance.Claim}
    {available : List Site} {name : String} {f : Wgsl.U32FnDef}
    (h : Plan.toWgsl? req claims available planApprox fixedLowering boundsApprox name = .ok f)
    (x : BitVec 32) (hx : x.toNat < 65536) :
    ∃ w, f.eval [x] = some w ∧ w.toNat ≤ scale x.toNat + 2 ∧ scale x.toNat ≤ w.toNat + 2 :=
  Plan.toWgsl?_meets h x hx

/-! ## The check can be passed -/

section OwnClaim

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-- The claim that the requirement of a plan asks for, proven and without an assumption: the
claim id that the plan states, about `code` at the plan's site, over the range of the bounds.
A fixture: its subject is the term of the generated function's text, not a text that an
issuer wrote, and nothing in the library issues claims. -/
def ownClaim (p : Plan m need) (l : Lowering conv p.chosen.impl.impl) (b : Bounds need conv)
    (code : Code) : Assurance.Claim :=
  { id := p.claim, status := .proven, evidence := "", scope := "", premises := [],
    assumptions := [], subject := some (subject p.site code.print),
    domain := some (l.range b.intervals) }

/-- **The check is not vacuous.** A plan whose function is generated, whose site is
available and whose range is well formed passes the check with the one claim that its
requirement asks for, at either level, when the request has no further requirement. -/
theorem check_ownClaim {req : Request} {p : Plan m need} {l : Lowering conv p.chosen.impl.impl}
    {b : Bounds need conv} {name : String} {code : Code} {available : List Site}
    (hcode : p.code? l name = .ok code) (hs : p.site ∈ available)
    (hwf : (l.range b.intervals).wellFormed = true) (hp : req.further = []) :
    Plan.check req [ownClaim p l b code] available p l b name = .ok code := by
  refine Plan.check_ok_iff.2 ⟨hcode, hs, Assurance.check_met_iff.2 fun r hr => ?_⟩
  have hr : r = p.claimRequirement req l b code := by simpa [Plan.requirements, hp] using hr
  subst hr
  have hle : req.evidence.toStatus ≤ Assurance.Status.proven := by
    generalize req.evidence = a
    cases a <;> decide
  exact ⟨⟨_, List.mem_singleton.2 rfl,
      ⟨⟨rfl, rfl⟩, Assurance.Requirement.covers_of_domain_eq rfl⟩, ⟨hle, rfl⟩,
      fun d hd _ _ => by rw [List.mem_singleton.1 hd]; exact ⟨hle, rfl⟩⟩,
    fun d hd hrf => by
      rw [List.mem_singleton.1 hd] at hrf
      exact Assurance.Status.noConfusion hrf.2.1,
    hwf, fun d hd _ => by rw [List.mem_singleton.1 hd]; exact hwf⟩

end OwnClaim

/-- **Non-vacuity.** A plan exists for the model, it passes the check with a claim about the
function generated for it, that function is returned, and it returns the model's value on an
input: `scale 1000 = 700`. -/
theorem scale_plan_nonvacuous :
    ∃ claims f,
      Plan.toRust? askProven claims [.rust, .wgsl] planFull splitLowering boundsFull "scale" =
        .ok f ∧ f.eval [1000] = some 700 := by
  obtain ⟨f, hcode⟩ : ∃ f, Plan.code? planFull splitLowering "scale" = .ok (.rust f) :=
    ⟨_, rfl⟩
  have hcheck :=
    check_ownClaim (req := askProven) (b := boundsFull) (available := [.rust, .wgsl]) hcode
    (by decide) (by decide) rfl
  have hf :
      Plan.toRust? askProven [ownClaim planFull splitLowering boundsFull (.rust f)] [.rust, .wgsl]
      planFull splitLowering boundsFull "scale" = .ok f := by
    unfold Plan.toRust?
    rw [hcheck]
  obtain ⟨w, hw, hv⟩ := planFull_rust_meets hf 1000
  refine ⟨_, f, hf, ?_⟩
  rw [hw]
  congr 1
  exact BitVec.eq_of_toNat_eq (by simpa [scale] using hv)

end Evidentc.Realization.Examples
