import RealizationEvidence.DesignB

/-!
# The binary32 fixture of examples E2 and E4

Model: `third x`, the binary32 value nearest `x / 3` (ties to even), computed exactly from the
product's rational semantics, `Binary32.ofRat false (Binary32.units x) 3`. It does not use the
operation it checks. Implementation: `mulThird x = Binary32.mul x c` with `c = 0x3EAAAAAB`, the
binary32 nearest `1/3`. Both are Lean definitions over the product `Binary32`; no host float
is involved (E2a). The host forms (`hostThird`, `hostMulThird`) use Lean core `Float32`, which
compiled code runs as C `extern`s (E2b, E4).

Results are read through the order key of the product (`Evidentc.Backend.F32.key`), so
`Accuracy.within 1` is "within one representable step of the rounded reference". It equals
`Relation.boundedUlps 1` away from NaN only (`within_key_nan`, `Accuracy.lean`).
-/

namespace RealizationEvidence

open Evident.Computation Evident.Verification Evident.Numerics Evidentc Evidentc.Realization

def cThird : BitVec 32 := 0x3EAAAAAB
def three : BitVec 32 := 0x40400000

/-- The model: the binary32 value nearest `x / 3`, from the exact rational. -/
def third (x : BitVec 32) : BitVec 32 := Binary32.ofRat false (Binary32.units x) 3

/-- The implementation: multiply by the binary32 nearest `1/3`. -/
def mulThird (x : BitVec 32) : BitVec 32 := Binary32.mul x cThird

/-- The order key of the product, on a word. -/
def keyOf (w : BitVec 32) : Nat := Evidentc.Backend.F32.key w.toNat.toUInt32

/-- The distance of the product (`F32.ulpDist`), on words. -/
def stepsOf (a b : BitVec 32) : Nat := Evidentc.Backend.F32.ulpDist a.toNat.toUInt32 b.toNat.toUInt32

def f32Interface : Interface (BitVec 32) where
  ρ := BitVec 32
  σ := BitVec 32
  readIn := id
  readOut := keyOf

def f32Convention : Convention f32Interface where
  args := fun x => [x]
  read := fun w => w

def thirdModel (x : BitVec 32) : Nat := keyOf (third x)

def binadeLo : Nat := 0x3F800000
def binadeHi : Nat := 0x3FFFFFFF

/-- Every binary32 value in `[1, 2)`, within one step, in Rust. -/
def needBinade : Need Site (BitVec 32) where
  interface := f32Interface
  space := fun x => binadeLo ≤ x.toNat ∧ x.toNat ≤ binadeHi
  accuracy := .within 1
  sites := fun s => s == .rust

def boundsBinade : Bounds needBinade f32Convention where
  intervals := [⟨0x3F800000, 0x3FFFFFFF⟩]
  inside := fun x (h : binadeLo ≤ x.toNat ∧ x.toNat ≤ binadeHi) => by
    simp only [binadeLo, binadeHi] at h
    exact Examples.within_word x ⟨by omega, by omega⟩

def e2Claim : String := "third.mulThird.within1/exhaustive"

/-- E2a: the Lean-model implementation, as a candidate. -/
def e2aB : CandidateRealization Site thirdModel f32Interface where
  name := "mulThird"
  site := .rust
  subject := "lean-binary32: mulThird"
  claim := e2Claim
  domain := fun x => binadeLo ≤ x.toNat ∧ x.toNat ≤ binadeHi
  accuracy := .within 1
  impl := mulThird

/-! ## E2a-k: a kernel proof over the first 256 patterns of the binade -/

def within1b (a b : Nat) : Bool := decide (a ≤ b + 1) && decide (b ≤ a + 1)

def kernelCount : Nat := 256

theorem e2a_kernel_points : ∀ i < kernelCount,
    within1b (thirdModel (BitVec.ofNat 32 (binadeLo + i)))
      (keyOf (mulThird (BitVec.ofNat 32 (binadeLo + i)))) = true := by
  decide +kernel

/-- The statement of E2a on the subset, from the kernel check. -/
theorem e2a_subset_realizes :
    Realizes thirdModel id keyOf (fun x => binadeLo ≤ x.toNat ∧ x.toNat < binadeLo + kernelCount)
      (.within 1) mulThird := by
  refine ⟨fun a _ => ⟨a, rfl⟩, fun x hx => ?_⟩
  have hb := e2a_kernel_points (x.toNat - binadeLo) (by simp only [id] at hx; omega)
  have hx' : BitVec.ofNat 32 (binadeLo + (x.toNat - binadeLo)) = x := by
    apply BitVec.eq_of_toNat_eq
    simp only [id] at hx
    rw [BitVec.toNat_ofNat, Nat.add_sub_cancel' hx.1, Nat.mod_eq_of_lt x.isLt]
  rw [hx'] at hb
  simp only [within1b, Bool.and_eq_true, decide_eq_true_eq] at hb
  exact ⟨hb.2, hb.1⟩

/-- E2a-k as a candidate: the same implementation, stated on the subset. -/
def e2kB : CandidateRealization Site thirdModel f32Interface :=
  { e2aB with claim := "third.mulThird.within1/kernel",
              domain := fun x => binadeLo ≤ x.toNat ∧ x.toNat < binadeLo + kernelCount }

theorem e2kB_statement : e2kB.Statement := e2a_subset_realizes

/-! ## E2b: the host `Float32` forms -/

def hostThird (x : BitVec 32) : BitVec 32 :=
  ((Float32.ofBits x.toNat.toUInt32) / (Float32.ofBits three.toNat.toUInt32)).toBits.toBitVec

def hostMulThird (x : BitVec 32) : BitVec 32 :=
  ((Float32.ofBits x.toNat.toUInt32) * (Float32.ofBits cThird.toNat.toUInt32)).toBits.toBitVec

def envFloat32 : String := "env:float32-extern-matches-model"

/-- E2b: the host implementation, as a candidate. Its evidence is about the host. -/
def e2bB : CandidateRealization Site thirdModel f32Interface :=
  { e2aB with subject := "host-float32: mulThird", impl := hostMulThird }

end RealizationEvidence
