import Metamorphic.Relation
import OverflowPolicy.Kernel

/-!
# Symmetry, monotonicity and a round trip of u32 kernels

The kernels are programs of `experiments/overflow-policy`, used here, not redefined:
`u32_saturating_add` and `u32_wrapping_add` (`OverflowPolicy.u32SaturatingAdd`,
`OverflowPolicy.u32WrappingAdd`) and the saturating conversions `u32_to_i32_saturating` and
`i32_to_u32_saturating`, read as an encoder and a decoder. Their values on every argument are
theorems of that experiment (`OverflowPolicy.u32SaturatingAdd_eval` and its siblings), and the
relations below are proven from those theorems, in the numeric semantics of the kernels: u32
words (`BitVec 32`), compared as natural numbers.

* `comm`: swapping the two arguments gives the same output. Proven for both sums, on every pair
  of words (`satAdd_comm`, `wrapAdd_comm`).
* `mono`: with `a ≤ a'`, the output on `(a, b)` is at most the output on `(a', b)`. Proven for
  the saturating sum on every test case (`satAdd_mono`). The wrapping sum has it only under the
  further precondition that `a' + b` does not overflow (`wrapAdd_mono`); outside that
  precondition it fails at `(1, 2^32 - 1, 1)` (`wrapAdd_mono_needs_pre`). The precondition is
  sufficient; it is not the weakest one (`wrapAdd_mono_pre_not_weakest`).
* `roundTrip`: decoding the encoded word gives the word back. For this pair it holds if and only
  if the word is below `2^31` (`roundTrip_check_iff`), which is the precondition.

`targets_hold` carries every one of these properties to the Rust and WGSL ASTs that the
generator prints, through the checked lowerings of the evidentc library, and
`targets_roundTrip_iff` the exact domain of the round trip. The monotonicity needs the order of
its test case: on `(2, 1, 0)`, with `a > c`, the saturating sum fails the relation
(`satAdd_mono_needs_order`).
-/

namespace Metamorphic

open Evidentc Evidentc.Ir OverflowPolicy

/-- A u32 word. -/
abbrev W := BitVec 32

/-- A kernel of u32 words: a list of arguments to a result, if there is one. -/
abbrev Fn := List W → Option W

/-- Both executions returned a value, and the two values are equal. -/
def sameValue (y z : Option W) : Bool := y.isSome && y == z

/-- Both executions returned a value, and the first is at most the second, as natural numbers. -/
def valueLe : Option W → Option W → Bool
  | some u, some v => decide (u.toNat ≤ v.toNat)
  | _, _ => false

/-- Symmetry: the test case `(a, b)`, the source input `[a, b]`, the follow-up input `[b, a]`,
equal outputs. No precondition. -/
def comm : Spec (W × W) (List W) (Option W) (List W) (Option W) where
  pre _ := true
  source i := [i.1, i.2]
  followUp i _ := [i.2, i.1]
  rel _ := sameValue

/-- Monotonicity in the first argument: the test case `(a, a', b)` with `a ≤ a'` and the further
precondition `extra`, the source input `[a, b]`, the follow-up input `[a', b]`, and the source
output at most the follow-up output. -/
def mono (extra : W × W × W → Bool) : Spec (W × W × W) (List W) (Option W) (List W) (Option W) where
  pre i := decide (i.1.toNat ≤ i.2.1.toNat) && extra i
  source i := [i.1, i.2.2]
  followUp i _ := [i.2.1, i.2.2]
  rel _ := valueLe

/-- No further precondition. -/
def always : W × W × W → Bool := fun _ => true

/-- The follow-up sum `a' + b` of the test case `(a, a', b)` does not overflow. -/
def noOverflow : W × W × W → Bool := fun i => decide (i.2.1.toNat + i.2.2.toNat < 2 ^ 32)

/-- Round trip: the test case `x` below `2^31`, the source input `[x]` of the encoder, the
follow-up input of the decoder the encoder's output, and the decoder's output equal to `x`. -/
def roundTrip : Spec W (List W) (Option W) (List W) (Option W) where
  pre x := decide (x.toNat < 2 ^ 31)
  source x := [x]
  followUp _ y := y.toList
  rel x _ z := z == some x

/-! ## The kernels -/

def satAdd : Fn := u32SaturatingAdd.eval
def wrapAdd : Fn := u32WrappingAdd.eval
def encode : Fn := u32ToI32Saturating.eval
def decode : Fn := i32ToU32Saturating.eval

theorem satAdd_toNat (a b : W) :
    satAdd [a, b] = some (BitVec.ofNat 32 (min (a.toNat + b.toNat) (2 ^ 32 - 1))) :=
  u32SaturatingAdd_eval a b

theorem wrapAdd_toNat (a b : W) :
    wrapAdd [a, b] = some (BitVec.ofNat 32 ((a.toNat + b.toNat) % 2 ^ 32)) :=
  u32WrappingAdd_eval a b

/-- The encoder returns a word, `x` itself below `2^31` and `2^31 - 1` from there on. -/
theorem encode_eq (x : W) :
    encode [x] = some (if x.toNat < 2 ^ 31 then x else BitVec.ofNat 32 (2 ^ 31 - 1)) := by
  have h := u32ToI32Saturating_eval x
  unfold encode
  cases he : u32ToI32Saturating.eval [x] with
  | none => rw [he] at h; cases h
  | some y =>
    rw [he, Option.map_some', Option.some.injEq] at h
    simp only [U32.toI32Saturating, Nat.min_def, Int.ofNat_eq_coe] at h
    congr 1
    apply BitVec.eq_of_toInt_eq
    rw [h]
    have hx := x.isLt
    split
    · rw [if_pos (by omega), BitVec.toInt_eq_toNat_cond]; split <;> omega
    · rw [if_neg (by omega)]; decide

/-- The decoder returns a word, `y` itself below `2^31` and `0` from there on. -/
theorem decode_eq (y : W) : decode [y] = some (if y.toNat < 2 ^ 31 then y else 0) := by
  have h := i32ToU32Saturating_eval y
  unfold decode
  cases he : i32ToU32Saturating.eval [y] with
  | none => rw [he] at h; cases h
  | some z =>
    rw [he, Option.map_some', Option.some.injEq] at h
    simp only [I32.toU32Saturating] at h
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [h, BitVec.toInt_eq_toNat_cond]
    have hy := y.isLt
    split
    · rw [if_pos (by omega)]; omega
    · rw [if_neg (by omega)]; simp; omega

/-! ## Symmetry -/

theorem satAdd_comm : comm.Holds satAdd satAdd := by
  intro i _
  simp only [Spec.check, comm, sameValue, satAdd_toNat, Nat.add_comm i.2.toNat, Option.isSome_some,
    beq_self_eq_true, Bool.and_self]

theorem wrapAdd_comm : comm.Holds wrapAdd wrapAdd := by
  intro i _
  simp only [Spec.check, comm, sameValue, wrapAdd_toNat, Nat.add_comm i.2.toNat, Option.isSome_some,
    beq_self_eq_true, Bool.and_self]

/-! ## Monotonicity -/

theorem satAdd_mono : (mono always).Holds satAdd satAdd := by
  intro i h
  simp only [mono, always, Bool.and_true, decide_eq_true_eq] at h
  have h1 := i.1.isLt
  have h2 := i.2.1.isLt
  have h3 := i.2.2.isLt
  simp only [Spec.check, mono, valueLe, satAdd_toNat, decide_eq_true_eq, BitVec.toNat_ofNat,
    Nat.min_def]
  split <;> split <;> omega

theorem wrapAdd_mono : (mono noOverflow).Holds wrapAdd wrapAdd := by
  intro i h
  simp only [mono, noOverflow, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Spec.check, mono, valueLe, wrapAdd_toNat, decide_eq_true_eq, BitVec.toNat_ofNat,
    Nat.mod_mod]
  omega

/-- **The precondition is needed.** The test case `(1, 2^32 - 1, 1)` has `a ≤ a'`, its follow-up
sum overflows, and the wrapping sum fails the relation on it: `1 + 1 = 2` and
`(2^32 - 1) + 1 = 0`. -/
theorem wrapAdd_mono_needs_pre :
    (mono always).pre (1, 0xFFFFFFFF, 1) = true ∧ noOverflow (1, 0xFFFFFFFF, 1) = false ∧
      wrapAdd [1, 1] = some 2 ∧ wrapAdd [0xFFFFFFFF, 1] = some 0 ∧
      (mono always).check wrapAdd wrapAdd (1, 0xFFFFFFFF, 1) = false := by
  simp only [Spec.check, mono, wrapAdd_toNat]
  decide

/-- **The order of the test case is needed.** The test case `(2, 1, 0)` has `a > c`, and the
saturating sum fails the relation on it: `2 + 0 = 2` and `1 + 0 = 1`. -/
theorem satAdd_mono_needs_order :
    (mono always).pre (2, 1, 0) = false ∧ satAdd [2, 0] = some 2 ∧ satAdd [1, 0] = some 1 ∧
      (mono always).check satAdd satAdd (2, 1, 0) = false := by
  simp only [Spec.check, mono, satAdd_toNat]
  decide

/-- The precondition is not the weakest one: on `(2^32 - 1, 2^32 - 1, 1)` the follow-up sum
overflows and the relation holds, both outputs being `0`. -/
theorem wrapAdd_mono_pre_not_weakest :
    noOverflow (0xFFFFFFFF, 0xFFFFFFFF, 1) = false ∧
      (mono always).check wrapAdd wrapAdd (0xFFFFFFFF, 0xFFFFFFFF, 1) = true := by
  simp only [Spec.check, mono, wrapAdd_toNat]
  decide

/-! ## Round trip -/

/-- **The domain of the round trip, exactly**: decoding the encoded word gives the word back if
and only if the word is below `2^31`. -/
theorem roundTrip_check_iff (x : W) : roundTrip.check encode decode x = true ↔ x.toNat < 2 ^ 31 := by
  have hx := x.isLt
  simp only [Spec.check, roundTrip, encode_eq, Option.toList_some, decode_eq, beq_iff_eq,
    Option.some.injEq]
  by_cases h : x.toNat < 2 ^ 31
  · simp only [if_pos h]
    exact ⟨fun _ => h, fun _ => trivial⟩
  · simp only [if_neg h, BitVec.toNat_ofNat]
    refine ⟨fun he => ?_, fun h' => absurd h' h⟩
    rw [if_pos (by decide)] at he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat] at this
    omega

theorem roundTrip_holds : roundTrip.Holds encode decode := by
  intro x h
  exact (roundTrip_check_iff x).2 (by simpa [roundTrip] using h)

/-- Outside the precondition the round trip fails on the first word, `2^31`, which the encoder
maps to `2^31 - 1`. -/
theorem roundTrip_needs_pre :
    roundTrip.pre 0x80000000 = false ∧ encode [0x80000000] = some 0x7FFFFFFF ∧
      roundTrip.check encode decode 0x80000000 = false := by
  refine ⟨by decide, by rw [encode_eq]; decide, ?_⟩
  have := roundTrip_check_iff 0x80000000
  cases h : roundTrip.check encode decode 0x80000000
  · rfl
  · exact absurd (this.1 h) (by decide)

/-! ## The Rust and WGSL ASTs -/

/-- The names of the emitted functions. -/
def satName : String := "u32_saturating_add"
def wrapName : String := "u32_wrapping_add"
def encodeName : String := "u32_to_i32_saturating"
def decodeName : String := "i32_to_u32_saturating"

/-- The functions of one u32 result that the generator prints, by name. -/
def u32Fns : List (String × Program) := [
  (satName, u32SaturatingAdd), (wrapName, u32WrappingAdd),
  (encodeName, u32ToI32Saturating), (decodeName, i32ToU32Saturating)]

theorem rustOf_eval (name : String) (p : Program) (h : p.checked = true) :
    (rustOf name p).eval = p.eval := funext (rust_eval name p h)

theorem wgslOf_eval (name : String) (p : Program) (h : p.checked = true) :
    (wgslOf name p).eval = p.eval := funext (wgsl_eval name p h)

/-- **The relations hold of the emitted ASTs**: the Rust and WGSL ASTs of the four functions
satisfy the five specifications on every test case that satisfies the precondition. -/
theorem targets_hold :
    (comm.Holds (rustOf satName u32SaturatingAdd).eval (rustOf satName u32SaturatingAdd).eval ∧
      comm.Holds (wgslOf satName u32SaturatingAdd).eval (wgslOf satName u32SaturatingAdd).eval) ∧
    (comm.Holds (rustOf wrapName u32WrappingAdd).eval (rustOf wrapName u32WrappingAdd).eval ∧
      comm.Holds (wgslOf wrapName u32WrappingAdd).eval (wgslOf wrapName u32WrappingAdd).eval) ∧
    ((mono always).Holds (rustOf satName u32SaturatingAdd).eval
        (rustOf satName u32SaturatingAdd).eval ∧
      (mono always).Holds (wgslOf satName u32SaturatingAdd).eval
        (wgslOf satName u32SaturatingAdd).eval) ∧
    ((mono noOverflow).Holds (rustOf wrapName u32WrappingAdd).eval
        (rustOf wrapName u32WrappingAdd).eval ∧
      (mono noOverflow).Holds (wgslOf wrapName u32WrappingAdd).eval
        (wgslOf wrapName u32WrappingAdd).eval) ∧
    (roundTrip.Holds (rustOf encodeName u32ToI32Saturating).eval
        (rustOf decodeName i32ToU32Saturating).eval ∧
      roundTrip.Holds (wgslOf encodeName u32ToI32Saturating).eval
        (wgslOf decodeName i32ToU32Saturating).eval) := by
  have hc := programs_checked
  rw [rustOf_eval _ _ hc.1, wgslOf_eval _ _ hc.1, rustOf_eval _ _ hc.2.1, wgslOf_eval _ _ hc.2.1,
    rustOf_eval _ _ hc.2.2.2.2.2.2.2.1, wgslOf_eval _ _ hc.2.2.2.2.2.2.2.1,
    rustOf_eval _ _ hc.2.2.2.2.2.2.2.2.1, wgslOf_eval _ _ hc.2.2.2.2.2.2.2.2.1]
  exact ⟨⟨satAdd_comm, satAdd_comm⟩, ⟨wrapAdd_comm, wrapAdd_comm⟩, ⟨satAdd_mono, satAdd_mono⟩,
    ⟨wrapAdd_mono, wrapAdd_mono⟩, ⟨roundTrip_holds, roundTrip_holds⟩⟩

/-- **The domain of the round trip of the emitted ASTs, exactly**: for the Rust ASTs and for
the WGSL ASTs of the encoder and the decoder, decoding the encoded word gives the word back if
and only if the word is below `2^31`. -/
theorem targets_roundTrip_iff (x : W) :
    (roundTrip.check (rustOf encodeName u32ToI32Saturating).eval
        (rustOf decodeName i32ToU32Saturating).eval x = true ↔ x.toNat < 2 ^ 31) ∧
    (roundTrip.check (wgslOf encodeName u32ToI32Saturating).eval
        (wgslOf decodeName i32ToU32Saturating).eval x = true ↔ x.toNat < 2 ^ 31) := by
  have hc := programs_checked
  rw [rustOf_eval _ _ hc.2.2.2.2.2.2.2.1, wgslOf_eval _ _ hc.2.2.2.2.2.2.2.1,
    rustOf_eval _ _ hc.2.2.2.2.2.2.2.2.1, wgslOf_eval _ _ hc.2.2.2.2.2.2.2.2.1]
  exact ⟨roundTrip_check_iff x, roundTrip_check_iff x⟩

/-- No `+` of the four WGSL ASTs is a const-expression. -/
theorem wgsl_noConstArith : ∀ np ∈ u32Fns, (wgslOf np.1 np.2).noConstArith = true := by
  have hc := programs_checked
  intro np h
  simp only [u32Fns, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact OverflowPolicy.wgsl_noConstArith _ _ hc.2.1
  · exact OverflowPolicy.wgsl_noConstArith _ _ hc.1
  · exact OverflowPolicy.wgsl_noConstArith _ _ hc.2.2.2.2.2.2.2.1
  · exact OverflowPolicy.wgsl_noConstArith _ _ hc.2.2.2.2.2.2.2.2.1

end Metamorphic
