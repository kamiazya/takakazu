import ExactSum.Policy
import ExactSum.Round

/-!
# The bounded accumulator: ten 32-bit words

The accumulator of code holds the exact sum in a fixed number of 32-bit words: `limbCount = 10`
words, least significant first, the two's complement of the sum modulo `2^320`, and the five
flags of `Acc`.

* **Words.** `val` reads words as a natural number. `addWords` adds two lists of words with a
  carry from each word to the next, as the code does, and drops the carry out of the last word:
  it is the sum modulo `2^(32 n)` (`val_addWords`, `addWords_toWords`).
* **Homomorphism.** `Bounded.ofAcc` maps the unbounded accumulator to the bounded one (the sum
  modulo `2^320`). It commutes with adding accumulators (`Bounded.ofAcc_add`), so the bounded
  accumulator of a list is the image of the unbounded one, whatever the number of inputs
  (`Bounded.ofList_eq`): permutation and partition invariance carry over without a bound
  (`Bounded.ofList_perm`, `Tree.reduceBounded_eq`).
* **Capacity.** A finite binary32 value has fewer than `2^277` units (`units_lt`), so the
  exact sum of at most `2^42` inputs lies in `[-2^319, 2^319)`, where the two's complement in
  320 bits reads it back exactly (`capacity`).
* **Final rounding.** `Bounded.round` decodes the words, applies the policy and rounds with the
  round bit and the sticky bit (`roundBits`); for at most `2^42` inputs it is `reproSum`
  (`Bounded.round_ofList`, `Tree.reduceBounded_perm`). Beyond the capacity the words wrap:
  `2^43` copies of the largest finite value give a negative result where the policy is `+∞`
  (`overflow_beyond_capacity`). `2^42` suffices; it is not the largest count that cannot wrap
(about `2^42 + 2^18`), and nothing is proven between `2^42` and `2^43`.

## Searched before writing

Lean core v4.19.0 (`Init/Data/BitVec`) has two's complement on fixed widths: `BitVec.ofInt`,
`BitVec.toInt`, `BitVec.toInt_ofInt` (`Int.bmod`) and `BitVec.toInt_eq_toNat_cond`. The sum
modulo `2^320` and its signed reading are those: `encode i` is `(BitVec.ofInt 320 i).toNat`
(`encode_eq_ofInt`), and `decode` of ten 32-bit words is `BitVec.toInt` of their value
(`decode_eq_toInt`). The accumulator is still kept as a list of 32-bit words with its own
carry chain (`addCarry`, `addWords`), because that is the state and the addition of the Rust
and WGSL prototypes, word by word; Lean core states `BitVec` addition on the whole width, not
on words. A search of Lean core and Std (v4.19.0) for a multi-word (limb) natural number with
a carry chain found none: `BitVec.carry` and `BitVec.adc` (`Init/Data/BitVec/Bitblast.lean`)
are the carry of one bit, for bit-blasting, not of a word; `Nat.toDigits` gives digits as
characters; `BitVec.extractLsb'` takes one slice of a `BitVec`. `val`, `toWords` and
`addCarry` follow core's naming. mathlib is not used (see the module documentation of
`Evidentc.Binary32` for why the shared library avoids it).

This module depends on Lean core and the shared evidentc library only.
-/

namespace ExactSum

open Evidentc Evidentc.Binary32

-- Powers of two up to `2^320` appear in statements; evaluate them as literals, as
-- experiments/binary32-real does.
set_option exponentiation.threshold 512

/-! ## Words -/

/-- The number of 32-bit words of the bounded accumulator. -/
def limbCount : Nat := 10

/-- The value of a list of words, least significant first. -/
def val : List Nat → Nat
  | [] => 0
  | a :: as => a + 2 ^ 32 * val as

/-- The lowest `n` words of `v`, least significant first. -/
def toWords : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => v % 2 ^ 32 :: toWords n (v / 2 ^ 32)

/-- Every element is a 32-bit word. -/
def Words (l : List Nat) : Prop := ∀ w ∈ l, w < 2 ^ 32

theorem pow_succ_words (n : Nat) : 2 ^ (32 * (n + 1)) = 2 ^ 32 * 2 ^ (32 * n) := by
  rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]

theorem val_toWords (n v : Nat) : val (toWords n v) = v % 2 ^ (32 * n) := by
  induction n generalizing v with
  | zero => simp [toWords, val, Nat.mod_one]
  | succ n ih => rw [toWords, val, ih, pow_succ_words, Nat.mod_mul]

theorem length_toWords (n v : Nat) : (toWords n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [toWords, ih]

theorem words_toWords (n v : Nat) : Words (toWords n v) := by
  induction n generalizing v with
  | zero => simp [toWords, Words]
  | succ n ih =>
    intro w hw
    simp only [toWords, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact Nat.mod_lt _ (by decide)
    · exact ih _ w hw

theorem val_lt (l : List Nat) (h : Words l) : val l < 2 ^ (32 * l.length) := by
  induction l with
  | nil => simp [val]
  | cons a as ih =>
    have ha : a < 2 ^ 32 := h a (List.mem_cons_self ..)
    have := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    rw [val, List.length_cons, pow_succ_words]
    have : 2 ^ 32 * val as + 2 ^ 32 ≤ 2 ^ 32 * 2 ^ (32 * as.length) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ this
    omega

/-- Words read back: `n` words are the words of their value. -/
theorem toWords_val (l : List Nat) (h : Words l) : toWords l.length (val l) = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha : a < 2 ^ 32 := h a (List.mem_cons_self ..)
    have e1 : (a + 2 ^ 32 * val as) % 2 ^ 32 = a := by omega
    have e2 : (a + 2 ^ 32 * val as) / 2 ^ 32 = val as := by omega
    simp only [List.length_cons, toWords, val, e1, e2, ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]

/-- Word-by-word addition with a carry, as code adds two accumulators: the words of the sum and
the carry out of the last word. -/
def addCarry : List Nat → List Nat → Nat → List Nat × Nat
  | a :: as, b :: bs, c =>
    let t := a + b + c
    let r := addCarry as bs (t / 2 ^ 32)
    (t % 2 ^ 32 :: r.1, r.2)
  | _, _, c => ([], c)

theorem addCarry_spec (a b : List Nat) (c : Nat) (h : a.length = b.length) :
    val (addCarry a b c).1 + 2 ^ (32 * a.length) * (addCarry a b c).2 = val a + val b + c := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all [addCarry, val]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have := ih ys ((x + y + c) / 2 ^ 32) h
      simp only [addCarry, val, List.length_cons, pow_succ_words]
      have hd := Nat.mod_add_div (x + y + c) (2 ^ 32)
      rw [Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, this]
      omega

theorem words_addCarry (a b : List Nat) (c : Nat) : Words (addCarry a b c).1 := by
  induction a generalizing b c with
  | nil => simp [addCarry, Words]
  | cons x xs ih =>
    cases b with
    | nil => simp [addCarry, Words]
    | cons y ys =>
      intro w hw
      simp only [addCarry, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact Nat.mod_lt _ (by decide)
      · exact ih ys _ w hw

theorem length_addCarry (a b : List Nat) (c : Nat) (h : a.length = b.length) :
    (addCarry a b c).1.length = a.length := by
  induction a generalizing b c with
  | nil => simp [addCarry]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys => simp_all [addCarry]

/-- The words of the sum of two accumulators, the last carry dropped. -/
def addWords (a b : List Nat) : List Nat := (addCarry a b 0).1

/-- Adding words is adding their values modulo `2^(32 n)`. -/
theorem val_addWords (a b : List Nat) (h : a.length = b.length) :
    val (addWords a b) = (val a + val b) % 2 ^ (32 * a.length) := by
  have hs := addCarry_spec a b 0 h
  have hl := val_lt _ (words_addCarry a b 0)
  rw [length_addCarry a b 0 h] at hl
  rw [Nat.add_zero] at hs
  unfold addWords
  rw [← hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]

/-- The words of `v` depend only on `v` modulo `2^(32 n)`. -/
theorem toWords_mod (n v : Nat) : toWords n (v % 2 ^ (32 * n)) = toWords n v := by
  have := toWords_val _ (words_toWords n v)
  rw [length_toWords, val_toWords] at this
  exact this

theorem addWords_toWords (n u v : Nat) :
    addWords (toWords n u) (toWords n v) = toWords n (u + v) := by
  have hl : (toWords n u).length = (toWords n v).length := by simp [length_toWords]
  have hw := toWords_val _ (words_addCarry (toWords n u) (toWords n v) 0)
  rw [length_addCarry _ _ 0 hl, length_toWords] at hw
  have hv := val_addWords (toWords n u) (toWords n v) hl
  unfold addWords at hv ⊢
  rw [← hw, hv, val_toWords, val_toWords, length_toWords, ← Nat.add_mod, toWords_mod]

/-! ## Two's complement in 320 bits -/

/-- Half the modulus of the words: the 320-bit two's complement holds `[-half, half)`. -/
def half : Nat := 2 ^ 319

theorem modulus_eq : 2 ^ (32 * limbCount) = 2 * half := by
  rw [show 32 * limbCount = 319 + 1 from rfl, Nat.pow_succ, Nat.mul_comm, half]

theorem half_pos : 0 < half := Nat.pow_pos (by decide)

/-- The two's complement of `i` in `32 * limbCount = 320` bits, as a natural number. -/
def encode (i : Int) : Nat := (i % ((2 * half : Nat) : Int)).toNat

/-- The integer that 320-bit words hold in two's complement. -/
def decode (ws : List Nat) : Int :=
  if val ws < half then (val ws : Int) else (val ws : Int) - ((2 * half : Nat) : Int)

theorem encode_cast (i : Int) : (encode i : Int) = i % ((2 * half : Nat) : Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := half_pos; omega))

theorem encode_lt (i : Int) : encode i < 2 * half := by
  have h := Int.emod_lt_of_pos i (by have := half_pos; omega : (0 : Int) < ((2 * half : Nat) : Int))
  have := encode_cast i
  omega

theorem encode_add (i j : Int) : (encode i + encode j) % (2 * half) = encode (i + j) := by
  apply Int.ofNat.inj
  have h1 := encode_cast i
  have h2 := encode_cast j
  have h3 := encode_cast (i + j)
  simp only [Int.ofNat_eq_coe, Int.natCast_emod, Int.natCast_add] at h1 h2 h3 ⊢
  rw [h1, h2, h3, ← Int.add_emod]

theorem decode_encode (i : Int) (h1 : -(half : Int) ≤ i) (h2 : i < half) :
    decode (toWords limbCount (encode i)) = i := by
  unfold decode
  rw [val_toWords, modulus_eq, Nat.mod_eq_of_lt (encode_lt i)]
  have hc := encode_cast i
  by_cases hn : i < 0
  · have : i % ((2 * half : Nat) : Int) = i + ((2 * half : Nat) : Int) := by
      rw [← Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [this] at hc
    rw [if_neg (by omega)]
    omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega)] at hc
    rw [if_pos (by omega)]
    omega

/-- The two's complement encoding is Lean core's `BitVec.ofInt 320`. -/
theorem encode_eq_ofInt (i : Int) : encode i = (BitVec.ofInt 320 i).toNat := by
  rw [BitVec.toNat_ofInt, encode, show 2 * half = 2 ^ 320 by rw [half]]

/-- Ten 32-bit words read in two's complement are Lean core's `BitVec.toInt` of their value
as a `BitVec 320`. -/
theorem decode_eq_toInt (ws : List Nat) (hw : Words ws) (hl : ws.length = limbCount) :
    decode ws = (BitVec.ofNat 320 (val ws)).toInt := by
  have hv := val_lt ws hw
  rw [hl, modulus_eq] at hv
  have h320 : (2 : Nat) ^ 320 = 2 * half := by rw [half]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, h320, Nat.mod_eq_of_lt hv, decode]
  by_cases h : val ws < half
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

/-! ## The bounded accumulator -/

/-- The bounded accumulator: `limbCount` words holding the exact sum in two's complement
modulo `2^320`, and the flags of `Acc`. -/
structure Bounded where
  words : List Nat
  hasNaN : Bool
  posInf : Bool
  negInf : Bool
  seen : Bool
  nonNegZero : Bool
deriving DecidableEq, Repr

namespace Bounded

/-- The bounded image of an accumulator. -/
def ofAcc (a : Acc) : Bounded :=
  ⟨toWords limbCount (encode a.sum), a.hasNaN, a.posInf, a.negInf, a.seen, a.nonNegZero⟩

/-- The bounded accumulator of no input: ten zero words. -/
def zero : Bounded := ofAcc Acc.zero

/-- The bounded accumulator of one input, from the integer value of the input. -/
def single (x : BitVec 32) : Bounded := ofAcc (Acc.single x)

/-- Adding two bounded accumulators: the words with a carry chain, the flags or-ed. -/
def add (a b : Bounded) : Bounded :=
  ⟨addWords a.words b.words, a.hasNaN || b.hasNaN, a.posInf || b.posInf, a.negInf || b.negInf,
    a.seen || b.seen, a.nonNegZero || b.nonNegZero⟩

/-- The bounded accumulator of a list, input by input. -/
def ofList (xs : List (BitVec 32)) : Bounded := xs.foldr (fun x b => (single x).add b) zero

/-- The final rounding of code: the policy on the flags, the words decoded from two's
complement, and the magnitude rounded with the round bit and the sticky bit. -/
def round (b : Bounded) : BitVec 32 :=
  if b.hasNaN || (b.posInf && b.negInf) then nan
  else if b.posInf then inf false
  else if b.negInf then inf true
  else if decode b.words = 0 then Binary32.zero (b.seen && !b.nonNegZero)
  else signed (decide (decode b.words < 0)) (roundBits (decode b.words).natAbs)

theorem ofAcc_add (a b : Acc) : (ofAcc a).add (ofAcc b) = ofAcc (a.add b) := by
  simp only [ofAcc, add, Acc.add, addWords_toWords, Bounded.mk.injEq, and_true]
  rw [← toWords_mod, modulus_eq, encode_add]

/-- The bounded accumulator of a list is the bounded image of the exact one, for any number
of inputs. -/
theorem ofList_eq (xs : List (BitVec 32)) : ofList xs = ofAcc (Acc.ofList xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [ofList, List.foldr_cons, ← ofList, ih, Acc.ofList_cons, single, ofAcc_add]

/-- Permutation invariance of the bounded accumulator, for any number of inputs. -/
theorem ofList_perm {xs ys : List (BitVec 32)} (h : xs.Perm ys) : ofList xs = ofList ys := by
  rw [ofList_eq, ofList_eq, Acc.ofList_perm h]

end Bounded

/-! ## Capacity -/

/-- A finite binary32 value has fewer than `2^277` units of `2^-149`. -/
theorem units_lt {x : BitVec 32} (h : isFinite x = true) : units x < 2 ^ 277 := by
  have he := expField_lt x
  have hf := fracField_lt x
  simp only [isFinite, bne_iff_ne, ne_eq] at h
  unfold units
  split
  · omega
  · have hp : 2 ^ (expField x - 1) ≤ 2 ^ 253 := Nat.pow_le_pow_right (by decide) (by omega)
    calc (2 ^ 23 + fracField x) * 2 ^ (expField x - 1) < 2 ^ 24 * 2 ^ 253 :=
          Nat.mul_lt_mul_of_lt_of_le (by omega) hp (Nat.pow_pos (by decide))
      _ = 2 ^ 277 := by rw [← Nat.pow_add]

theorem natAbs_value_lt (x : BitVec 32) : (value x).natAbs < 2 ^ 277 := by
  unfold value
  split
  · next h =>
    have := units_lt h
    unfold signedUnits; split <;> simp <;> omega
  · simp [Nat.pow_pos]

theorem natAbs_exactUnits_le (xs : List (BitVec 32)) :
    (exactUnits xs).natAbs ≤ xs.length * (2 ^ 277 - 1) := by
  induction xs with
  | nil => simp [exactUnits]
  | cons x xs ih =>
    simp only [exactUnits, List.map_cons, List.sum_cons, List.length_cons] at *
    have := natAbs_value_lt x
    have := Int.natAbs_add_le (value x) (xs.map value).sum
    rw [Nat.succ_mul]
    omega

/-- Capacity: for at most `2^42` inputs, the words of the bounded accumulator, read as a
320-bit two's complement integer, are the exact sum of the finite inputs. -/
theorem capacity (xs : List (BitVec 32)) (h : xs.length ≤ 2 ^ 42) :
    decode (Bounded.ofList xs).words = exactUnits xs := by
  rw [Bounded.ofList_eq, Bounded.ofAcc, Acc.sum_ofList]
  have hb := natAbs_exactUnits_le xs
  have : xs.length * (2 ^ 277 - 1) < half := by
    calc xs.length * (2 ^ 277 - 1) ≤ 2 ^ 42 * (2 ^ 277 - 1) := Nat.mul_le_mul_right _ h
      _ < 2 ^ 42 * 2 ^ 277 :=
          Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.pow_pos (by decide)) Nat.one_pos)
            (Nat.pow_pos (by decide))
      _ = half := by rw [half, ← Nat.pow_add]
  apply decode_encode <;> omega

/-- Final rounding of the bounded accumulator: for at most `2^42` inputs, the round-bit and
sticky-bit rounding of the decoded words is the policy `reproSum`, in every order. -/
theorem Bounded.round_ofList (xs : List (BitVec 32)) (h : xs.length ≤ 2 ^ 42) :
    (Bounded.ofList xs).round = reproSum xs := by
  rw [← Acc.round_ofList]
  have hc := capacity xs h
  rw [← Acc.sum_ofList] at hc
  unfold Bounded.round Acc.round
  rw [hc, roundBits_eq]
  simp only [Bounded.ofList_eq, Bounded.ofAcc]
  rfl

/-- The bounded accumulator of a reduction tree: each leaf accumulated in words, each node
adding words with a carry chain. -/
def Tree.reduceBounded : Tree → Bounded
  | .leaf xs => Bounded.ofList xs
  | .node l r => (reduceBounded l).add (reduceBounded r)

theorem Tree.reduceBounded_eq (t : Tree) : t.reduceBounded = Bounded.ofAcc t.reduce := by
  induction t with
  | leaf xs => exact Bounded.ofList_eq xs
  | node l r ihl ihr => rw [reduceBounded, ihl, ihr, Bounded.ofAcc_add]; rfl

/-- Partition and permutation invariance of the bounded accumulator, and its final rounding:
every reduction tree whose leaves hold a permutation of `xs` computes the words and flags of
`Bounded.ofList xs`, for any number of inputs, and for at most `2^42` inputs its rounding is
`reproSum xs`. -/
theorem Tree.reduceBounded_perm (t : Tree) (xs : List (BitVec 32)) (h : t.inputs.Perm xs) :
    t.reduceBounded = Bounded.ofList xs ∧
      (xs.length ≤ 2 ^ 42 → t.reduceBounded.round = reproSum xs) := by
  have e : t.reduceBounded = Bounded.ofList xs := by
    rw [reduceBounded_eq, (t.reduce_perm xs h).1, Bounded.ofList_eq]
  exact ⟨e, fun hl => e ▸ Bounded.round_ofList xs hl⟩

/-! ## Beyond the capacity -/

/-- The largest finite binary32 value, `(2 - 2^-23) * 2^127`. -/
def maxFinite : BitVec 32 := 0x7F7FFFFF

theorem Acc.ofList_replicate (n : Nat) (x : BitVec 32) :
    Acc.ofList (List.replicate (n + 1) x) =
      ⟨((n + 1 : Nat) : Int) * value x, isNaN x, isPosInf x, isNegInf x, true, !isNegZero x⟩ := by
  induction n with
  | zero => simp [List.replicate, Acc.add, Acc.single, Acc.zero]
  | succ n ih =>
    rw [List.replicate_succ, Acc.ofList_cons, ih]
    simp only [Acc.add, Acc.single, Bool.or_self, Bool.or_true, Acc.mk.injEq, and_true]
    push_cast
    simp only [Int.add_mul, Int.one_mul]
    omega

/-- The capacity is needed: with `2^43` copies of the largest finite value, the exact sum
`(2^24 - 1) * 2^296` units is at least `2^319`, the 320-bit words wrap to `-2^296`, and the
bounded accumulator rounds to `-∞`, where the policy is `+∞`. -/
theorem overflow_beyond_capacity :
    reproSum (List.replicate (2 ^ 43) maxFinite) = inf false ∧
      (Bounded.ofList (List.replicate (2 ^ 43) maxFinite)).round = inf true := by
  rw [← Acc.round_ofList, Bounded.ofList_eq, show 2 ^ 43 = (2 ^ 43 - 1) + 1 from rfl,
    Acc.ofList_replicate]
  constructor <;> decide +kernel

end ExactSum
