import RealizationRelations.Basic
import Conversions.Bitcast
import Conversions.Integer
import Evidentc.Ir.U64

/-!
# One machine type, several domains; one domain, several representations

**One machine type.** A `u32` word (`BitVec 32`) is read in four ways, each a `Realization`:

* `mod32`: an integer modulo `2^32`. The word `w` stands for every integer `z` with
  `w = BitVec.ofInt 32 z`, so one word stands for infinitely many integers. `+`, `*` and `-`
  of words preserve those of `Int` with no condition (`mod32_add`, `mod32_mul`, `mod32_sub`).
* `natBelow b`: a natural number below the bound `b`. The word stands for `w.toNat` when that
  is below `b`, and for nothing otherwise. `+` of words preserves `+` of `Nat` where the sum
  is below `b` (`natBelow_add`, for `b ≤ 2^32`), and not beyond (`natBelow_add_wraps`).
* `bits32`: a set of bit positions below 32 (`Fin 32 → Bool`). `^^^` and `&&&` of words
  preserve the symmetric difference and the intersection (`bits32_xor`, `bits32_and`); `+`
  does not preserve the symmetric difference (`add_not_symmDiff`).
* `f32`: a binary32 value, in units of `2^-149`, by `Evidentc.Binary32.signedUnits` on finite
  patterns. A NaN stands for nothing, and zero has two representatives (`f32_partial_many`).

`one_word_four_readings` evaluates the four on the word `0xFFFFFFFF`. A bitcast between the
`u32` reading and the binary32 reading is not a value-keeping conversion
(`bitcast_not_converts`, from `Conversions.bitcast_not_value`), while zero extension is
(`zeroExtend_converts`, from `Conversions.zeroExtend_exact`).

**One domain.** The integers modulo `2^64` are realized by a `BitVec 64` (`mod64`) and by a
pair of `u32` words, upper half first (`pairMod64 = pairWord.comp mod64`), which is the form
that the shared IR uses (`Evidentc.Ir.U64`). `pairAdd`, the sum with a carry, preserves `+`
of `BitVec 64` (`pairWord_add`, from `Evidentc.Ir.U64.add_append`), and so `+` of `Int`
(`pairMod64_add`, by `Realization.Preserves₂.comp`). The same pair read as a natural number
(`pairNat64`) preserves `+` of `Nat` where the sum is below `2^64` (`pairNat64_add`, by the
same composition theorem) and not beyond (`pairNat64_add_wraps`).

Both chains above share the first link `pairWord_add`, which has no condition. A third chain
has its condition on the inner link: a word as a non-negative integer through the natural
numbers (`u32Int = (natBelow (2^32)).comp natInt`), where `+` is preserved for sums below
`2^32` (`u32Int_add`) and not beyond (`u32Int_add_wraps`, `u32Int_add_needs_valid`).

**What exists elsewhere.** The other experiments state their readings as functions, one per
experiment: `Conversions.IsExact` and its siblings take two readings into a common set of
values; `experiments/refined-values` carries a predicate with a value (`Subtype`);
`experiments/reference-realization` compares a program with an enclosure. None has a relation
between a representation and a domain with preservation and composition, which is what this
package adds. The readings here are those of Lean core and of the shared library
(`BitVec.ofInt`, `BitVec.toNat`, `BitVec.getLsbD`, `Evidentc.Binary32.signedUnits`); none is
new arithmetic.
-/

namespace RealizationRelations

open Realization

/-! ## `u32` as integers modulo `2^32` -/

/-- A word as an integer modulo `2^32`: `w` stands for every `z` whose residue it is. -/
abbrev mod32 : Realization Int (BitVec 32) := ⟨fun w z => w = BitVec.ofInt 32 z⟩

theorem mod32_add : mod32.Preserves₂ (fun _ _ => True) (· + ·) (· + ·) := by
  intro r₁ r₂ d₁ d₂ h₁ h₂ _
  show r₁ + r₂ = BitVec.ofInt 32 (d₁ + d₂)
  rw [h₁, h₂, BitVec.ofInt_add]

theorem mod32_mul : mod32.Preserves₂ (fun _ _ => True) (· * ·) (· * ·) := by
  intro r₁ r₂ d₁ d₂ h₁ h₂ _
  show r₁ * r₂ = BitVec.ofInt 32 (d₁ * d₂)
  rw [h₁, h₂, BitVec.ofInt_mul]

theorem mod32_sub : mod32.Preserves₂ (fun _ _ => True) (· - ·) (· - ·) := by
  intro r₁ r₂ d₁ d₂ h₁ h₂ _
  show r₁ - r₂ = BitVec.ofInt 32 (d₁ - d₂)
  rw [h₁, h₂, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

/-- Every word stands for an integer under `mod32` (its signed value), so the relation is not
empty and the preservation theorems of `mod32` are not vacuous. -/
theorem mod32_total (w : BitVec 32) : mod32.rel w w.toInt := BitVec.ofInt_toInt.symm

/-- **`mod32` is not a function from words to integers**: the word `0` stands for `0` and for
`2^32`. And one example about order: `0xFFFFFFFF` stands for `-1`, which is below `0`, while
as unsigned words `0xFFFFFFFF < 0` is false (an example; no general statement about orders is
proven). -/
theorem mod32_many :
    mod32.rel 0 0 ∧ mod32.rel 0 4294967296 ∧ mod32.rel 0xFFFFFFFF (-1) ∧
      BitVec.ult (0xFFFFFFFF : BitVec 32) 0 = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-! ## `u32` as natural numbers below a bound -/

/-- A word as a natural number below `b`: `w` stands for `w.toNat` when it is below `b`. -/
abbrev natBelow (b : Nat) : Realization Nat (BitVec 32) := ⟨fun w n => w.toNat = n ∧ n < b⟩

/-- `+` of words is `+` of natural numbers where the sum is below the bound. -/
theorem natBelow_add {b : Nat} (hb : b ≤ 2 ^ 32) :
    (natBelow b).Preserves₂ (fun x y => x + y < b) (· + ·) (· + ·) := by
  intro r₁ r₂ d₁ d₂ ⟨h₁, _⟩ ⟨h₂, _⟩ hv
  show (r₁ + r₂).toNat = d₁ + d₂ ∧ d₁ + d₂ < b
  refine ⟨?_, hv⟩
  have hv' : d₁ + d₂ < b := hv
  rw [BitVec.toNat_add, h₁, h₂]
  exact Nat.mod_eq_of_lt (by omega)

/-- **Negative control: outside the domain of validity the sum is not preserved.** With the
bound `2^32`, the words `0xFFFFFFFF` and `1` stand for `4294967295` and `1`; their sum as words
is `0`, which stands for `0` and not for `4294967296`. -/
theorem natBelow_add_wraps :
    (natBelow (2 ^ 32)).rel 0xFFFFFFFF 4294967295 ∧ (natBelow (2 ^ 32)).rel 1 1 ∧
      (0xFFFFFFFF + 1 : BitVec 32) = 0 ∧ (natBelow (2 ^ 32)).rel 0 0 ∧
      ¬ (natBelow (2 ^ 32)).rel (0xFFFFFFFF + 1) (4294967295 + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- So the condition of `natBelow_add` cannot be dropped. -/
theorem natBelow_add_needs_valid :
    ¬ (natBelow (2 ^ 32)).Preserves₂ (fun _ _ => True) (· + ·) (· + ·) :=
  fun h => natBelow_add_wraps.2.2.2.2
    (h _ _ _ _ natBelow_add_wraps.1 natBelow_add_wraps.2.1 trivial)

/-- **A partial relation**: with the bound `10`, the word `10` stands for no number, and `9`
stands for `9`. -/
theorem natBelow_partial : (natBelow 10).rel 9 9 ∧ ¬ ∃ n, (natBelow 10).rel 10 n := by
  refine ⟨by decide, ?_⟩
  rintro ⟨n, h, hn⟩
  have : (10 : BitVec 32).toNat = 10 := rfl
  omega

/-- A natural number as the integer it is. -/
abbrev natInt : Realization Int Nat := Realization.ofReading fun n : Nat => (n : Int)

theorem natInt_add : natInt.Preserves₂ (fun _ _ => True) (· + ·) (· + ·) := by
  intro r₁ r₂ d₁ d₂ h₁ h₂ _
  have h₁' : (r₁ : Int) = d₁ := h₁
  have h₂' : (r₂ : Int) = d₂ := h₂
  show ((r₁ + r₂ : Nat) : Int) = d₁ + d₂
  omega

/-- A word as a non-negative integer below `2^32`, through the natural numbers. -/
abbrev u32Int : Realization Int (BitVec 32) := (natBelow (2 ^ 32)).comp natInt

/-- **Third chain, with a condition on the inner link**: `+` of words is `+` of integers where
the sum is below `2^32`, by the composition theorem from `natBelow_add` and `natInt_add`. Here
the condition comes from the inner link (`natBelow_add`), carried back along `natInt` by
`Realization.pullValid`; the outer link has none. -/
theorem u32Int_add : u32Int.Preserves₂ (fun x y => x + y < 2 ^ 32) (· + ·) (· + ·) :=
  ((natBelow_add (Nat.le_refl _)).comp natInt_add).mono fun d₁ d₂ h =>
    ⟨trivial, fun m₁ m₂ h₁ h₂ => by
      have h₁' : (m₁ : Int) = d₁ := h₁
      have h₂' : (m₂ : Int) = d₂ := h₂
      have h' : d₁ + d₂ < 2 ^ 32 := h
      show m₁ + m₂ < 2 ^ 32
      omega⟩

/-- **Negative control: the third chain without the inner condition.** The words `0xFFFFFFFF`
and `1` stand for the integers `4294967295` and `1`; their sum as words is `0`, which stands
for `0` and not for `4294967296`. -/
theorem u32Int_add_wraps :
    u32Int.rel 0xFFFFFFFF 4294967295 ∧ u32Int.rel 1 1 ∧ (0xFFFFFFFF + 1 : BitVec 32) = 0 ∧
      u32Int.rel 0 0 ∧ ¬ u32Int.rel (0xFFFFFFFF + 1) (4294967295 + 1) := by
  refine ⟨⟨4294967295, by decide, rfl⟩, ⟨1, by decide, rfl⟩, by decide, ⟨0, by decide, rfl⟩, ?_⟩
  rintro ⟨m, ⟨hm, _⟩, h⟩
  have hm' : (0xFFFFFFFF + 1 : BitVec 32).toNat = m := hm
  have h' : (m : Int) = 4294967295 + 1 := h
  have h0 : (0xFFFFFFFF + 1 : BitVec 32).toNat = 0 := by decide
  omega

/-- So the condition of `u32Int_add`, which is the inner one, cannot be dropped. -/
theorem u32Int_add_needs_valid :
    ¬ u32Int.Preserves₂ (fun _ _ => True) (· + ·) (· + ·) :=
  fun h => u32Int_add_wraps.2.2.2.2
    (h _ _ _ _ u32Int_add_wraps.1 u32Int_add_wraps.2.1 trivial)

/-! ## `u32` as a set of bit positions -/

/-- A word as a set of positions below 32: position `i` is in the set when bit `i` is set. -/
abbrev bits32 : Realization (Fin 32 → Bool) (BitVec 32) :=
  ⟨fun w s => ∀ i : Fin 32, w.getLsbD i = s i⟩

/-- `^^^` of words is the symmetric difference of sets. -/
theorem bits32_xor :
    bits32.Preserves₂ (fun _ _ => True) (fun s t i => s i ^^ t i) (· ^^^ ·) := by
  intro r₁ r₂ d₁ d₂ h₁ h₂ _ i
  show (r₁ ^^^ r₂).getLsbD i = (d₁ i ^^ d₂ i)
  rw [BitVec.getLsbD_xor, h₁ i, h₂ i]

/-- `&&&` of words is the intersection of sets. -/
theorem bits32_and :
    bits32.Preserves₂ (fun _ _ => True) (fun s t i => s i && t i) (· &&& ·) := by
  intro r₁ r₂ d₁ d₂ h₁ h₂ _ i
  show (r₁ &&& r₂).getLsbD i = (d₁ i && d₂ i)
  rw [BitVec.getLsbD_and, h₁ i, h₂ i]

/-- **Negative control: the operation that realizes `+` modulo `2^32` does not realize the
symmetric difference.** The word `1` stands for the set `{0}`; `1 + 1 = 2` has bit 0 clear and
bit 1 set, and the symmetric difference of `{0}` with itself is empty. -/
theorem add_not_symmDiff :
    (1 + 1 : BitVec 32) = 2 ∧ (1 ^^^ 1 : BitVec 32) = 0 ∧
      ¬ bits32.Preserves₂ (fun _ _ => True) (fun s t i => s i ^^ t i) (· + ·) := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  have h1 : bits32.rel 1 (fun i => decide (i = 0)) := by
    show ∀ i : Fin 32, (1 : BitVec 32).getLsbD i = decide (i = 0)
    decide
  exact absurd (h 1 1 _ _ h1 h1 trivial 1) (by decide)

/-! ## `u32` as a binary32 value -/

open Evidentc.Binary32 in
/-- A word as a binary32 value in units of `2^-149`: a finite pattern stands for its signed
magnitude (`Evidentc.Binary32.signedUnits`); an infinity or a NaN stands for no integer. -/
abbrev f32 : Realization Int (BitVec 32) := ⟨fun w z => isFinite w = true ∧ signedUnits w = z⟩

/-- **Partial and many-to-one**: the NaN `0x7FC00000` stands for nothing, and `+0` and `-0`
both stand for `0`. -/
theorem f32_partial_many :
    (¬ ∃ z, f32.rel 0x7FC00000 z) ∧ f32.rel 0x00000000 0 ∧ f32.rel 0x80000000 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨z, h, _⟩
    exact absurd h (by decide +kernel)
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩

/-- **One word, four readings.** `0xFFFFFFFF` is `-1` modulo `2^32`, the natural number
`4294967295`, the set of all 32 positions, and no binary32 value (a NaN). -/
theorem one_word_four_readings :
    mod32.rel 0xFFFFFFFF (-1) ∧ (natBelow (2 ^ 32)).rel 0xFFFFFFFF 4294967295 ∧
      bits32.rel 0xFFFFFFFF (fun _ => true) ∧ ¬ ∃ z, f32.rel 0xFFFFFFFF z := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · show ∀ i : Fin 32, (0xFFFFFFFF : BitVec 32).getLsbD i = true
    decide
  · rintro ⟨z, h, _⟩
    exact absurd h (by decide +kernel)

/-- The `u32` reading of a word in units of `2^-149`, the unit of the binary32 reading. -/
abbrev u32Units : Realization Int (BitVec 32) :=
  ofReading fun w => ((w.toNat * 2 ^ 149 : Nat) : Int)

/-- **Negative control: a bitcast is not a value-keeping conversion** from the `u32` reading to
the binary32 reading (the word `1` is `1` in the first and `2^-149` in the second;
`Conversions.bitcast_not_value`). -/
theorem bitcast_not_converts :
    ¬ Converts u32Units (ofReading Evidentc.Binary32.signedUnits) Conversions.f32FromBits :=
  fun h => Conversions.bitcast_not_value (converts_ofReading_iff.1 h)

/-- Zero extension from `m` to `n ≥ m` bits is a value-keeping conversion between the natural
number readings (`Conversions.zeroExtend_exact`). -/
theorem zeroExtend_converts {m n : Nat} (h : m ≤ n) :
    Converts (ofReading fun w : BitVec m => w.toNat) (ofReading fun w : BitVec n => w.toNat)
      (BitVec.setWidth n) :=
  converts_ofReading_iff.2 (Conversions.zeroExtend_exact h)

/-! ## A 64-bit word in two representations -/

/-- A `BitVec 64` as an integer modulo `2^64`. -/
abbrev mod64 : Realization Int (BitVec 64) := ⟨fun w z => w = BitVec.ofInt 64 z⟩

theorem mod64_add : mod64.Preserves₂ (fun _ _ => True) (· + ·) (· + ·) := by
  intro r₁ r₂ d₁ d₂ h₁ h₂ _
  show r₁ + r₂ = BitVec.ofInt 64 (d₁ + d₂)
  rw [h₁, h₂, BitVec.ofInt_add]

/-- A `BitVec 64` as a natural number. -/
abbrev nat64 : Realization Nat (BitVec 64) := ofReading BitVec.toNat

theorem nat64_add : nat64.Preserves₂ (fun x y => x + y < 2 ^ 64) (· + ·) (· + ·) := by
  intro r₁ r₂ d₁ d₂ h₁ h₂ hv
  have h₁' : r₁.toNat = d₁ := h₁
  have h₂' : r₂.toNat = d₂ := h₂
  have hv' : d₁ + d₂ < 2 ^ 64 := hv
  show (r₁ + r₂).toNat = d₁ + d₂
  rw [BitVec.toNat_add, h₁', h₂']
  exact Nat.mod_eq_of_lt hv'

/-- A pair of `u32` words, upper half first, as the `BitVec 64` value `hi ++ lo`. -/
abbrev pairWord : Realization (BitVec 64) (BitVec 32 × BitVec 32) := ofReading fun p => p.1 ++ p.2

/-- The sum of two pairs: the lower halves add modulo `2^32` and their carry
(`Evidentc.Ir.U64.carry`) goes into the upper sum. -/
def pairAdd (p q : BitVec 32 × BitVec 32) : BitVec 32 × BitVec 32 :=
  (p.1 + q.1 + Evidentc.Ir.U64.carry p.2 q.2, p.2 + q.2)

/-- `pairAdd` is `+` of `BitVec 64` (`Evidentc.Ir.U64.add_append`). -/
theorem pairWord_add : pairWord.Preserves₂ (fun _ _ => True) (· + ·) pairAdd := by
  intro r₁ r₂ d₁ d₂ h₁ h₂ _
  have h₁' : r₁.1 ++ r₁.2 = d₁ := h₁
  have h₂' : r₂.1 ++ r₂.2 = d₂ := h₂
  show (pairAdd r₁ r₂).1 ++ (pairAdd r₁ r₂).2 = d₁ + d₂
  rw [← h₁', ← h₂', Evidentc.Ir.U64.add_append]
  rfl

/-- A pair of `u32` words as an integer modulo `2^64`. -/
abbrev pairMod64 : Realization Int (BitVec 32 × BitVec 32) := pairWord.comp mod64

/-- **First chain**: `pairAdd` is `+` of integers modulo `2^64`, with no condition, by the
composition theorem from `pairWord_add` and `mod64_add`. -/
theorem pairMod64_add : pairMod64.Preserves₂ (fun _ _ => True) (· + ·) pairAdd :=
  (pairWord_add.comp mod64_add).mono fun _ _ _ => ⟨trivial, fun _ _ _ _ => trivial⟩

/-- A pair of `u32` words as a natural number. -/
abbrev pairNat64 : Realization Nat (BitVec 32 × BitVec 32) := pairWord.comp nat64

/-- **Second chain**: `pairAdd` is `+` of natural numbers where the sum is below `2^64`, by the
composition theorem from `pairWord_add` and `nat64_add`. -/
theorem pairNat64_add : pairNat64.Preserves₂ (fun x y => x + y < 2 ^ 64) (· + ·) pairAdd :=
  (pairWord_add.comp nat64_add).mono fun _ _ h => ⟨h, fun _ _ _ _ => trivial⟩

/-- **Negative control: the second chain without its condition.** The pairs
`(0xFFFFFFFF, 0xFFFFFFFF)` and `(0, 1)` stand for `2^64 - 1` and `1`; their sum is `(0, 0)`,
which stands for `0` and not for `2^64`. -/
theorem pairNat64_add_wraps :
    pairNat64.rel (0xFFFFFFFF, 0xFFFFFFFF) 18446744073709551615 ∧ pairNat64.rel (0, 1) 1 ∧
      pairAdd (0xFFFFFFFF, 0xFFFFFFFF) (0, 1) = (0, 0) ∧ pairNat64.rel (0, 0) 0 ∧
      ¬ pairNat64.rel (0, 0) (18446744073709551615 + 1) := by
  refine ⟨⟨_, rfl, by decide⟩, ⟨_, rfl, by decide⟩, by decide, ⟨_, rfl, by decide⟩, ?_⟩
  rintro ⟨m, hm, h⟩
  have hm' : ((0 : BitVec 32) ++ (0 : BitVec 32) : BitVec 64) = m := hm
  have h' : m.toNat = 18446744073709551615 + 1 := h
  rw [← hm'] at h'
  exact absurd h' (by decide)

/-- So the condition of `pairNat64_add` cannot be dropped. -/
theorem pairNat64_add_needs_valid :
    ¬ pairNat64.Preserves₂ (fun _ _ => True) (· + ·) pairAdd := fun h => by
  have := h _ _ _ _ pairNat64_add_wraps.1 pairNat64_add_wraps.2.1 trivial
  rw [pairNat64_add_wraps.2.2.1] at this
  exact pairNat64_add_wraps.2.2.2.2 this

/-- **A law of the domain reaches the representation**: `pairAdd` is commutative, from the
commutativity of `+` on integers, because an integer has one representative under
`pairMod64` (`Realization.comm_of_leftUnique`). It holds for the pairs that stand for an integer,
which is every pair. -/
theorem pairAdd_comm (p q : BitVec 32 × BitVec 32) : pairAdd p q = pairAdd q p := by
  have rep : ∀ p : BitVec 32 × BitVec 32, pairMod64.rel p ((p.1 ++ p.2 : BitVec 64).toInt) :=
    fun p => ⟨_, rfl, (BitVec.ofInt_toInt).symm⟩
  refine comm_of_leftUnique pairMod64_add ?_ Int.add_comm (rep p) (rep q) trivial trivial
  rintro ⟨h, l⟩ ⟨h', l'⟩ d ⟨m, hm, hd⟩ ⟨m', hm', hd'⟩
  have e : (h ++ l : BitVec 64) = h' ++ l' := by
    have a : (h ++ l : BitVec 64) = m := hm
    have b : (h' ++ l' : BitVec 64) = m' := hm'
    have c : m = BitVec.ofInt 64 d := hd
    have c' : m' = BitVec.ofInt 64 d := hd'
    rw [a, b, c, c']
  have e1 := congrArg Evidentc.Ir.U64.hi e
  have e2 := congrArg Evidentc.Ir.U64.lo e
  rw [Evidentc.Ir.U64.hi_append, Evidentc.Ir.U64.hi_append] at e1
  rw [Evidentc.Ir.U64.lo_append, Evidentc.Ir.U64.lo_append] at e2
  rw [e1, e2]

end RealizationRelations
