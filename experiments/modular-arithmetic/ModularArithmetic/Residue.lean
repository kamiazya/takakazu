/-!
# Residues modulo `m`, and how they differ from machine wrapping

A residue modulo `m` is a value of `Fin m` of Lean core (`Residue m`): a natural number below
`m`, with the sum, difference and product of core, each the integer result reduced modulo `m`
(`Fin.val_add`, `Fin.coe_sub`, `Fin.val_mul`). The modulus is an index of the type, so residues
of different moduli do not mix, and no operation here is "the `u32` operation": a `u32` word
only stores the number of a residue (`word`).

Machine wrapping is the one instance `m = 2^32`: the `u32` sum and product are the integer
results reduced modulo `2^32` (`wrap_add`, `wrap_mul`, which are `BitVec.toNat_add` and
`BitVec.toNat_mul`). Reducing a wrapped result modulo `m` afterwards gives the residue of the
integer result for every integer exactly when `m` divides `2^32` (`reduce_wrapped_iff`), that
is, for the powers of two up to `2^32` only. For every other modulus the two differ on some
integer, and `ModularArithmetic.Controls` gives operands below the modulus on which a wrapped
sum and a wrapped product, reduced afterwards, are wrong.

`reduce` is the map from the natural numbers to the residues, and it carries `+` and `*` over
(`reduce_add`, `reduce_mul`): a computation with `+` and `*` on residues returns the residue of
the integer result, however large the integers in between.

Searched before defining: Lean core v4.19.0 has `Fin n` with `+`, `-` and `*` modulo `n`
(`Init/Data/Fin/Basic.lean`, `Init/Data/Fin/Lemmas.lean`), used here, and no negation on `Fin n`
without a `NeZero` instance, so `Residue.neg` is written out. mathlib's `ZMod n` is the same
ring for `n > 0` (it is defined as `Fin n` there) with the ring structure and the Chinese
remainder isomorphism `ZMod.chineseRemainder`; this package does not depend on mathlib, and the
names here follow core's `Fin`.

This module depends on Lean core only.
-/

namespace ModularArithmetic

/-- The residues modulo `m`: the natural numbers below `m`, with `+`, `-` and `*` modulo `m`
(Lean core's `Fin m`). -/
abbrev Residue (m : Nat) := Fin m

/-- The residue of a natural number. -/
def reduce (m : Nat) (h : 0 < m) (x : Nat) : Residue m := ⟨x % m, Nat.mod_lt x h⟩

/-- `-a` modulo `m`: `m - a`, and `0` for `a = 0`. -/
def Residue.neg {m : Nat} (a : Residue m) : Residue m := ⟨(m - a.val) % m, Nat.mod_lt _ a.pos⟩

/-- The `u32` word that stores a residue: its number. For `m ≤ 2^32` the word holds it
(`toNat_word`). -/
def word {m : Nat} (a : Residue m) : BitVec 32 := BitVec.ofNat 32 a.val

theorem toNat_word {m : Nat} (hm : m ≤ 2 ^ 32) (a : Residue m) : (word a).toNat = a.val := by
  have := a.isLt
  rw [word, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem val_reduce (m : Nat) (h : 0 < m) (x : Nat) : (reduce m h x).val = x % m := rfl

/-- A residue is the residue of its number. -/
theorem reduce_val {m : Nat} (a : Residue m) : reduce m a.pos a.val = a :=
  Fin.ext (Nat.mod_eq_of_lt a.isLt)

/-- The residue of a sum of integers is the sum of the residues. -/
theorem reduce_add (m : Nat) (h : 0 < m) (x y : Nat) :
    reduce m h (x + y) = reduce m h x + reduce m h y :=
  Fin.ext (by simp only [Fin.val_add, val_reduce]; exact Nat.add_mod x y m)

/-- The residue of a product of integers is the product of the residues. -/
theorem reduce_mul (m : Nat) (h : 0 < m) (x y : Nat) :
    reduce m h (x * y) = reduce m h x * reduce m h y :=
  Fin.ext (by simp only [Fin.val_mul, val_reduce]; exact Nat.mul_mod x y m)

/-- `a + (-a) = 0` in the residues. -/
theorem add_neg {m : Nat} (a : Residue m) : (a + a.neg).val = 0 := by
  have h := a.isLt
  simp only [Fin.val_add, Residue.neg, Nat.add_mod_mod]
  rw [show a.val + (m - a.val) = m by omega]
  exact Nat.mod_self m

/-- `(a - b) + b = a` in the residues. -/
theorem sub_add {m : Nat} (a b : Residue m) : a - b + b = a := by
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  simp only [Fin.val_add, Fin.coe_sub, Nat.mod_add_mod]
  rw [show m - b.val + a.val + b.val = a.val + m by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt ha

/-! ## Machine wrapping is the modulus `2^32` -/

/-- The `u32` sum is the integer sum reduced modulo `2^32` (`BitVec.toNat_add`). -/
theorem wrap_add (a b : BitVec 32) : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 32 :=
  BitVec.toNat_add a b

/-- The `u32` product is the integer product reduced modulo `2^32` (`BitVec.toNat_mul`). -/
theorem wrap_mul (a b : BitVec 32) : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 32 :=
  BitVec.toNat_mul a b

/-- Reducing modulo `m` after wrapping modulo `2^32` gives the residue of every integer exactly
when `m` divides `2^32`. -/
theorem reduce_wrapped_iff (m : Nat) : (∀ x : Nat, x % 2 ^ 32 % m = x % m) ↔ m ∣ 2 ^ 32 := by
  constructor
  · intro h
    have := h (2 ^ 32)
    rw [Nat.mod_self, Nat.zero_mod] at this
    exact Nat.dvd_of_mod_eq_zero this.symm
  · intro h x
    exact Nat.mod_mod_of_dvd x h

end ModularArithmetic
