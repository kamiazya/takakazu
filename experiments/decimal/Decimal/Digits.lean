/-!
# Decimal digit lists

A decimal numeral is a list of digits, least significant first: `ofDigits [4, 3, 2, 1] = 1234`.
`digits n` is the numeral of `n` without leading zeros, and `ofDigits (digits n) = n`
(`ofDigits_digits`). A numeral of `k` digits is below `10^k` (`ofDigits_lt`), which is the
representability bound of the conversions from numerals in `Decimal.Fixed`.

A search of Lean core (v4.19.0) found `Nat.toDigits`, which returns characters and has no
lemma that relates it to the number, so the digit list is defined here; mathlib's `Nat.digits`
and `Nat.ofDigits` are the same functions for the base `10`.
-/

namespace Decimal

/-- The number of a digit list, least significant digit first. -/
def ofDigits : List Nat → Nat
  | [] => 0
  | d :: ds => d + 10 * ofDigits ds

/-- The digits of `n` with a bound `fuel` on their number (structural recursion, so that the
kernel evaluates it). -/
def digitsAux : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else n % 10 :: digitsAux fuel (n / 10)

/-- The decimal digits of `n`, least significant first, without leading zeros (`0` is the
empty list). -/
def digits (n : Nat) : List Nat := digitsAux n n

theorem ofDigits_digitsAux : ∀ fuel n, n ≤ fuel → ofDigits (digitsAux fuel n) = n
  | 0, n, h => by rw [digitsAux, ofDigits]; omega
  | fuel + 1, n, h => by
    rw [digitsAux]
    split
    · rw [ofDigits]; omega
    · rw [ofDigits, ofDigits_digitsAux fuel (n / 10) (by omega)]; omega

/-- Reading the digits of `n` gives `n`. -/
theorem ofDigits_digits (n : Nat) : ofDigits (digits n) = n :=
  ofDigits_digitsAux n n (Nat.le_refl n)

theorem digitsAux_lt_ten : ∀ fuel n, ∀ d ∈ digitsAux fuel n, d < 10
  | 0, _, d, hd => by rw [digitsAux] at hd; cases hd
  | fuel + 1, n, d, hd => by
    rw [digitsAux] at hd
    split at hd
    · cases hd
    · rcases List.mem_cons.mp hd with rfl | hd
      · omega
      · exact digitsAux_lt_ten fuel (n / 10) d hd

/-- Every digit of `digits n` is below ten. -/
theorem digits_lt_ten (n : Nat) : ∀ d ∈ digits n, d < 10 := digitsAux_lt_ten n n

/-- A numeral of `k` digits is below `10^k`. -/
theorem ofDigits_lt : ∀ (ds : List Nat), (∀ d ∈ ds, d < 10) → ofDigits ds < 10 ^ ds.length
  | [], _ => by decide
  | d :: ds, h => by
    have hd : d < 10 := h d (List.mem_cons_self ..)
    have ih := ofDigits_lt ds (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [ofDigits, List.length_cons, Nat.pow_succ]
    omega

/-- `n` is below `10` to the number of its digits. -/
theorem lt_pow_length_digits (n : Nat) : n < 10 ^ (digits n).length := by
  have := ofDigits_lt (digits n) (digits_lt_ten n)
  rwa [ofDigits_digits] at this

end Decimal
