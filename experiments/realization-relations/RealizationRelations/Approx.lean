import RealizationRelations.Basic
import Conversions.Round
import Conversions.Integer
import Conversions.ToFloat
import Conversions.FloatInt

/-!
# Approximate and partial realizations

**Approximate.** `approx val e` is the realization in which `r` stands for every integer
within `e` of its reading `val r` (values are integers in a unit fixed per statement, as in
`experiments/conversions`). With `e = 0` it is the reading (`approx_zero`). A rounded
conversion of `experiments/conversions` is a map into such a realization (`isRounded_iff`).

Obligations compose with explicit terms:

* two rounded conversions in sequence are rounded on the conjunction of the first domain and
  the second domain at the converted value, within the sum of the two errors
  (`IsRounded.comp`); `u32_f32_int_rounded` is the instance `u32` to binary32 to integer;
* an operation `impl` that computes `op` of its own reading within `err`, applied to a value
  that stands for `z` within `e`, gives a value that stands for `op z` within
  `L * e + err`, where `L` is a Lipschitz constant of `op`: the first error carried through
  the operation, plus the error of the operation (`approx_step`, and `approx_two_steps` for
  two operations).

`double_rne_step` is an instance of `approx_step`: doubling, computed as `rne k (2 * r)`, has
the Lipschitz constant `2` and the error of `rne k`, so a value within `e` gives a value within
`2 * e + 2^k / 2`; the bound is attained at `k = 2`, where `3` stands for `2` within `1` and
`rne 2 6 = 8` is `4` away from `2 * 2` (`double_rne_attained`). `double_rne_two_steps` is the
instance of `approx_two_steps`.

Rounded conversions are closed as a kind (the composite is rounded again, with a larger
error). What is not closed is being correctly rounded. `rne k` rounds a natural number to the nearest
multiple of `2^k`, ties to the even multiple (the tie rule `Conversions.rneUp`); it is
correctly rounded (`rne_multiple`, `rne_nearest`, `rne_tie_even`) and rounded within half a
step (`rne_rounded`). Rounding `5` to a multiple of `4` and then to a multiple of `8` gives
`0`, and rounding it to a multiple of `8` directly gives `8` (`double_rounding`): the
composite of two correctly rounded steps is not the correctly rounded step, and its error `5`
is above the half step `4` of the coarse rounding while within the composed bound `2 + 4`
(`double_rounding_error`, `rne_rne_rounded`). Truncation is closed: truncating to a multiple
of `2^j` and then of `2^k`, `j ≤ k`, is truncating to a multiple of `2^k` (`trunc_trunc`).

**Partial.** A checked conversion (`Conversions.IsChecked`) is `some` on a domain and `none`
outside it. Two in sequence are the checked form of the composite on the conjunction of the
first domain and the second domain at the converted value (`IsChecked.comp`): checked
conversions are closed under composition. As with `Realization.pullValid` in the exact case,
the composite domain may be smaller than the domain of the direct conversion: `256` is rejected on the way from a
natural number to 16 bits through 8 bits and accepted directly (`checked_through_narrower`).

`rne`, `truncTo` and `doubleRne` are models of this package, written for these examples; they are not
the rounding of any binary format. No error bound of a binary32 operation is proven here.
-/

namespace RealizationRelations

open Conversions

/-- `r` stands for every integer within `e` of its reading `val r`. -/
abbrev approx {R : Type} (val : R → Int) (e : Nat) : Realization Int R :=
  ⟨fun r z => (val r - z).natAbs ≤ e⟩

/-- With no error allowed, the approximate realization is the reading. -/
theorem approx_zero {R : Type} (val : R → Int) (r : R) (z : Int) :
    (approx val 0).rel r z ↔ (Realization.ofReading val).rel r z := by
  show (val r - z).natAbs ≤ 0 ↔ val r = z
  omega

/-- A rounded conversion maps every input of its domain to a value that stands for the input's
value within the stated error. -/
theorem isRounded_iff {α β : Type} (dom : α → Prop) (va : α → Int) (vb : β → Int)
    (err : α → Nat) (f : α → β) :
    IsRounded dom va vb err f ↔ ∀ x, dom x → (approx vb (err x)).rel (f x) (va x) :=
  Iff.rfl

/-- **Rounded conversions compose with explicit domain and error terms**: on the first domain
and the second domain at the converted value, within the sum of the errors. -/
theorem IsRounded.comp {α β γ : Type} {dom₁ : α → Prop} {dom₂ : β → Prop} {va : α → Int}
    {vb : β → Int} {vc : γ → Int} {e₁ : α → Nat} {e₂ : β → Nat} {f : α → β} {g : β → γ}
    (h₁ : IsRounded dom₁ va vb e₁ f) (h₂ : IsRounded dom₂ vb vc e₂ g) :
    IsRounded (fun x => dom₁ x ∧ dom₂ (f x)) va vc (fun x => e₁ x + e₂ (f x)) (g ∘ f) := by
  intro x ⟨hx, hfx⟩
  have a := h₁ x hx
  have b := h₂ (f x) hfx
  show (vc (g (f x)) - va x).natAbs ≤ e₁ x + e₂ (f x)
  omega

open Evidentc.Binary32 in
/-- An instance: `u32` to binary32 (`Conversions.ofU32_rounded`) and then to an integer by
truncation (`Conversions.truncScaled_rounded`), in units of `2^-149`. The domain condition
that the binary32 value is finite stays explicit. -/
theorem u32_f32_int_rounded :
    IsRounded (fun n : BitVec 32 => True ∧ isFinite (ofU32 n) = true)
      (fun n => ((n.toNat * 2 ^ 149 : Nat) : Int)) (fun t : Int => t * 2 ^ 149)
      (fun n => n.toNat * 2 ^ 149 / 2 ^ 24 + (2 ^ 149 - 1)) (truncScaled 149 ∘ ofU32) :=
  IsRounded.comp ofU32_rounded (truncScaled_rounded 149)

/-- **The error of an argument is carried through an operation.** If `op` is Lipschitz with
constant `L`, and `impl` computes `op` of its own reading within `err` on `dom`, then from a
value that stands for `z` within `e`, `impl` gives a value that stands for `op z` within
`L * e + err r`. -/
theorem approx_step {R : Type} {val : R → Int} {op : Int → Int} {impl : R → R} {L : Nat}
    {dom : R → Prop} {err : R → Nat}
    (hop : ∀ a b, (op a - op b).natAbs ≤ L * (a - b).natAbs)
    (himpl : IsRounded dom (fun r => op (val r)) val err impl)
    {r : R} {z : Int} {e : Nat} (h : (approx val e).rel r z) (hd : dom r) :
    (approx val (L * e + err r)).rel (impl r) (op z) := by
  have a : (val (impl r) - op (val r)).natAbs ≤ err r := himpl r hd
  have b := hop (val r) z
  have c : L * (val r - z).natAbs ≤ L * e := Nat.mul_le_mul_left L h
  show (val (impl r) - op z).natAbs ≤ L * e + err r
  omega

/-- Two operations in sequence: the domain conditions are those of the first at the argument
and of the second at the first result, and the error is the first error carried through the
second operation, plus the second error. -/
theorem approx_two_steps {R : Type} {val : R → Int} {op₁ op₂ : Int → Int} {impl₁ impl₂ : R → R}
    {L₁ L₂ : Nat} {dom₁ dom₂ : R → Prop} {err₁ err₂ : R → Nat}
    (hop₁ : ∀ a b, (op₁ a - op₁ b).natAbs ≤ L₁ * (a - b).natAbs)
    (hop₂ : ∀ a b, (op₂ a - op₂ b).natAbs ≤ L₂ * (a - b).natAbs)
    (h₁ : IsRounded dom₁ (fun r => op₁ (val r)) val err₁ impl₁)
    (h₂ : IsRounded dom₂ (fun r => op₂ (val r)) val err₂ impl₂)
    {r : R} {z : Int} {e : Nat} (h : (approx val e).rel r z) (hd₁ : dom₁ r)
    (hd₂ : dom₂ (impl₁ r)) :
    (approx val (L₂ * (L₁ * e + err₁ r) + err₂ (impl₁ r))).rel (impl₂ (impl₁ r))
      (op₂ (op₁ z)) :=
  approx_step hop₂ h₂ (approx_step hop₁ h₁ h hd₁) hd₂

/-! ## Rounding to a multiple of `2^k` -/

/-- `n` rounded to the nearest multiple of `2^k`, ties to the multiple with an even quotient
(the tie rule `Conversions.rneUp`). -/
def rne (k n : Nat) : Nat :=
  (n / 2 ^ k + if rneUp (n / 2 ^ k) (n % 2 ^ k) (2 ^ k) then 1 else 0) * 2 ^ k

/-- `n` truncated to a multiple of `2^k`. -/
def truncTo (k n : Nat) : Nat := n / 2 ^ k * 2 ^ k

theorem rne_multiple (k n : Nat) : 2 ^ k ∣ rne k n := Nat.dvd_mul_left _ _

/-- The two cases of `rne`, with `n = q * 2^k + r`. -/
theorem rne_cases (k n : Nat) :
    n = n / 2 ^ k * 2 ^ k + n % 2 ^ k ∧ n % 2 ^ k < 2 ^ k ∧
      ((rne k n = n / 2 ^ k * 2 ^ k ∧
          (2 * (n % 2 ^ k) < 2 ^ k ∨ (2 * (n % 2 ^ k) = 2 ^ k ∧ n / 2 ^ k % 2 = 0))) ∨
        (rne k n = n / 2 ^ k * 2 ^ k + 2 ^ k ∧
          (2 ^ k < 2 * (n % 2 ^ k) ∨ (2 * (n % 2 ^ k) = 2 ^ k ∧ n / 2 ^ k % 2 = 1)))) := by
  have hd : 0 < 2 ^ k := Nat.pow_pos (by decide)
  refine ⟨by rw [Nat.mul_comm]; exact (Nat.div_add_mod n (2 ^ k)).symm, Nat.mod_lt _ hd, ?_⟩
  unfold rne rneUp
  by_cases hu : 2 ^ k < 2 * (n % 2 ^ k) ∨ (2 * (n % 2 ^ k) = 2 ^ k ∧ n / 2 ^ k % 2 = 1)
  · right
    rw [decide_eq_true hu, if_pos rfl, Nat.add_mul, Nat.one_mul]
    exact ⟨rfl, hu⟩
  · left
    rw [decide_eq_false hu, if_neg (by decide), Nat.add_zero]
    refine ⟨rfl, ?_⟩
    omega

/-- **`rne` is nearest**: no multiple of `2^k` is closer to `n`. -/
theorem rne_nearest (k n j : Nat) :
    ((rne k n : Int) - n).natAbs ≤ ((j * 2 ^ k : Nat) - (n : Int)).natAbs := by
  obtain ⟨hn, hr, h⟩ := rne_cases k n
  have hj : j ≤ n / 2 ^ k ∨ n / 2 ^ k + 1 ≤ j := by omega
  have hjd : j * 2 ^ k ≤ n / 2 ^ k * 2 ^ k ∨ n / 2 ^ k * 2 ^ k + 2 ^ k ≤ j * 2 ^ k := by
    rcases hj with hj | hj
    · exact Or.inl (Nat.mul_le_mul_right _ hj)
    · right
      have := Nat.mul_le_mul_right (2 ^ k) hj
      rwa [Nat.add_mul, Nat.one_mul] at this
  generalize n / 2 ^ k * 2 ^ k = a at *
  generalize j * 2 ^ k = b at *
  generalize n % 2 ^ k = r at *
  generalize 2 ^ k = d at *
  omega

/-- **Ties go to the even multiple**: at a tie the quotient of the result by `2^k` is even. -/
theorem rne_tie_even (k n : Nat) (h : 2 * (n % 2 ^ k) = 2 ^ k) : rne k n / 2 ^ k % 2 = 0 := by
  have hd : 0 < 2 ^ k := Nat.pow_pos (by decide)
  obtain ⟨_, _, h' | h'⟩ := rne_cases k n
  · rw [h'.1, Nat.mul_div_cancel _ hd]
    omega
  · have e : n / 2 ^ k * 2 ^ k + 2 ^ k = (n / 2 ^ k + 1) * 2 ^ k := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [h'.1, e, Nat.mul_div_cancel _ hd]
    omega

/-- `rne k` is rounded within half a step. -/
theorem rne_rounded (k : Nat) :
    IsRounded (fun _ : Nat => True) (fun n : Nat => (n : Int)) (fun n : Nat => (n : Int))
      (fun _ => 2 ^ k / 2) (rne k) := by
  intro n _
  obtain ⟨hn, hr, h⟩ := rne_cases k n
  show ((rne k n : Int) - n).natAbs ≤ 2 ^ k / 2
  generalize n / 2 ^ k * 2 ^ k = a at *
  generalize n % 2 ^ k = r at *
  generalize 2 ^ k = d at *
  omega

/-- **Double rounding.** `5` rounded to a multiple of `4` is `4`, and `4` rounded to a multiple
of `8` is `0` (a tie, to the even multiple); `5` rounded to a multiple of `8` directly is
`8`. -/
theorem double_rounding : rne 2 5 = 4 ∧ rne 3 (rne 2 5) = 0 ∧ rne 3 5 = 8 := by decide

/-- So the composite of two correctly rounded steps is not the correctly rounded step. -/
theorem rne_rne_ne : ¬ ∀ n, rne 3 (rne 2 n) = rne 3 n :=
  fun h => absurd (h 5) (by decide)

/-- The error of the double rounding of `5` is `5`: above the error `3` of the direct rounding
and above the half step `4` of `rne 3`, and within the composed bound `2 + 4`. -/
theorem double_rounding_error :
    ((rne 3 (rne 2 5) : Int) - 5).natAbs = 5 ∧ ((rne 3 5 : Int) - 5).natAbs = 3 ∧
      2 ^ 3 / 2 = 4 ∧ 2 ^ 2 / 2 + 2 ^ 3 / 2 = 6 := by decide

/-- The composed bound of the double rounding, from `IsRounded.comp` and `rne_rounded`. -/
theorem rne_rne_rounded :
    IsRounded (fun _ : Nat => True ∧ True) (fun n : Nat => (n : Int)) (fun n : Nat => (n : Int))
      (fun _ => 2 ^ 2 / 2 + 2 ^ 3 / 2) (rne 3 ∘ rne 2) :=
  IsRounded.comp (rne_rounded 2) (rne_rounded 3)

/-- **Truncation is closed under composition**: to a multiple of `2^j` and then of `2^k`, for
`j ≤ k`, is to a multiple of `2^k`. -/
theorem trunc_trunc {j k : Nat} (h : j ≤ k) (n : Nat) : truncTo k (truncTo j n) = truncTo k n := by
  have hj : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have e : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← Nat.pow_add]; congr 1; omega
  unfold truncTo
  rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hj]

/-! ## An operation preserved approximately: doubling with rounding -/

/-- Doubling a natural number and rounding the result to a multiple of `2^k`. -/
def doubleRne (k r : Nat) : Nat := rne k (2 * r)

/-- `doubleRne k` computes the double of its reading within half a step. -/
theorem doubleRne_rounded (k : Nat) :
    IsRounded (fun _ : Nat => True) (fun r : Nat => 2 * (r : Int)) (fun n : Nat => (n : Int))
      (fun _ => 2 ^ k / 2) (doubleRne k) := by
  intro r _
  have h := rne_rounded k (2 * r) trivial
  have h' : ((rne k (2 * r) : Int) - ((2 * r : Nat) : Int)).natAbs ≤ 2 ^ k / 2 := h
  show ((doubleRne k r : Int) - 2 * (r : Int)).natAbs ≤ 2 ^ k / 2
  unfold doubleRne
  omega

/-- Doubling has the Lipschitz constant `2`. -/
theorem double_lipschitz (a b : Int) : (2 * a - 2 * b).natAbs ≤ 2 * (a - b).natAbs := by omega

/-- **An instance of `approx_step`**: if `r` stands for `z` within `e`, then `doubleRne k r`
stands for `2 * z` within `2 * e + 2^k / 2`. -/
theorem double_rne_step (k : Nat) {r : Nat} {z : Int} {e : Nat}
    (h : (approx (fun n : Nat => (n : Int)) e).rel r z) :
    (approx (fun n : Nat => (n : Int)) (2 * e + 2 ^ k / 2)).rel (doubleRne k r) (2 * z) :=
  approx_step (op := fun z => 2 * z) (L := 2) double_lipschitz (doubleRne_rounded k) h
    trivial

/-- **The bound of `double_rne_step` is attained** at `k = 2`: `3` stands for `2` within `1`,
`doubleRne 2 3 = 8`, and `8` is `4 = 2 * 1 + 2^2 / 2` away from `2 * 2`. -/
theorem double_rne_attained :
    (approx (fun n : Nat => (n : Int)) 1).rel 3 2 ∧ doubleRne 2 3 = 8 ∧
      ((doubleRne 2 3 : Int) - 2 * 2).natAbs = 4 ∧ 2 * 1 + 2 ^ 2 / 2 = 4 := by decide

/-- **An instance of `approx_two_steps`**: doubling twice, within
`2 * (2 * e + 2^k / 2) + 2^k / 2`. -/
theorem double_rne_two_steps (k : Nat) {r : Nat} {z : Int} {e : Nat}
    (h : (approx (fun n : Nat => (n : Int)) e).rel r z) :
    (approx (fun n : Nat => (n : Int)) (2 * (2 * e + 2 ^ k / 2) + 2 ^ k / 2)).rel
      (doubleRne k (doubleRne k r)) (2 * (2 * z)) :=
  approx_two_steps (op₁ := fun z => 2 * z) (op₂ := fun z => 2 * z) (L₁ := 2) (L₂ := 2)
    double_lipschitz double_lipschitz (doubleRne_rounded k) (doubleRne_rounded k) h
    trivial trivial

/-! ## Checked conversions -/

/-- **Checked conversions compose with an explicit domain**: `f₁` and then `f₂` is the checked
form of `g₂ ∘ g₁` on the first domain and the second domain at the converted value. -/
theorem IsChecked.comp {α β γ : Type} {dom₁ : α → Prop} {dom₂ : β → Prop} {g₁ : α → β}
    {g₂ : β → γ} {f₁ : α → Option β} {f₂ : β → Option γ} (h₁ : IsChecked dom₁ g₁ f₁)
    (h₂ : IsChecked dom₂ g₂ f₂) :
    IsChecked (fun x => dom₁ x ∧ dom₂ (g₁ x)) (g₂ ∘ g₁) (fun x => (f₁ x).bind f₂) := by
  intro x
  constructor
  · intro ⟨hx, hgx⟩
    show (f₁ x).bind f₂ = some (g₂ (g₁ x))
    rw [(h₁ x).1 hx]
    exact (h₂ (g₁ x)).1 hgx
  · intro hn
    show (f₁ x).bind f₂ = none
    by_cases hx : dom₁ x
    · rw [(h₁ x).1 hx]
      exact (h₂ (g₁ x)).2 fun hgx => hn ⟨hx, hgx⟩
    · rw [(h₁ x).2 hx]
      rfl

/-- The checked narrowing of a natural number to `k` bits (`Conversions.uChecked`) is the
checked form of the identity below `2^k`. -/
theorem uChecked_isChecked (k : Nat) : IsChecked (fun a => a < 2 ^ k) id (uChecked k) :=
  fun _ => ⟨fun h => if_pos h, fun h => if_neg h⟩

/-- To 16 bits through 8 bits: the checked form of the identity below `2^8` and below
`2^16`. -/
theorem through_narrower_isChecked :
    IsChecked (fun a => a < 2 ^ 8 ∧ id a < 2 ^ 16) (id ∘ id)
      (fun a => (uChecked 8 a).bind (uChecked 16)) :=
  IsChecked.comp (uChecked_isChecked 8) (uChecked_isChecked 16)

/-- **The composite domain is not the domain of the direct conversion**: `256` is rejected
through 8 bits and accepted directly. -/
theorem checked_through_narrower :
    (uChecked 8 256).bind (uChecked 16) = none ∧ uChecked 16 256 = some 256 := by decide

end RealizationRelations
