/-!
# The Chinese remainder reconstruction for two coprime moduli

For moduli `m1` and `m2` with `Nat.gcd m1 m2 = 1`, a natural number below `m1 * m2` is
determined by its residues modulo `m1` and `m2` (`crt_unique`). `garner m1 m2 u r1 r2`
reconstructs it from the residues with one inverse, `u` with `m1 * u % m2 = 1`
(Garner's formula, mixed radix): `r1 + m1 * (((r2 - r1) * u) mod m2)`, written with natural
numbers. The inverse is a parameter with its defining equation as the hypothesis; such a `u`
exists only for coprime moduli (`gcd_eq_one_of_inverse`), and that it exists for all coprime
moduli is not proven here.

* `garner_lt`, `garner_mod_left`, `garner_mod_right`: the result is below `m1 * m2` and has the
  residues `r1` modulo `m1` and `r2` modulo `m2`;
* `garner_reconstruct`: on the residues of `x < m1 * m2` the result is `x`;
* `garner_mod`: on the residues of any `x` the result is `x % (m1 * m2)`, so a number outside
  the range is not reconstructed, only its residue modulo the product.

Searched before defining: Lean core v4.19.0 has `Nat.gcd` and
`Nat.gcd_mul_right_right_of_gcd_eq_one` (`Init/Data/Nat/Gcd.lean`), used for Euclid's lemma
below, but neither `Nat.Coprime` nor a Chinese remainder theorem. mathlib has
`Nat.chineseRemainder`, `Nat.ModEq` and `ZMod.chineseRemainder`; coprimality is written
`Nat.gcd m1 m2 = 1` here, which is what mathlib's `Nat.Coprime m1 m2` unfolds to.

This module depends on Lean core only.
-/

namespace ModularArithmetic

/-- Euclid's lemma: a number coprime to `m` that divides `m * n` divides `n`. -/
theorem dvd_of_dvd_mul_of_gcd_eq_one {k m n : Nat} (hg : Nat.gcd k m = 1) (h : k ∣ m * n) :
    k ∣ n := by
  have e : Nat.gcd k (m * n) = Nat.gcd k n := Nat.gcd_mul_right_right_of_gcd_eq_one hg
  rw [Nat.gcd_eq_left h] at e
  exact Nat.gcd_eq_left_iff_dvd.mp e.symm

theorem dvd_sub_of_mod_eq {m x y : Nat} (h : x % m = y % m) : m ∣ y - x := by
  have ex := Nat.div_add_mod x m
  have ey := Nat.div_add_mod y m
  rw [h] at ex
  rw [show y - x = m * (y / m) - m * (x / m) by omega]
  exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

theorem crt_unique_of_le {m1 m2 x y : Nat} (hc : Nat.gcd m1 m2 = 1) (hy : y < m1 * m2)
    (hle : x ≤ y) (h1 : x % m1 = y % m1) (h2 : x % m2 = y % m2) : x = y := by
  have d1 : m1 ∣ y - x := dvd_sub_of_mod_eq h1
  have d2 : m2 ∣ y - x := dvd_sub_of_mod_eq h2
  obtain ⟨k, hk⟩ := d1
  rw [hk] at d2
  obtain ⟨j, hj⟩ := dvd_of_dvd_mul_of_gcd_eq_one (by rw [Nat.gcd_comm]; exact hc) d2
  subst hj
  cases j with
  | zero => simp at hk; omega
  | succ j =>
    have : m1 * m2 ≤ m1 * (m2 * (j + 1)) := by
      rw [← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
    omega

/-- Two numbers below `m1 * m2` with the same residues modulo the coprime `m1` and `m2` are
equal. -/
theorem crt_unique {m1 m2 x y : Nat} (hc : Nat.gcd m1 m2 = 1) (hx : x < m1 * m2)
    (hy : y < m1 * m2) (h1 : x % m1 = y % m1) (h2 : x % m2 = y % m2) : x = y := by
  rcases Nat.le_total x y with h | h
  · exact crt_unique_of_le hc hy h h1 h2
  · exact (crt_unique_of_le hc hx h h1.symm h2.symm).symm

/-- Moduli with an inverse of one modulo the other are coprime. -/
theorem gcd_eq_one_of_inverse {m1 m2 u : Nat} (hu : m1 * u % m2 = 1) : Nat.gcd m1 m2 = 1 := by
  have e : m2 * (m1 * u / m2) + m1 * u % m2 = m1 * u := Nat.div_add_mod _ _
  rw [hu] at e
  have h1 : Nat.gcd m1 m2 ∣ m2 * (m1 * u / m2) + 1 := by
    rw [e]; exact Nat.dvd_trans (Nat.gcd_dvd_left m1 m2) (Nat.dvd_mul_right m1 u)
  have h2 : Nat.gcd m1 m2 ∣ m2 * (m1 * u / m2) :=
    Nat.dvd_trans (Nat.gcd_dvd_right m1 m2) (Nat.dvd_mul_right m2 _)
  have h3 := Nat.dvd_sub h1 h2
  rw [Nat.add_sub_cancel_left] at h3
  exact Nat.eq_one_of_dvd_one h3

/-- Garner's reconstruction from the residues `r1` modulo `m1` and `r2` modulo `m2`, with `u`
an inverse of `m1` modulo `m2`: `r1 + m1 * t`, where `t = ((r2 - r1) * u) mod m2` and the
difference is formed modulo `m2` as `(m2 - r1 % m2 + r2) % m2`. -/
def garner (m1 m2 u r1 r2 : Nat) : Nat :=
  r1 + m1 * (((m2 - r1 % m2 + r2) % m2 * u) % m2)

theorem garner_lt {m1 m2 : Nat} (u : Nat) {r1 : Nat} (r2 : Nat) (hm2 : 0 < m2) (hr1 : r1 < m1) :
    garner m1 m2 u r1 r2 < m1 * m2 := by
  unfold garner
  generalize ((m2 - r1 % m2 + r2) % m2 * u) = z
  have ht : z % m2 + 1 ≤ m2 := Nat.mod_lt z hm2
  have := Nat.mul_le_mul_left m1 ht
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

theorem garner_mod_left {m1 : Nat} (m2 u : Nat) {r1 : Nat} (r2 : Nat) (hr1 : r1 < m1) :
    garner m1 m2 u r1 r2 % m1 = r1 := by
  rw [garner, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hr1

theorem garner_mod_right {m1 m2 u : Nat} (r1 r2 : Nat) (hu : m1 * u % m2 = 1) (hm2 : 0 < m2) :
    garner m1 m2 u r1 r2 % m2 = r2 % m2 := by
  unfold garner
  have hs : r1 % m2 < m2 := Nat.mod_lt r1 hm2
  generalize hd : m2 - r1 % m2 + r2 = d
  have h1 : m1 * ((d % m2 * u) % m2) % m2 = d % m2 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_left_comm, Nat.mul_comm (d % m2),
      Nat.mul_mod, hu, Nat.mod_mod, Nat.one_mul, Nat.mod_mod]
  rw [Nat.add_mod, h1, Nat.add_mod_mod, ← hd,
    show r1 % m2 + (m2 - r1 % m2 + r2) = r2 + m2 by omega, Nat.add_mod_right]

/-- On the residues of a number below `m1 * m2`, Garner's reconstruction returns the number. -/
theorem garner_reconstruct {m1 m2 u x : Nat} (hu : m1 * u % m2 = 1) (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hx : x < m1 * m2) : garner m1 m2 u (x % m1) (x % m2) = x :=
  crt_unique (gcd_eq_one_of_inverse hu) (garner_lt u _ hm2 (Nat.mod_lt x hm1)) hx
    (by rw [garner_mod_left m2 u _ (Nat.mod_lt x hm1)])
    (by rw [garner_mod_right _ _ hu hm2, Nat.mod_mod])

/-- On the residues of any number, the reconstruction returns its residue modulo `m1 * m2`. -/
theorem garner_mod {m1 m2 u : Nat} (x : Nat) (hu : m1 * u % m2 = 1) (hm1 : 0 < m1) (hm2 : 0 < m2) :
    garner m1 m2 u (x % m1) (x % m2) = x % (m1 * m2) := by
  have h := garner_reconstruct (x := x % (m1 * m2)) hu hm1 hm2 (Nat.mod_lt x (Nat.mul_pos hm1 hm2))
  rwa [Nat.mod_mul_right_mod, Nat.mod_mul_left_mod] at h

end ModularArithmetic
