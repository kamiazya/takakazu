import BinaryFormat.Format

/-!
# The encoding, for every format

For every valid format: the fields of a packed pattern are the fields packed (`fields_pack`),
a pattern below `2^width` is its fields packed (`pack_fields`), a decoded pattern is a value of
the format (`decode_canonical`), every value of the format comes back from its encoding
(`decode_encode`), and every pattern that is not a NaN comes back from its value
(`encode_decode`). A NaN pattern does not: `decode` forgets its sign and payload.
-/

namespace BinaryFormat

theorem fields_pack (F : Format) (s : Bool) {E T : Nat} (hT : T < 2 ^ (F.prec - 1))
    (hE : E < 2 ^ F.ebits) :
    fracField F (pack F s E T) = T ∧ expField F (pack F s E T) = E ∧
      signField F (pack F s E T) = s := by
  unfold fracField expField signField pack
  have hP : 0 < 2 ^ (F.prec - 1) := Nat.pow_pos (by decide)
  have hB : 0 < 2 ^ F.ebits := Nat.pow_pos (by decide)
  generalize 2 ^ (F.prec - 1) = P at *
  generalize 2 ^ F.ebits = B at *
  have h1 : (T + P * (E + B * s.toNat)) / P = E + B * s.toNat := by
    rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hT, Nat.zero_add]
  have h2 : (E + B * s.toNat) / B = s.toNat := by
    rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hE, Nat.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hT]
  · rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hE]
  · rw [h1, h2]; cases s <;> rfl

theorem pack_fields (F : Format) (hprec : 1 ≤ F.prec) {x : Nat} (hx : x < 2 ^ F.width) :
    pack F (signField F x) (expField F x) (fracField F x) = x := by
  have hw : 2 ^ F.width = 2 ^ (F.prec - 1) * (2 ^ F.ebits * 2) := by
    unfold Format.width
    rw [← Nat.pow_succ, ← Nat.pow_add]
    congr 1; omega
  rw [hw] at hx
  unfold fracField expField signField pack
  have hP : 0 < 2 ^ (F.prec - 1) := Nat.pow_pos (by decide)
  have hB : 0 < 2 ^ F.ebits := Nat.pow_pos (by decide)
  generalize 2 ^ (F.prec - 1) = P at *
  generalize 2 ^ F.ebits = B at *
  have h1 := Nat.mod_add_div x P
  have h2 := Nat.mod_add_div (x / P) B
  have h3 : x / P < B * 2 := (Nat.div_lt_iff_lt_mul hP).2 (by rw [Nat.mul_comm]; exact hx)
  have h4 : x / P / B < 2 := (Nat.div_lt_iff_lt_mul hB).2 (by rw [Nat.mul_comm]; exact h3)
  have h5 : (x / P / B % 2 == 1).toNat = x / P / B := by
    generalize x / P / B = z at h4
    rcases (by omega : z = 0 ∨ z = 1) with h | h <;> rw [h] <;> rfl
  rw [h5, h2, h1]

/-- A decoded pattern is a value of the format. -/
theorem decode_canonical (F : Format) (hF : F.Valid) (x : Nat) : Canonical F (decode F x) := by
  obtain ⟨hp, -, hs⟩ := hF
  have hP : 2 ^ (F.prec - 1) * 2 = 2 ^ F.prec := by
    rw [← Nat.pow_succ]; congr 1; omega
  have hT : fracField F x < 2 ^ (F.prec - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hE : expField F x < 2 ^ F.ebits := Nat.mod_lt _ (Nat.pow_pos (by decide))
  unfold decode
  simp only []
  generalize fracField F x = T at *
  generalize expField F x = E at *
  split
  · split <;> trivial
  · split
    · exact ⟨by omega, Nat.zero_le _, Or.inl rfl⟩
    · exact ⟨by omega, by omega, Or.inr (by omega)⟩

/-- **Every value of the format comes back from its encoding.** -/
theorem decode_encode (F : Format) (hF : F.Valid) (v : Val) (hc : Canonical F v) :
    decode F (encode F v) = v := by
  obtain ⟨hp, -, hs⟩ := hF
  have hP : 2 ^ (F.prec - 1) * 2 = 2 ^ F.prec := by
    rw [← Nat.pow_succ]; congr 1; omega
  have hQ : 2 ^ (F.prec - 2) * 2 = 2 ^ (F.prec - 1) := by
    rw [← Nat.pow_succ]; congr 1; omega
  have hQ0 : 0 < 2 ^ (F.prec - 2) := Nat.pow_pos (by decide)
  cases v with
  | nan =>
    obtain ⟨hf, he, hsg⟩ := fields_pack F false (E := 2 ^ F.ebits - 1) (T := 2 ^ (F.prec - 2))
      (by omega) (by omega)
    unfold decode encode
    simp only []
    rw [hf, he, hsg, if_pos rfl, if_neg (by omega)]
  | inf s =>
    obtain ⟨hf, he, hsg⟩ := fields_pack F s (E := 2 ^ F.ebits - 1) (T := 0) (by omega) (by omega)
    unfold decode encode
    simp only []
    rw [hf, he, hsg, if_pos rfl, if_pos rfl]
  | fin s m e =>
    obtain ⟨c1, c2, c3⟩ := hc
    simp only [encode]
    by_cases hm : m < 2 ^ (F.prec - 1)
    · obtain ⟨hf, he, hsg⟩ := fields_pack F s (E := 0) (T := m) hm (by omega)
      have he0 : e = 0 := by omega
      rw [if_pos hm]
      unfold decode
      simp only []
      rw [hf, he, hsg, if_neg (by omega), if_pos rfl, he0]
    · obtain ⟨hf, he, hsg⟩ := fields_pack F s (E := e + 1) (T := m - 2 ^ (F.prec - 1))
        (by omega) (by omega)
      rw [if_neg hm]
      unfold decode
      simp only []
      rw [hf, he, hsg, if_neg (by omega), if_neg (by omega)]
      congr 1 <;> omega

/-- **Every pattern that is not a NaN comes back from its value.** -/
theorem encode_decode (F : Format) (hprec : 1 ≤ F.prec) {x : Nat} (hx : x < 2 ^ F.width)
    (h : decode F x ≠ .nan) : encode F (decode F x) = x := by
  have hpk := pack_fields F hprec hx
  have hT : fracField F x < 2 ^ (F.prec - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
  unfold decode at h ⊢
  simp only [] at h ⊢
  generalize fracField F x = T at *
  generalize expField F x = E at *
  generalize signField F x = s at *
  by_cases hE : E = 2 ^ F.ebits - 1
  · rw [if_pos hE] at h ⊢
    by_cases hT0 : T = 0
    · rw [if_pos hT0]; subst hE; subst hT0; exact hpk
    · rw [if_neg hT0] at h; exact absurd rfl h
  · rw [if_neg hE]
    by_cases hE0 : E = 0
    · rw [if_pos hE0]; subst hE0; simp only [encode, if_pos hT]; exact hpk
    · rw [if_neg hE0]
      simp only [encode]
      rw [if_neg (by omega), Nat.sub_add_cancel (by omega), Nat.add_sub_cancel_left]
      exact hpk

end BinaryFormat
