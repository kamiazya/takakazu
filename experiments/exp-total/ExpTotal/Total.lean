import ExpTotal.Program

/-!
# Totality and the special values, in Lean core

* **H2** `total`: the program has a value on every bit pattern. The one lemma is about the
  clamp: for every bit pattern `t`, `u32(clamp t)` is between `1` and `254` (`toU32_between`,
  from the definition of `<` through `signedUnits`), and the bit cast of `n << 23` has a value
  for each of those `254` words (`ofBits_shift_all`, by the kernel).
* **H3** `value_of_isNaN`, `value_of_not_lt_H`, `value_of_lt_nx`: a NaN gives itself, `+∞` and a
  finite `x` from `H` up give `+∞`, `-∞` and a finite `x` with `-L < 0 - x` give `+0`. `0 - x` is
  negative for a positive finite `x` (`signBit_nxVal`), and a NaN for a NaN (`isNaN_nxVal`).

This module depends on Lean core and evidentc only.
-/

namespace ExpTotal

open Evidentc Evidentc.Ir Evidentc.Binary32
open Exp (litVal tVal kVal rVal pVal sVal)

/-! ## The constants -/

theorem rne_lt : (rne.lt : BitVec 32 → BitVec 32 → Bool) = lt := rfl

theorem lit_bits : litVal rne pLit = 0x42AE0001 ∧ litVal rne hLit = 0x42B17218 ∧
    litVal rne lMagLit = 0x42CFF1B4 ∧ litVal rne zeroLit = 0x00000000 ∧
    litVal rne halfLit = 0x3F000000 ∧ litVal rne oneLit = 0x3F800000 ∧
    litVal rne topLit = 0x437E0000 := by decide +kernel

theorem su_one : signedUnits (0x3F800000 : BitVec 32) = 2 ^ 149 := by decide +kernel
theorem su_top : signedUnits (0x437E0000 : BitVec 32) = 254 * 2 ^ 149 := by decide +kernel

/-! ## Negation -/

theorem neg_toNat (x : BitVec 32) : (neg x).toNat = (x.toNat + 2 ^ 31) % 2 ^ 32 := by
  unfold neg
  rw [BitVec.toNat_xor]
  have hx := x.isLt
  obtain ⟨b, a, ha, hb, hxe⟩ : ∃ b a, a < 2 ^ 31 ∧ b < 2 ∧ x.toNat = 2 ^ 31 * b + a :=
    ⟨x.toNat / 2 ^ 31, x.toNat % 2 ^ 31, Nat.mod_lt _ (by decide), by omega, by omega⟩
  have hr : (x.toNat + 2 ^ 31) % 2 ^ 32 = 2 ^ 31 * (1 - b) + a := by omega
  rw [hr, hxe]
  apply Nat.eq_of_testBit_eq
  intro i
  have hc : BitVec.toNat (2147483648 : BitVec 32) = 2 ^ 31 := by decide
  rw [hc, Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow]
  split
  · have : ¬ 31 = i := by omega
    simp [this]
  · rcases Nat.lt_or_ge 31 i with h | h
    · have h31 : ¬ 31 = i := by omega
      have hp : 2 ≤ 2 ^ (i - 31) := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ i - 31); simpa using this
      rw [Nat.testBit_lt_two_pow (by omega : b < 2 ^ (i - 31)),
        Nat.testBit_lt_two_pow (by omega : 1 - b < 2 ^ (i - 31))]
      simp [h31]
    · have : i = 31 := by omega
      subst this
      obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
      all_goals decide

theorem expField_neg (x : BitVec 32) : expField (neg x) = expField x := by
  have := x.isLt; unfold expField; rw [neg_toNat]; omega

theorem fracField_neg (x : BitVec 32) : fracField (neg x) = fracField x := by
  have := x.isLt; unfold fracField; rw [neg_toNat]; omega

theorem signBit_neg (x : BitVec 32) : signBit (neg x) = !signBit x := by
  have := x.isLt; unfold signBit; rw [neg_toNat]
  by_cases h : 2 ^ 31 ≤ x.toNat
  · have : ¬ 2 ^ 31 ≤ (x.toNat + 2 ^ 31) % 2 ^ 32 := by omega
    simp [h, this]
  · have : 2 ^ 31 ≤ (x.toNat + 2 ^ 31) % 2 ^ 32 := by omega
    simp [h, this]

theorem isNaN_neg (x : BitVec 32) : isNaN (neg x) = isNaN x := by
  simp only [isNaN, expField_neg, fracField_neg]

theorem isInf_neg (x : BitVec 32) : isInf (neg x) = isInf x := by
  simp only [isInf, expField_neg, fracField_neg]

theorem units_neg (x : BitVec 32) : units (neg x) = units x := by
  simp only [units, expField_neg, fracField_neg]

/-- `0 - x` is a NaN for a NaN `x`. -/
theorem isNaN_nxVal {x : BitVec 32} (h : isNaN x = true) : isNaN (nxVal rne x) = true := by
  show isNaN (addWith ofRat (ofDecimal 0 1) (neg x)) = true
  simp only [addWith, isNaN_neg, h, Bool.or_true, if_true]
  decide

/-- `signed true m` has its sign bit set. -/
theorem signBit_signed_true (m : Nat) (hm : m < 2 ^ 31) : signBit (signed true m) = true := by
  simp only [signBit, signed, if_true, BitVec.toNat_ofNat]
  have : (2 ^ 31 + m) % 2 ^ 32 = 2 ^ 31 + m := Nat.mod_eq_of_lt (by omega)
  rw [this]; simp

/-- `0 - x` is negative for a finite `x` with `signBit x = false` and `units x ≠ 0`. -/
theorem signBit_nxVal {x : BitVec 32} (hf : isFinite x = true) (hs : signBit x = false)
    (hu : units x ≠ 0) : signBit (nxVal rne x) = true := by
  have hn : isNaN x = false := not_isNaN_of_isFinite hf
  have hi : isInf x = false := not_isInf_of_isFinite hf
  have hsu : signedUnits (neg x) = -(units x : Int) := by
    simp [signedUnits, signBit_neg, hs, units_neg]
  have h0 : signedUnits (0x00000000 : BitVec 32) = 0 := by decide
  show signBit (addWith ofRat (ofDecimal 0 1) (neg x)) = true
  have hz : ofDecimal 0 1 = 0x00000000 := by decide
  rw [hz]
  simp only [addWith, isNaN_neg, isInf_neg, hn, hi, show isNaN (0x00000000 : BitVec 32) = false by decide,
    show isInf (0x00000000 : BitVec 32) = false by decide, Bool.or_false, Bool.false_eq_true, if_false,
    roundSum, h0, hsu, Int.zero_add]
  rw [if_neg (by omega)]
  have hd : decide (-(units x : Int) < 0) = true := by simp; omega
  simp only [ofRat, hd]
  apply signBit_signed_true
  have : roundMag (-(units x : Int)).natAbs 1 ≤ infMag := Nat.min_le_right _ _
  simp only [infMag] at this; omega

/-! ## The clamp: H2 -/

/-- Between `1` and `254` (exclusive), `u32(t)` is between `1` and `253`. -/
theorem toU32_between (t : BitVec 32) (h1 : lt 0x3F800000 t = true) (h2 : lt t 0x437E0000 = true) :
    ∃ n, 1 ≤ n ∧ n ≤ 253 ∧ toU32 t = some (BitVec.ofNat 32 n) := by
  simp only [lt, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, su_one, su_top] at h1 h2
  have h1 := h1.2
  have h2 := h2.2
  cases hb : signBit t
  · simp only [signedUnits, hb, Bool.false_eq_true, if_false] at h1 h2
    have hu1 : 2 ^ 149 < units t := by omega
    have hu2 : units t < 254 * 2 ^ 149 := by omega
    have hfin : isFinite t = true := by
      cases hfe : isFinite t
      · exfalso
        have he : expField t = 255 := by simpa [isFinite] using hfe
        have : 2 ^ 23 * 2 ^ 254 ≤ units t := by
          unfold units; rw [if_neg (by omega), he]
          exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        have hlt : 254 * 2 ^ 149 < 2 ^ 23 * 2 ^ 254 := by decide
        omega
      · rfl
    refine ⟨units t / 2 ^ 149, ?_, ?_, ?_⟩
    · exact (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
    · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by decide)).2 (by omega))
    · unfold toU32
      rw [if_neg (by simp [hfin]), if_neg (by simp [hb]), if_pos (by
        have : 254 * 2 ^ 149 < 2 ^ 181 := by decide
        omega)]
  · simp only [signedUnits, hb, if_true] at h1 h2
    omega

/-- The bit cast of `n << 23` has a value for each `n` from `1` to `254`. -/
theorem ofBits_shift_all :
    (List.range 255).all (fun n => n == 0 || (ofBits (BitVec.ofNat 32 n <<< 23)).isSome) = true := by
  decide +kernel

theorem ofBits_shift {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 254) :
    ∃ s, ofBits (BitVec.ofNat 32 n <<< 23) = some s := by
  have := List.all_eq_true.1 ofBits_shift_all n (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h | h
  · omega
  · exact Option.isSome_iff_exists.1 h

/-- The scale of the clamped argument has a value on every bit pattern. -/
theorem sVal_clamp (t : BitVec 32) : ∃ s, sVal rne (clampVal rne t) = some s := by
  obtain ⟨-, -, -, -, -, hone, htop⟩ := lit_bits
  simp only [clampVal, rne_lt, hone, htop]
  by_cases h2 : lt t 0x437E0000 = true
  · rw [if_pos h2]
    by_cases h1 : lt 0x3F800000 t = true
    · rw [if_pos h1]
      obtain ⟨n, hn1, hn2, hu⟩ := toU32_between t h1 h2
      obtain ⟨s, hs⟩ := ofBits_shift hn1 (by omega : n ≤ 254)
      exact ⟨s, by show (toU32 t).bind (fun w => ofBits (w <<< 23)) = _; rw [hu]; exact hs⟩
    · rw [if_neg h1]; exact ⟨_, rfl⟩
  · rw [if_neg h2]; exact ⟨_, rfl⟩

/-- **H2**: the program has a value on every bit pattern. -/
theorem total (x : BitVec 32) : ∃ z, program.eval [.inr x] = some z := by
  rw [program_eval]
  obtain ⟨s, hs⟩ := sVal_clamp (tVal rne (argVal rne x))
  exact ⟨_, by simp only [value, expC, hs]; rfl⟩

/-- `value` is `pick` of the splice's value. -/
theorem value_eq_pick (x : BitVec 32) :
    ∃ e, value rne x = some (pick rne x e) := by
  obtain ⟨s, hs⟩ := sVal_clamp (tVal rne (argVal rne x))
  exact ⟨_, by simp only [value, expC, hs]; rfl⟩

/-! ## The special values: H3 -/

/-- **H3 (a)**: a NaN gives itself, the same bits. -/
theorem value_of_isNaN {x : BitVec 32} (h : isNaN x = true) : value rne x = some x := by
  obtain ⟨e, he⟩ := value_eq_pick x
  rw [he]
  have hnx := isNaN_nxVal h
  unfold pick
  rw [rne_lt, lt_of_isNaN_right _ hnx, if_neg Bool.false_ne_true, lt_of_isNaN_left h,
    if_neg Bool.false_ne_true, lt_of_isNaN_left h, if_neg Bool.false_ne_true,
    lt_of_isNaN_right _ h, if_neg Bool.false_ne_true]

/-- `+∞` and `-∞` give `+∞` and `+0` (by the kernel). -/
theorem value_inf : value rne 0x7F800000 = some 0x7F800000 ∧ value rne 0xFF800000 = some 0x00000000 := by
  decide +kernel

/-- **H3 (b)**: `+∞`, and a finite `x` that is not below `H`, give `+∞`. -/
theorem value_of_not_lt_H {x : BitVec 32}
    (h : x = 0x7F800000 ∨ (isFinite x = true ∧ lt x 0x42B17218 = false)) :
    value rne x = some 0x7F800000 := by
  rcases h with rfl | ⟨hf, hH⟩
  · exact value_inf.1
  obtain ⟨hP, hHl, hL, hz, -, hone, -⟩ := lit_bits
  have hn : isNaN x = false := not_isNaN_of_isFinite hf
  have hH0 := hH
  simp only [lt, hn, Bool.not_false, Bool.true_and, decide_eq_false_iff_not, Int.not_lt,
    show isNaN (0x42B17218 : BitVec 32) = false by decide] at hH
  -- `x ≥ H > 0`: positive, nonzero.
  have hpos : 0 < signedUnits x := by
    have : (0 : Int) < signedUnits (0x42B17218 : BitVec 32) := by decide
    omega
  have hs : signBit x = false := by
    cases hb : signBit x
    · rfl
    · simp [signedUnits, hb] at hpos; omega
  have hu : units x ≠ 0 := by
    simp [signedUnits, hs] at hpos; omega
  have hnx := signBit_nxVal hf hs hu
  have hsuP : signedUnits (0x42AE0001 : BitVec 32) < signedUnits (0x42B17218 : BitVec 32) := by decide
  have hxP : lt x 0x42AE0001 = false := by
    simp only [lt, hn, Bool.not_false, Bool.true_and, decide_eq_false_iff_not, Int.not_lt,
      show isNaN (0x42AE0001 : BitVec 32) = false by decide]; omega
  have hPx : lt 0x42AE0001 x = true := by
    simp only [lt, hn, Bool.not_false, Bool.and_true, decide_eq_true_eq,
      show isNaN (0x42AE0001 : BitVec 32) = false by decide, Bool.true_and]; omega
  have hLnx : lt 0x42CFF1B4 (nxVal rne x) = false := by
    simp only [lt, Bool.and_eq_false_iff]
    right
    simp only [decide_eq_false_iff_not, Int.not_lt, signedUnits, hnx, if_true]
    have : (0 : Int) ≤ signedUnits (0x42CFF1B4 : BitVec 32) := by decide
    simp only [signedUnits] at this
    omega
  obtain ⟨e, he⟩ := value_eq_pick x
  rw [he]
  have hinf : infVal rne x = 0x7F800000 := by
    simp only [infVal, rne_lt, hP, hone, hxP, Bool.false_eq_true, if_false]; decide +kernel
  unfold pick
  simp only [rne_lt, hP, hHl, hL, hLnx, hxP, hH0, hPx, hinf, Bool.false_eq_true, if_false, if_true]

/-- **H3 (c)**: `-∞`, and a finite `x` with `-L < 0 - x`, give `+0`. -/
theorem value_of_lt_nx {x : BitVec 32}
    (h : x = 0xFF800000 ∨ (isFinite x = true ∧ lt 0x42CFF1B4 (nxVal rne x) = true)) :
    value rne x = some 0x00000000 := by
  rcases h with rfl | ⟨-, hL⟩
  · exact value_inf.2
  obtain ⟨-, -, hLm, hz, -⟩ := lit_bits
  obtain ⟨e, he⟩ := value_eq_pick x
  rw [he]
  unfold pick
  rw [rne_lt, hLm, hL, if_pos rfl, hz]

/-! ## The clamp where `Exp.program` has a scale -/

/-- Where `u32(t)` is between `1` and `253`, the clamp keeps it. -/
theorem toU32_clamp {t : BitVec 32} {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 253)
    (ht : toU32 t = some (BitVec.ofNat 32 n)) : toU32 (clampVal rne t) = some (BitVec.ofNat 32 n) := by
  have hfin : isFinite t = true := by
    cases hf : isFinite t
    · simp [toU32, hf] at ht
    · rfl
  have hs : signBit t = false := by
    cases hb : signBit t
    · rfl
    · simp only [toU32, hfin, hb, Bool.not_true, Bool.false_eq_true, if_false, if_true,
        Option.some.injEq] at ht
      have := congrArg BitVec.toNat ht
      simp at this
      omega
  have hlt : units t < 2 ^ 181 := by
    refine Nat.lt_of_not_le fun hc => ?_
    simp [toU32, hfin, hs, Nat.not_lt.2 hc] at ht
  simp only [toU32, hfin, hs, hlt, Bool.not_true, Bool.false_eq_true, if_false, if_true,
    Option.some.injEq] at ht
  have hq : units t / 2 ^ 149 = n := by
    have := congrArg BitVec.toNat ht
    simp only [BitVec.toNat_ofNat] at this
    have : units t / 2 ^ 149 < 2 ^ 32 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by omega)
    omega
  have hu1 : 2 ^ 149 ≤ units t := by
    have := (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 149)).1 (hq ▸ h1); omega
  have hu2 : units t < 254 * 2 ^ 149 := by
    have := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 149)).1 (by omega : units t / 2 ^ 149 < 254)
    omega
  have hn : isNaN t = false := not_isNaN_of_isFinite hfin
  have hsu : signedUnits t = units t := by simp [signedUnits, hs]
  obtain ⟨-, -, -, -, -, hone, htop⟩ := lit_bits
  have htop' : lt t 0x437E0000 = true := by
    simp only [lt, hn, su_top, hsu, Bool.not_false, Bool.true_and, decide_eq_true_eq,
      show isNaN (0x437E0000 : BitVec 32) = false by decide]
    omega
  simp only [clampVal, rne_lt, hone, htop, htop', if_true]
  by_cases he : units t = 2 ^ 149
  · have hone' : lt 0x3F800000 t = false := by
      simp only [lt, hn, su_one, hsu, Bool.not_false, Bool.and_true, decide_eq_false_iff_not,
        show isNaN (0x3F800000 : BitVec 32) = false by decide, Bool.true_and]
      omega
    have hn1 : n = 1 := by rw [he] at hq; simpa using hq.symm
    rw [hone', if_neg Bool.false_ne_true, hn1]
    decide
  · have hone' : lt 0x3F800000 t = true := by
      simp only [lt, hn, su_one, hsu, Bool.not_false, Bool.and_true, decide_eq_true_eq,
        show isNaN (0x3F800000 : BitVec 32) = false by decide, Bool.true_and]
      omega
    rw [hone', if_pos rfl]
    simp [toU32, hfin, hs, hlt, hq]

/-- Where `u32(t)` is between `1` and `253`, the clamped splice is `Exp.value`. -/
theorem expC_eq_value {a : BitVec 32} {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 253)
    (ht : toU32 (tVal rne a) = some (BitVec.ofNat 32 n)) : expC rne a = Exp.value rne a := by
  have hs : sVal rne (clampVal rne (tVal rne a)) = sVal rne (tVal rne a) := by
    show (toU32 _).bind _ = (toU32 _).bind _
    rw [toU32_clamp h1 h2 ht, ht]
  simp only [expC, Exp.value, hs]

/-- The sentence "the clamped splice has the value of `Exp.value` wherever `Exp.value` has one"
of H4 is refuted: at `119.5` (`0x42EF0000`), `u32(t) = 299 = 256 + 43`, whose shifted word is a normal
negative pattern, so `Exp.value` has a value (`-6.8·10^-26`), and the clamp gives another. -/
theorem expC_ne_value : Exp.value rne 0x42EF0000 = some 0x95A92357 ∧
    expC rne 0x42EF0000 ≠ Exp.value rne 0x42EF0000 := by
  decide +kernel

/-- Recorded, not claimed (PREREGISTRATION.md, section 9): beyond `87`, `Exp.value` itself has a
value at `88` (`k = 127`) but none at `-88` (`u32(t) = 0`) nor at `H`'s predecessor. -/
theorem exp_value_beyond : Exp.value rne 0x42B00000 = some 0x7EF882B7 ∧
    Exp.value rne 0xC2B00000 = none ∧ Exp.value rne 0x42B17217 = none := by
  decide +kernel

end ExpTotal
