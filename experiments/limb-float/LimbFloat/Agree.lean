import LimbFloat.Words
import BinaryFormat.Ops
import BinaryFormat.Encoding

/-!
# Agreement with the format model at binary64

The specification is not written here: it is the model of experiments/binary-format
(`BinaryFormat.Format`, `BinaryFormat.Ops`), which is stated once for every binary format, at
its instance `BinaryFormat.binary64`: `BinaryFormat.decode` reads a bit pattern as a value,
`BinaryFormat.mul` is the exact product rounded once by `BinaryFormat.round`, with the zeros,
subnormals, infinities and the NaN of IEEE 754, and `BinaryFormat.encode` is the bit pattern of
a value.

`mulBits_agrees`: for bit patterns `a` and `b` in the domain `InDomain a b`, the 64 bits that
`mulBits` computes on `u32` words are the encoding of the model's product, rounded to nearest
with ties to even. `InDomain` is a condition on the fields of the bit patterns that can be
computed; `inDomain_iff` states it on the model: both operands are normal numbers, their exact
product is at least the smallest positive normal number, and the model's product is finite.

The proof computes the model's rounding of a product of two normal numbers in closed form
(`round_product`, `mul_normal`): the exact product of the significands `P` has 105 or 106 bits
(`topBit`), the model rounds it at 53 significant bits, which is `rounded P`, and the result
overflows exactly when the exponent field would exceed `2046`.
-/

namespace LimbFloat

open BinaryFormat

/-! ## The model's rounding of a product of two significands -/

theorem binary64_unitNum : binary64.unitNum = 1 := by decide

/-- One unit of binary64 is `2^-1074`: `binary64.unitDen` is `2 ^ (-binary64.qmin).toNat` by
definition, and that exponent is `1074`. The theorems below take the exponent as a variable `u`
with `u = 1074`, so that no tactic evaluates `2^1074`. -/
theorem binary64_qmin : (-binary64.qmin).toNat = 1074 := by decide

theorem binary64_unitDen : binary64.unitDen = 2 ^ (-binary64.qmin).toNat := rfl

theorem topBit_le (P : Nat) : topBit P ≤ 1 := by
  unfold topBit; split <;> omega

theorem pow_topBit_le {P : Nat} (h : 2 ^ 104 ≤ P) : 2 ^ (104 + topBit P) ≤ P := by
  unfold topBit; split
  · exact h
  · show 2 ^ 105 ≤ P; omega

theorem lt_pow_topBit {P : Nat} (h : P < 2 ^ 106) : P < 2 ^ (105 + topBit P) := by
  unfold topBit; split
  · show P < 2 ^ 105; omega
  · exact h

/-- The rounded product of two significands has 53 bits, or is `2^53`. -/
theorem rounded_bounds {P : Nat} (h1 : 2 ^ 104 ≤ P) (h2 : P < 2 ^ 106) :
    2 ^ 52 ≤ rounded P ∧ rounded P ≤ 2 ^ 53 := by
  unfold rounded rneNat topBit
  by_cases hlt : P < 2 ^ 105
  · rw [if_pos hlt]; split <;> omega
  · rw [if_neg hlt]; split <;> omega

/-- A product of 106 bits of two significands of 53 bits never rounds up to `2^53`: it is at
most `(2^53 - 1)^2`, whose quotient by `2^53` is `2^53 - 2`. So the carry of the rounded
significand into the exponent occurs only for a product of 105 bits. -/
theorem carryOut_of_topBit {P : Nat} (h : P ≤ (2 ^ 53 - 1) * (2 ^ 53 - 1)) (ht : topBit P = 1) :
    carryOut P = 0 := by
  unfold carryOut rounded rneNat
  rw [ht]
  split <;> split <;> omega

/-- `rneNat` is the rounding rule of the model: the quotient, plus one exactly when
`BinaryFormat.Mode.up` at `nearestEven` says so (for either sign). -/
theorem rneNat_eq_up (neg : Bool) (N D : Nat) :
    rneNat N D = if Mode.up .nearestEven neg (N / D) (N % D) D then N / D + 1 else N / D := by
  simp only [Mode.up, rneNat, decide_eq_true_eq]

/-- **The model's rounding of `P · 2^k` units of binary64**, for a product `P` of two
significands of 53 bits (`2^104 ≤ P < 2^106`) that is at least `2^52` units, the smallest
positive normal number (`1022 ≤ k + topBit P`; one unit is `2^-1074`, so `P · 2^k` units are
written with the denominator `2^u` for `u = 1074`): the significand is `rounded P`, written `2^52` one
binade higher when it is `2^53`, and the result is an infinity when the exponent is above the
range. -/
theorem round_product (neg : Bool) (P k u : Nat) (hu : u = 1074) (h1 : 2 ^ 104 ≤ P) (h2 : P < 2 ^ 106)
    (hk : 1022 ≤ k + topBit P) :
    round binary64 .nearestEven neg (P * 2 ^ k) (2 ^ u) =
      if 3069 < k + 2 + topBit P + carryOut P then .inf neg
      else .fin neg (if carryOut P = 1 then 2 ^ 52 else rounded P)
        (k + 2 + topBit P + carryOut P - 1024) := by
  obtain ⟨s, hs⟩ : ∃ s, k + topBit P = 1022 + s := ⟨k + topBit P - 1022, by omega⟩
  have e1 : 2 ^ (52 + s) * 2 ^ u = 2 ^ (104 + topBit P) * 2 ^ k := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have e2 : 2 ^ (53 + s) * 2 ^ u = 2 ^ (105 + topBit P) * 2 ^ k := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have e3 : 2 ^ u * 2 ^ s = 2 ^ (52 + topBit P) * 2 ^ k := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hk0 : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hq0 : 0 < 2 ^ u := Nat.pow_pos (by decide)
  have hlo : 2 ^ (52 + s) ≤ P * 2 ^ k / 2 ^ u := by
    rw [Nat.le_div_iff_mul_le hq0, e1]; exact Nat.mul_le_mul_right _ (pow_topBit_le h1)
  have hhi : P * 2 ^ k / 2 ^ u < 2 ^ (53 + s) := by
    rw [Nat.div_lt_iff_lt_mul hq0, e2]; exact Nat.mul_lt_mul_of_pos_right (lt_pow_topBit h2) hk0
  have h0 : P * 2 ^ k / 2 ^ u ≠ 0 := by
    have : 0 < 2 ^ (52 + s) := Nat.pow_pos (by decide)
    omega
  have hul : ulpExp binary64 (P * 2 ^ k) (2 ^ u) = s := by
    unfold ulpExp
    rw [ilog2_eq]
    have ha : 52 + s ≤ (P * 2 ^ k / 2 ^ u).log2 := (Nat.le_log2 h0).2 hlo
    have hb : (P * 2 ^ k / 2 ^ u).log2 < 53 + s := (Nat.log2_lt h0).2 hhi
    show _ - 52 = s
    omega
  have hsig : roundSig binary64 .nearestEven neg (P * 2 ^ k) (2 ^ u) = rounded P := by
    unfold roundSig
    simp only [hul]
    rw [e3, Nat.mul_div_mul_right _ _ hk0, Nat.mul_mod_mul_right,
      Mode.up_mul_right _ _ _ _ _ _ hk0]
    simp only [Mode.up, rounded, rneNat, decide_eq_true_eq]
  have hprec : (2 : Nat) ^ binary64.prec = 2 ^ 53 := rfl
  have hprec1 : (2 : Nat) ^ (binary64.prec - 1) = 2 ^ 52 := rfl
  have hspan : binary64.span = 2045 := by decide
  have hover : overflow binary64 .nearestEven neg = .inf neg := rfl
  unfold round
  simp only [hul, hsig, hprec, hprec1, hspan, hover]
  unfold carryOut
  by_cases hc : rounded P = 2 ^ 53
  · simp only [if_pos hc]
    by_cases ho : 2045 < s + 1
    · rw [if_pos ho, if_pos (by omega)]
    · rw [if_neg ho, if_neg (by omega), if_pos True.intro,
        show k + 2 + topBit P + 1 - 1024 = s + 1 by omega]
  · simp only [if_neg hc]
    by_cases ho : 2045 < s
    · rw [if_pos ho, if_pos (by omega)]
    · rw [if_neg ho, if_neg (by omega), if_neg Nat.zero_ne_one,
        show k + 2 + topBit P + 0 - 1024 = s by omega]

/-- **The model's product of two normal numbers of binary64**, given by their signs, fraction
fields `Ta`, `Tb` and exponent fields `Ea`, `Eb`, when the exact product is at least the
smallest positive normal number (`1024 ≤ Ea + Eb + topBit P`). -/
theorem mul_normal (sa sb : Bool) (Ta Tb Ea Eb : Nat) (hTa : Ta < 2 ^ 52) (hTb : Tb < 2 ^ 52)
    (hEa : 1 ≤ Ea) (hEb : 1 ≤ Eb)
    (hk : 1024 ≤ Ea + Eb + topBit ((2 ^ 52 + Ta) * (2 ^ 52 + Tb))) :
    mul binary64 .nearestEven (.fin sa (2 ^ 52 + Ta) (Ea - 1)) (.fin sb (2 ^ 52 + Tb) (Eb - 1)) =
      if 3069 < Ea + Eb + topBit ((2 ^ 52 + Ta) * (2 ^ 52 + Tb)) +
          carryOut ((2 ^ 52 + Ta) * (2 ^ 52 + Tb)) then .inf (sa != sb)
      else .fin (sa != sb)
        (if carryOut ((2 ^ 52 + Ta) * (2 ^ 52 + Tb)) = 1 then 2 ^ 52
          else rounded ((2 ^ 52 + Ta) * (2 ^ 52 + Tb)))
        (Ea + Eb + topBit ((2 ^ 52 + Ta) * (2 ^ 52 + Tb)) +
          carryOut ((2 ^ 52 + Ta) * (2 ^ 52 + Tb)) - 1024) := by
  have h1 : 2 ^ 52 * 2 ^ 52 ≤ (2 ^ 52 + Ta) * (2 ^ 52 + Tb) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (2 ^ 52 + Ta) * (2 ^ 52 + Tb) < 2 ^ 53 * 2 ^ 53 :=
    Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  have hp : (2 ^ 52 + Ta) * 2 ^ (Ea - 1) * ((2 ^ 52 + Tb) * 2 ^ (Eb - 1)) * 1 =
      (2 ^ 52 + Ta) * (2 ^ 52 + Tb) * 2 ^ (Ea - 1 + (Eb - 1)) := by
    rw [Nat.mul_one, Nat.mul_mul_mul_comm, ← Nat.pow_add]
  simp only [mul]
  rw [binary64_unitNum, binary64_unitDen, hp]
  generalize (2 ^ 52 + Ta) * (2 ^ 52 + Tb) = P at *
  rw [round_product _ P _ _ binary64_qmin h1 h2 (by omega)]
  have e : Ea - 1 + (Eb - 1) + 2 = Ea + Eb := by omega
  rw [e]

/-! ## Bit patterns -/

/-- The value of a 64-bit pattern in the model. -/
def dec (x : BitVec 64) : Val := decode binary64 x.toNat

/-- The sign of a 64-bit pattern, as in the model. -/
def negOf (x : BitVec 64) : Bool := signField binary64 x.toNat

/-- A normal number: the exponent field is neither `0` (zeros and subnormals) nor `2047`
(infinities and NaNs). -/
def IsNormal (x : BitVec 64) : Prop := 1 ≤ expF x ∧ expF x ≤ 2046

instance (x : BitVec 64) : Decidable (IsNormal x) := inferInstanceAs (Decidable (_ ∧ _))

theorem negOf_toNat (x : BitVec 64) : (negOf x).toNat = sgnF x := by
  have h := x.isLt
  have e : x.toNat / 2 ^ 52 / 2 ^ 11 = x.toNat / 2 ^ 63 := by omega
  have h2 : x.toNat / 2 ^ 63 < 2 := by omega
  show (x.toNat / 2 ^ 52 / 2 ^ 11 % 2 == 1).toNat = x.toNat / 2 ^ 63
  rw [e]
  generalize x.toNat / 2 ^ 63 = z at h2
  rcases (by omega : z = 0 ∨ z = 1) with h | h <;> rw [h] <;> rfl

/-- A normal bit pattern is, in the model, the finite value with the significand `2^52` plus
the fraction field and the exponent of the exponent field. -/
theorem dec_normal {x : BitVec 64} (h : IsNormal x) :
    dec x = .fin (negOf x) (2 ^ 52 + fracF x) (expF x - 1) := by
  obtain ⟨h1, h2⟩ := h
  have hE : expField binary64 x.toNat = expF x := rfl
  have hT : fracField binary64 x.toNat = fracF x := rfl
  have hb : 2 ^ binary64.ebits - 1 = 2047 := rfl
  have hp : (2 : Nat) ^ (binary64.prec - 1) = 2 ^ 52 := rfl
  unfold dec decode
  simp only [hE, hT, hb, hp]
  rw [if_neg (by omega), if_neg (by omega)]
  rfl

/-- The 64 bits of a normal value of the model: sign, exponent field and fraction. -/
theorem encode_normal (s : Bool) {m e : Nat} (hm : 2 ^ 52 ≤ m) :
    encode binary64 (.fin s m e) = s.toNat * 2 ^ 63 + (e + 1) * 2 ^ 52 + (m - 2 ^ 52) := by
  have hp : (2 : Nat) ^ (binary64.prec - 1) = 2 ^ 52 := rfl
  have hb : (2 : Nat) ^ binary64.ebits = 2 ^ 11 := rfl
  simp only [encode, pack, hp, hb]
  rw [if_neg (by omega)]
  omega

/-! ## The domain -/

/-- The exact product of the two values is at least `2^52` units, that is `2^-1022`, the
smallest positive normal number of binary64. -/
def AtLeastMinNormal (x y : Val) : Prop :=
  2 ^ 52 * binary64.unitDen ≤ x.units * y.units * binary64.unitNum

/-- The domain of `mulBits`, on the fields of the bit patterns: both operands are normal, the
exponent field that the exact product would have is at least `1`
(`1024 ≤ expF a + expF b + topBit P`), and the exponent field of the rounded product is at most
`2046` (`expSum a b ≤ 3069`). On the model: `inDomain_iff`. -/
def InDomain (a b : BitVec 64) : Prop :=
  IsNormal a ∧ IsNormal b ∧ 1024 ≤ expF a + expF b + topBit (sigProd a b) ∧ expSum a b ≤ 3069

instance (a b : BitVec 64) : Decidable (InDomain a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The model's product of two bit patterns in the domain: a finite normal value. -/
theorem mul_inDomain {a b : BitVec 64} (h : InDomain a b) :
    mul binary64 .nearestEven (dec a) (dec b) =
      .fin (negOf a != negOf b)
        (if carryOut (sigProd a b) = 1 then 2 ^ 52 else rounded (sigProd a b))
        (expSum a b - 1024) := by
  obtain ⟨ha, hb, hlo, hhi⟩ := h
  have hfa : fracF a < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hfb : fracF b < 2 ^ 52 := Nat.mod_lt _ (by decide)
  rw [dec_normal ha, dec_normal hb, mul_normal _ _ _ _ _ _ hfa hfb ha.1 hb.1 hlo]
  exact if_neg (by unfold expSum sigProd at hhi; omega)

/-- For normal operands, the exact product is at least the smallest positive normal number
exactly when the exponent field it would have is at least `1`. -/
theorem atLeastMinNormal_iff {a b : BitVec 64} (ha : IsNormal a) (hb : IsNormal b) :
    AtLeastMinNormal (dec a) (dec b) ↔ 1024 ≤ expF a + expF b + topBit (sigProd a b) := by
  have hfa : fracF a < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hfb : fracF b < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have h1 : 2 ^ 52 * 2 ^ 52 ≤ sigProd a b := Nat.mul_le_mul (by omega) (by omega)
  have h2 : sigProd a b < 2 ^ 53 * 2 ^ 53 := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  have hp : (2 ^ 52 + fracF a) * 2 ^ (expF a - 1) * ((2 ^ 52 + fracF b) * 2 ^ (expF b - 1)) * 1 =
      sigProd a b * 2 ^ (expF a - 1 + (expF b - 1)) := by
    rw [Nat.mul_one, Nat.mul_mul_mul_comm, ← Nat.pow_add, sigProd]
  unfold AtLeastMinNormal
  rw [dec_normal ha, dec_normal hb, binary64_unitNum, binary64_unitDen]
  simp only [Val.units]
  have hu := binary64_qmin
  generalize (-binary64.qmin).toNat = u at hu ⊢
  rw [hp, ← Nat.pow_add]
  obtain ⟨ha1, -⟩ := ha
  obtain ⟨hb1, -⟩ := hb
  generalize sigProd a b = P at *
  generalize hk : expF a - 1 + (expF b - 1) = k
  have hEk : expF a + expF b = k + 2 := by omega
  rw [hEk]
  have hk0 : 0 < 2 ^ k := Nat.pow_pos (by decide)
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro hlt
    have h3 : P * 2 ^ k < 2 ^ (105 + topBit P) * 2 ^ k :=
      Nat.mul_lt_mul_of_pos_right (lt_pow_topBit h2) hk0
    have h4 : 2 ^ (105 + topBit P) * 2 ^ k ≤ 2 ^ (52 + u) := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro h
    have h3 : 2 ^ (104 + topBit P) * 2 ^ k ≤ P * 2 ^ k :=
      Nat.mul_le_mul_right _ (pow_topBit_le h1)
    have h4 : 2 ^ (52 + u) ≤ 2 ^ (104 + topBit P) * 2 ^ k := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- **The domain, on the model.** `InDomain a b` holds exactly when both operands are normal
numbers, their exact product is at least the smallest positive normal number, and the model's
product, rounded to nearest-even, is finite. -/
theorem inDomain_iff (a b : BitVec 64) :
    InDomain a b ↔
      IsNormal a ∧ IsNormal b ∧ AtLeastMinNormal (dec a) (dec b) ∧
        ∃ s m e, mul binary64 .nearestEven (dec a) (dec b) = .fin s m e := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, (atLeastMinNormal_iff h.1 h.2.1).2 h.2.2.1, _, _, _, mul_inDomain h⟩
  · rintro ⟨ha, hb, hmin, s, m, e, hfin⟩
    have hlo := (atLeastMinNormal_iff ha hb).1 hmin
    refine ⟨ha, hb, hlo, ?_⟩
    have hfa : fracF a < 2 ^ 52 := Nat.mod_lt _ (by decide)
    have hfb : fracF b < 2 ^ 52 := Nat.mod_lt _ (by decide)
    rw [dec_normal ha, dec_normal hb, mul_normal _ _ _ _ _ _ hfa hfb ha.1 hb.1 hlo] at hfin
    apply Nat.le_of_not_lt
    intro hgt
    rw [if_pos (by unfold expSum sigProd at hgt; omega)] at hfin
    cases hfin

/-! ## Agreement -/

/-- **`mulBits` is the model's product on the domain.** For bit patterns `a` and `b` with
`InDomain a b`, the 64 bits computed on `u32` words are the encoding of
`BinaryFormat.mul binary64 .nearestEven` of the values of `a` and `b`: the exact product of two
normal numbers, rounded once to nearest with ties to even. -/
theorem mulBits_agrees {a b : BitVec 64} (h : InDomain a b) :
    (mulBits a b).toNat = encode binary64 (mul binary64 .nearestEven (dec a) (dec b)) := by
  have hmul := mul_inDomain h
  obtain ⟨ha, hb, hlo, hhi⟩ := h
  have hfa : fracF a < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hfb : fracF b < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have h1 : 2 ^ 52 * 2 ^ 52 ≤ sigProd a b := Nat.mul_le_mul (by omega) (by omega)
  have h2 : sigProd a b < 2 ^ 53 * 2 ^ 53 := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  have hR := rounded_bounds (P := sigProd a b) h1 h2
  have hc : carryOut (sigProd a b) ≤ 1 := by unfold carryOut; split <;> omega
  have hlo' : 1024 ≤ expSum a b := by unfold expSum; omega
  have hsign : (negOf a != negOf b).toNat = (sgnF a + sgnF b) % 2 := by
    rw [← negOf_toNat a, ← negOf_toNat b]
    cases negOf a <;> cases negOf b <;> rfl
  rw [mulBits_toNat a b hlo' hhi, hmul, encode_normal _ (by split <;> omega), hsign]
  have hcc : carryOut (sigProd a b) = 1 → rounded (sigProd a b) = 2 ^ 53 := by
    unfold carryOut; split
    · intro _; assumption
    · intro h; cases h
  generalize rounded (sigProd a b) = R at *
  generalize carryOut (sigProd a b) = c at *
  generalize expSum a b = E at *
  by_cases hc1 : c = 1
  · rw [if_pos hc1]; have := hcc hc1; subst hc1; omega
  · rw [if_neg hc1]; have : c = 0 := by omega
    subst this; omega

/-- The value, in the model, of the bits that `mulBits` computes is the model's product. -/
theorem dec_mulBits {a b : BitVec 64} (h : InDomain a b) :
    dec (mulBits a b) = mul binary64 .nearestEven (dec a) (dec b) := by
  unfold dec
  rw [mulBits_agrees h]
  exact decode_encode binary64 (by decide) _ (mul_canonical binary64 (by decide) _ _ _)

/-- The result of `mulBits` on the domain is a normal number. -/
theorem mulBits_isNormal {a b : BitVec 64} (h : InDomain a b) : IsNormal (mulBits a b) := by
  have hfa : fracF a < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hfb : fracF b < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have h1 : 2 ^ 52 * 2 ^ 52 ≤ sigProd a b := Nat.mul_le_mul (by omega) (by omega)
  have h2 : sigProd a b < 2 ^ 53 * 2 ^ 53 := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  have hR := rounded_bounds (P := sigProd a b) h1 h2
  have hcc : (carryOut (sigProd a b) = 0 ∧ rounded (sigProd a b) < 2 ^ 53) ∨
      (carryOut (sigProd a b) = 1 ∧ rounded (sigProd a b) = 2 ^ 53) := by
    unfold carryOut; split
    · right; exact ⟨rfl, by assumption⟩
    · left; exact ⟨rfl, by omega⟩
  obtain ⟨-, -, hlo, hhi⟩ := h
  have hlo' : 1024 ≤ expSum a b := by unfold expSum; omega
  have hs : (sgnF a + sgnF b) % 2 ≤ 1 := by omega
  unfold IsNormal expF
  rw [mulBits_toNat a b hlo' hhi]
  generalize rounded (sigProd a b) = R at *
  generalize carryOut (sigProd a b) = c at *
  generalize expSum a b = E at *
  generalize (sgnF a + sgnF b) % 2 = s at *
  obtain ⟨rfl, hR'⟩ | ⟨rfl, hR'⟩ := hcc <;> omega

end LimbFloat
