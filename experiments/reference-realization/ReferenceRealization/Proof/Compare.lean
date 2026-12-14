import ReferenceRealization.Proof.Decode
import ReferenceRealization.Compare

/-!
# The comparison reads the enclosure correctly

Over ℝ, for every input `x` and result `z` on which `measureWith` returns a measure, with
`x` and `z` read as `bitsVal` (`Evidentc.Binary32.signedUnits · 2^-149`, the program's reading)
and `u = 2^-24`:

* a confirmation is sound: `within` implies `|z - e^x| ≤ 6·u·e^x` (`measureWith_within_sound`);
* a refutation is sound: `outside` implies `6·u·e^x < |z - e^x|` (`measureWith_outside_sound`);
* every printed bracket contains the quantity it brackets (`measureWith_brackets`): the relative
  error in units of `u`, the error in units of `ulp(z)` and the signed error in units of
  `ulp(z)`.

They follow from `enclose_sound` and `decode_val`; the comparison adds no assumption.
-/

-- `^` on `ℝ` is `npowRec`, and Mathlib's `Real.lt` and `Real.mul` are no longer irreducible, so
-- putting a type such as `1 / 2 ^ 24 * H * 6 < x` in weak head normal form (the elaborator does
-- it to the type of every term it elaborates) would unfold `2 ^ 24` one multiplication at a time,
-- past the maximum recursion depth. No proof here unfolds `npowRec`.
attribute [local irreducible] npowRec

namespace ReferenceRealization

open Evidentc Evidentc.Binary32

/-- A finite binary32 bit pattern read over ℝ, as the program's semantics reads it. -/
noncomputable def bitsVal (x : BitVec 32) : ℝ := (signedUnits x : ℝ) * 2 ^ (-149 : ℤ)

namespace Q

theorem le_iff {a b : Q} (ha : a.Pos) (hb : b.Pos) : a.le b = true ↔ a.val ≤ b.val := by
  have h1 : (0 : ℝ) < a.den := by exact_mod_cast ha
  have h2 : (0 : ℝ) < b.den := by exact_mod_cast hb
  simp only [Q.le, decide_eq_true_eq, Q.val]
  rw [div_le_div_iff₀ h1 h2]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem lt_iff {a b : Q} (ha : a.Pos) (hb : b.Pos) : a.lt b = true ↔ a.val < b.val := by
  have h1 : (0 : ℝ) < a.den := by exact_mod_cast ha
  have h2 : (0 : ℝ) < b.den := by exact_mod_cast hb
  simp only [Q.lt, decide_eq_true_eq, Q.val]
  rw [div_lt_div_iff₀ h1 h2]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem max_pos {a b : Q} (ha : a.Pos) (hb : b.Pos) : (Q.max a b).Pos := by
  unfold Q.max; split <;> assumption

theorem max_val {a b : Q} (ha : a.Pos) (hb : b.Pos) : (Q.max a b).val = Max.max a.val b.val := by
  unfold Q.max
  split
  · next h => rw [max_eq_right ((le_iff ha hb).1 h)]
  · next h =>
    have : ¬ a.val ≤ b.val := fun h' => h ((le_iff ha hb).2 h')
    rw [max_eq_left (not_le.1 this).le]

theorem div_spec {a b : Q} (ha : a.Pos) (hb : b.Pos) (hbv : 0 < b.val) :
    (a.div b).Pos ∧ (a.div b).val = a.val / b.val := by
  have hd : (0 : ℝ) < b.den := by exact_mod_cast hb
  have hn : 0 < b.num := by
    have : (0 : ℝ) < b.num := by
      have := _root_.mul_pos hbv hd
      rwa [Q.val, div_mul_cancel₀ _ hd.ne'] at this
    exact_mod_cast this
  have hnot : ¬ b.num < 0 := by omega
  have hcast : ((b.num.toNat : Nat) : ℝ) = (b.num : ℝ) := by
    have : ((b.num.toNat : Nat) : Int) = b.num := Int.toNat_of_nonneg hn.le
    exact_mod_cast this
  have had : (a.den : ℝ) ≠ 0 := Q.den_ne ha
  have hnr : (b.num : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold Q.div
  rw [if_neg hnot]
  refine ⟨Nat.mul_pos ha (by omega), ?_⟩
  simp only [Q.val]
  push_cast
  rw [hcast]
  field_simp

theorem ofNat_pos (n : Nat) : (Q.ofNat n).Pos := Nat.one_pos
theorem ofNat_val (n : Nat) : (Q.ofNat n).val = n := by simp [Q.ofNat, Q.val]

end Q

theorem uQ_pos : uQ.Pos := Nat.two_pow_pos 24
theorem uQ_val : uQ.val = 1 / 2 ^ 24 := by simp [uQ, Q.val]; norm_num

theorem ulpOf_pos (z : BitVec 32) : (ulpOf z).Pos := D.toQ_pos _
theorem ulpOf_val_pos (z : BitVec 32) : 0 < (ulpOf z).val := by
  rw [ulpOf, D.toQ_val, D.val]
  simp only [Int.cast_one, one_mul]
  exact zpow_pos (by norm_num) _

/-- What a measure is made of. -/
theorem measureWith_spec {x z : BitVec 32} {m : Measure} (h : measureWith x z = some m) :
    ∃ xd zd lo hi, decode x.toNat = some xd ∧ decode z.toNat = some zd ∧
      enclose xd = some (lo, hi) ∧ 0 < lo.val ∧ m = measureOf x z zd lo hi := by
  unfold measureWith at h
  split at h
  · next xd zd hx hz =>
    split at h
    · next lo hi he =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        have hlo := (Q.lt_iff Q.zero_pos (D.toQ_pos lo)).1 hc.2
        rw [Q.zero_val, D.toQ_val] at hlo
        exact ⟨xd, zd, lo, hi, hx, hz, he, hlo, (Option.some.inj h).symm⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- The two readings of the enclosure, over ℝ: an upper bound of `|z - e|` and a lower one. -/
theorem enclosure_reading {L H Z E : ℝ} (hL : L ≤ E) (hH : E ≤ H) :
    |Z - E| ≤ max |Z - L| |H - Z| ∧ max 0 (max (L - Z) (Z - H)) ≤ |Z - E| := by
  constructor
  · rcases le_total Z E with h | h
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg (show (0 : ℝ) ≤ H - Z by linarith)]
      exact le_max_of_le_right (by linarith)
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (show (0 : ℝ) ≤ Z - L by linarith)]
      exact le_max_of_le_left (by linarith)
  · have h1 := neg_abs_le (Z - E)
    have h2 := le_abs_self (Z - E)
    exact max_le (abs_nonneg _) (max_le (by linarith) (by linarith))

/-- The quantities of a measure over ℝ, from `enclose_sound` and `decode_val`. -/
theorem measureWith_reals {x z : BitVec 32} {m : Measure} (h : measureWith x z = some m) :
    ∃ L H : ℝ, isFinite x = true ∧ isFinite z = true ∧ 0 < L ∧
      L ≤ Real.exp (bitsVal x) ∧ Real.exp (bitsVal x) ≤ H ∧
      (m.within = true ↔ max |bitsVal z - L| |H - bitsVal z| ≤ 1 / 2 ^ 24 * L * 6) ∧
      (m.outside = true ↔ 1 / 2 ^ 24 * H * 6 < max 0 (max (L - bitsVal z) (bitsVal z - H))) ∧
      m.relUp.val = max |bitsVal z - L| |H - bitsVal z| / (1 / 2 ^ 24 * L) ∧
      m.relLow.val = max 0 (max (L - bitsVal z) (bitsVal z - H)) / (1 / 2 ^ 24 * H) ∧
      m.ulpUp.val = max |bitsVal z - L| |H - bitsVal z| / (ulpOf z).val ∧
      m.ulpLow.val = max 0 (max (L - bitsVal z) (bitsVal z - H)) / (ulpOf z).val ∧
      m.signedLow.val = (bitsVal z - H) / (ulpOf z).val ∧
      m.signedUp.val = (bitsVal z - L) / (ulpOf z).val := by
  obtain ⟨xd, zd, lo, hi, hx, hz, he, hlo, rfl⟩ := measureWith_spec h
  have hxf : isFinite x = true := by rw [← decode_finite, hx]; rfl
  have hzf : isFinite z = true := by rw [← decode_finite, hz]; rfl
  have hxv : xd.val = bitsVal x := decode_val x hx
  have hzv : zd.val = bitsVal z := decode_val z hz
  obtain ⟨h1, h2⟩ := enclose_sound he
  rw [hxv] at h1 h2
  have hH : 0 < hi.val := lt_of_lt_of_le (Real.exp_pos _) h2
  have pl := D.toQ_pos lo
  have ph := D.toQ_pos hi
  have pz := D.toQ_pos zd
  have pb := Q.sub_pos pz pl
  have pa := Q.sub_pos ph pz
  have pe := Q.max_pos (Q.abs_pos pb) (Q.abs_pos pa)
  have pd := Q.max_pos Q.zero_pos (Q.max_pos (Q.sub_pos pl pz) (Q.sub_pos pz ph))
  have pul := Q.mul_pos uQ_pos pl
  have puh := Q.mul_pos uQ_pos ph
  have vul : (uQ.mul lo.toQ).val = 1 / 2 ^ 24 * lo.val := by
    rw [Q.mul_val uQ_pos pl, uQ_val, D.toQ_val]
  have vuh : (uQ.mul hi.toQ).val = 1 / 2 ^ 24 * hi.val := by
    rw [Q.mul_val uQ_pos ph, uQ_val, D.toQ_val]
  have ve : (Q.max (zd.toQ.sub lo.toQ).abs (hi.toQ.sub zd.toQ).abs).val =
      max |bitsVal z - lo.val| |hi.val - bitsVal z| := by
    rw [Q.max_val (Q.abs_pos pb) (Q.abs_pos pa), Q.abs_val pb, Q.abs_val pa, Q.sub_val pz pl,
      Q.sub_val ph pz, D.toQ_val, D.toQ_val, D.toQ_val, hzv]
  have vd : (Q.max Q.zero (Q.max (lo.toQ.sub zd.toQ) (zd.toQ.sub hi.toQ))).val =
      max 0 (max (lo.val - bitsVal z) (bitsVal z - hi.val)) := by
    rw [Q.max_val Q.zero_pos (Q.max_pos (Q.sub_pos pl pz) (Q.sub_pos pz ph)), Q.zero_val,
      Q.max_val (Q.sub_pos pl pz) (Q.sub_pos pz ph), Q.sub_val pl pz, Q.sub_val pz ph,
      D.toQ_val, D.toQ_val, D.toQ_val, hzv]
  have hu : (0 : ℝ) < 1 / 2 ^ 24 := by norm_num
  have up := ulpOf_val_pos z
  refine ⟨lo.val, hi.val, hxf, hzf, hlo, h1, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [measureOf]
    rw [Q.le_iff pe (Q.mul_pos pul (Q.ofNat_pos _)), Q.mul_val pul (Q.ofNat_pos _), Q.ofNat_val,
      ve, vul]
    norm_num [provenU]
  · simp only [measureOf]
    rw [Q.lt_iff (Q.mul_pos puh (Q.ofNat_pos _)) pd, Q.mul_val puh (Q.ofNat_pos _), Q.ofNat_val,
      vd, vuh]
    norm_num [provenU]
  · simp only [measureOf]
    rw [(Q.div_spec pe pul (by rw [vul]; positivity)).2, ve, vul]
  · simp only [measureOf]
    rw [(Q.div_spec pd puh (by rw [vuh]; positivity)).2, vd, vuh]
  · simp only [measureOf]
    rw [(Q.div_spec pe (ulpOf_pos z) up).2, ve]
  · simp only [measureOf]
    rw [(Q.div_spec pd (ulpOf_pos z) up).2, vd]
  · simp only [measureOf]
    rw [(Q.div_spec (Q.sub_pos pz ph) (ulpOf_pos z) up).2, Q.sub_val pz ph, D.toQ_val,
      D.toQ_val, hzv]
  · simp only [measureOf]
    rw [(Q.div_spec pb (ulpOf_pos z) up).2, Q.sub_val pz pl, D.toQ_val, D.toQ_val, hzv]

/-- A confirmation is sound: if the comparison confirms the bound on an input, the program's
result `z` satisfies `|z - e^x| ≤ 6·u·e^x` there, `u = 2^-24`. -/
theorem measureWith_within_sound {x z : BitVec 32} {m : Measure}
    (h : measureWith x z = some m) (hw : m.within = true) :
    isFinite x = true ∧ isFinite z = true ∧
      |bitsVal z - Real.exp (bitsVal x)| ≤ 6 * (1 / 2 ^ 24) * Real.exp (bitsVal x) := by
  obtain ⟨L, H, hxf, hzf, hL0, hL, hH, hwi, -⟩ := measureWith_reals h
  have hr := (enclosure_reading (Z := bitsVal z) hL hH).1
  have hb := hwi.1 hw
  refine ⟨hxf, hzf, ?_⟩
  nlinarith

/-- A refutation is sound: if the comparison refutes the bound on an input, the program's result
`z` satisfies `6·u·e^x < |z - e^x|` there. -/
theorem measureWith_outside_sound {x z : BitVec 32} {m : Measure}
    (h : measureWith x z = some m) (ho : m.outside = true) :
    isFinite x = true ∧ isFinite z = true ∧
      6 * (1 / 2 ^ 24) * Real.exp (bitsVal x) < |bitsVal z - Real.exp (bitsVal x)| := by
  obtain ⟨L, H, hxf, hzf, -, hL, hH, -, hou, -⟩ := measureWith_reals h
  have hr := (enclosure_reading (Z := bitsVal z) hL hH).2
  -- Not `have hb := hou.1 ho`: the elaborator puts the type of each term it elaborates in weak
  -- head normal form, and `1 / 2 ^ 24 * H * 6 < _` unfolds there (Mathlib's `Real.lt` and
  -- `Real.mul` are no longer irreducible) through `npowRec` past the maximum recursion depth.
  -- `simp only` rewrites `hou` in place.
  simp only [ho, eq_self_iff_true, true_iff] at hou
  refine ⟨hxf, hzf, ?_⟩
  nlinarith

/-- Every bracket of a measure contains what it brackets: the relative error in units of `u`,
the error in units of `ulp(z)`, and the signed error in units of `ulp(z)`. -/
theorem measureWith_brackets {x z : BitVec 32} {m : Measure} (h : measureWith x z = some m) :
    m.relLow.val * (1 / 2 ^ 24 * Real.exp (bitsVal x)) ≤ |bitsVal z - Real.exp (bitsVal x)| ∧
    |bitsVal z - Real.exp (bitsVal x)| ≤ m.relUp.val * (1 / 2 ^ 24 * Real.exp (bitsVal x)) ∧
    m.ulpLow.val * (ulpOf z).val ≤ |bitsVal z - Real.exp (bitsVal x)| ∧
    |bitsVal z - Real.exp (bitsVal x)| ≤ m.ulpUp.val * (ulpOf z).val ∧
    m.signedLow.val * (ulpOf z).val ≤ bitsVal z - Real.exp (bitsVal x) ∧
    bitsVal z - Real.exp (bitsVal x) ≤ m.signedUp.val * (ulpOf z).val := by
  obtain ⟨L, H, -, -, hL0, hL, hH, -, -, hru, hrl, huu, hul, hsl, hsu⟩ := measureWith_reals h
  obtain ⟨hr1, hr2⟩ := enclosure_reading (Z := bitsVal z) hL hH
  set E := Real.exp (bitsVal x)
  set Z := bitsVal z
  set U := max |Z - L| |H - Z|
  set W := max 0 (max (L - Z) (Z - H))
  have up := ulpOf_val_pos z
  have hu : (0 : ℝ) < 1 / 2 ^ 24 := by norm_num
  have hE : 0 < E := Real.exp_pos _
  have hUn : 0 ≤ U := le_trans (abs_nonneg _) (le_max_left _ _)
  have hWn : 0 ≤ W := le_max_left _ _
  have huL : 0 < 1 / 2 ^ 24 * L := mul_pos hu hL0
  have huH : 0 < 1 / 2 ^ 24 * H := mul_pos hu (lt_of_lt_of_le hE hH)
  rw [hru, hrl, huu, hul, hsl, hsu]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc W / (1 / 2 ^ 24 * H) * (1 / 2 ^ 24 * E)
        ≤ W / (1 / 2 ^ 24 * H) * (1 / 2 ^ 24 * H) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (div_nonneg hWn huH.le)
      _ = W := div_mul_cancel₀ _ huH.ne'
      _ ≤ |Z - E| := hr2
  · calc |Z - E| ≤ U := hr1
      _ = U / (1 / 2 ^ 24 * L) * (1 / 2 ^ 24 * L) := (div_mul_cancel₀ _ huL.ne').symm
      _ ≤ U / (1 / 2 ^ 24 * L) * (1 / 2 ^ 24 * E) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (div_nonneg hUn huL.le)
  · rw [div_mul_cancel₀ _ up.ne']; exact hr2
  · rw [div_mul_cancel₀ _ up.ne']; exact hr1
  · rw [div_mul_cancel₀ _ up.ne']; linarith
  · rw [div_mul_cancel₀ _ up.ne']; linarith

end ReferenceRealization
