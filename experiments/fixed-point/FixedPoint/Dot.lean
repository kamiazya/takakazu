import FixedPoint.Format

/-!
# A format derived from an input range and a tolerance: a linear filter

The expression class is a linear filter of `n` taps with constant rational coefficients,
`y = Σ c_i · x_i`, for inputs `x_i` in a range `[lo, hi]`. A `Problem` gives

* the coefficients `c_i = coeffs[i] / cden`,
* the range `lo / rden ≤ x_i ≤ hi / rden`,
* the tolerance `tol / tden`,
* the rounding mode of the result.

The computation that a plan prescribes, for `f` fractional bits:

1. every input `x_i` is encoded with `f` fractional bits, rounding to nearest-even
   (`X_i = encode x_i`, `|X_i · 2^-f - x_i| ≤ 2^-(f+1)`);
2. every coefficient likewise (`C_i`), once, when the kernel is generated;
3. the products `C_i · X_i` are formed exactly, with `2f` fractional bits, and summed exactly in
   a signed 32-bit accumulator (`S = Σ C_i · X_i`);
4. the sum is rounded once by the mode to `f` fractional bits (`y = S / 2^f` rounded).

`derive` chooses the least `f < 32` for which a sufficient condition holds: the error bound
below is at most the tolerance (`errorOk`), and the accumulator cannot overflow (`accOk`). The
integer bits of the input and output formats follow from the largest magnitudes that can occur
(`xmax`, `ymax`). `derive_sound` proves that the plan meets both: for every input vector in the
range, every step of the computation stays in its format (each is evaluated with the `checked`
policy, which fails on overflow, and none fails), and the result is within the tolerance of the
exact rational value `Σ c_i · x_i`.

The bound: with `K = 2^f`, `h` the halves of the mode, `A = max(|lo|, |hi|) / rden` and
`Csum = Σ |C_i|`, the error is at most `h / (2K) + Csum / (2K²) + n · A / (2K)` (the last two
terms from the input and the coefficient rounding). `errorOk` is that inequality with the
denominators multiplied out. The derived `f` is sufficient, not necessarily the least that
meets the tolerance: the bound is not attained in general (see the negative controls of
`FixedPoint.Controls` for what holds at `f - 1` for the instance of the README).

The inputs are rationals `a_i / d` for one denominator `d > 0`; every finite vector of
rationals has this form, so the statement covers every rational input vector.
-/

namespace FixedPoint

/-- `Σ c_i · x_i`, over the shorter of the two lists. -/
def dotInt : List Int → List Int → Int
  | c :: cs, x :: xs => c * x + dotInt cs xs
  | _, _ => 0

/-- `Σ |x_i|`. -/
def absSum : List Int → Nat
  | [] => 0
  | x :: xs => x.natAbs + absSum xs

/-- The number of binary digits of `m`, with at most `fuel` digits. -/
def bitsForAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m => if m = 0 then 0 else bitsForAux fuel (m / 2) + 1

/-- The number of binary digits of `m` (`0` for `0`): `m < 2 ^ bitsFor m`. Written by structural
recursion, so that the kernel evaluates it (`Nat.log2` is defined by well-founded recursion). -/
def bitsFor (m : Nat) : Nat := bitsForAux m m

theorem lt_bitsForAux : ∀ (fuel m : Nat), m ≤ fuel → m < 2 ^ bitsForAux fuel m
  | 0, m, h => by simp only [bitsForAux, Nat.pow_zero]; omega
  | fuel + 1, m, h => by
    simp only [bitsForAux]
    split
    · simp only [Nat.pow_zero]; omega
    · have := lt_bitsForAux fuel (m / 2) (by omega)
      rw [Nat.pow_succ]
      omega

theorem lt_bitsFor (m : Nat) : m < 2 ^ bitsFor m := lt_bitsForAux m m (Nat.le_refl m)

/-- A linear filter with rational coefficients, an input range and a tolerance. -/
structure Problem where
  /-- The numerators of the coefficients: `c_i = coeffs[i] / cden`. -/
  coeffs : List Int
  cden : Nat
  /-- The input range `[lo / rden, hi / rden]`. -/
  lo : Int
  hi : Int
  rden : Nat
  /-- The tolerance `tol / tden` on the absolute error of the result. -/
  tol : Nat
  tden : Nat
  /-- The rounding of the result. -/
  mode : Mode
  deriving Repr

/-- The formats that a plan chooses, and the encoded coefficients. -/
structure Plan where
  frac : Nat
  input : Format
  acc : Format
  output : Format
  qcoeffs : List Int
  deriving Repr, DecidableEq

namespace Problem

variable (P : Problem)

/-- The largest magnitude of the range, times `rden`. -/
def amax : Nat := max P.lo.natAbs P.hi.natAbs

/-- The coefficients with `f` fractional bits, rounded to nearest-even. -/
def qcoeffs (f : Nat) : List Int :=
  P.coeffs.map fun b => divRound .nearestEven (b * (2 ^ f : Nat)) P.cden

/-- `Σ |C_i|`. -/
def csum (f : Nat) : Nat := absSum (P.qcoeffs f)

/-- A bound on the magnitude of an encoded input: `|X_i| ≤ xmax`. -/
def xmax (f : Nat) : Nat := (2 * P.amax * 2 ^ f + P.rden) / (2 * P.rden)

/-- A bound on the magnitude of every partial sum of the accumulator. -/
def smax (f : Nat) : Nat := P.xmax f * P.csum f

/-- A bound on the magnitude of the result. -/
def ymax (f : Nat) : Nat := P.smax f / 2 ^ f + 1

/-- The error bound is at most the tolerance:
`tden · (h · K · rden + rden · Csum + n · amax · K) ≤ 2 · rden · tol · K²`. -/
def errorOk (f : Nat) : Bool :=
  decide (P.tden * (P.mode.halves * 2 ^ f * P.rden + P.rden * P.csum f + P.coeffs.length * P.amax * 2 ^ f)
    ≤ 2 * P.rden * P.tol * (2 ^ f * 2 ^ f))

/-- The accumulator, a signed 32-bit word, holds every partial sum. -/
def accOk (f : Nat) : Bool := decide (P.smax f ≤ 2 ^ 31 - 1)

/-- The positive denominators. -/
def valid : Bool := decide (0 < P.cden) && decide (0 < P.rden) && decide (0 < P.tden)

/-- The plan for `f` fractional bits: signed formats, inputs and output with the bits of
`xmax` and `ymax`, a signed 32-bit accumulator with `2f` fractional bits. -/
def planAt (f : Nat) : Plan where
  frac := f
  input := ⟨true, bitsFor (P.xmax f) + 1, f⟩
  acc := ⟨true, 32, 2 * f⟩
  output := ⟨true, bitsFor (P.ymax f) + 1, f⟩
  qcoeffs := P.qcoeffs f

/-- The least `f < 32` that meets `errorOk` and `accOk`, with its plan; `none` if there is none
(the tolerance is too small for a 32-bit accumulator) or the problem is not valid. -/
def derive : Option Plan :=
  if P.valid then ((List.range 32).find? fun f => P.errorOk f && P.accOk f).map P.planAt else none

end Problem

/-- The sum of products, each product and each partial sum fitted to the accumulator with the
`checked` policy (the sum is taken from the last term). -/
def dotChecked (acc : Format) : List Int → List Int → Option Int
  | c :: cs, x :: xs => do
    let p ← acc.fit .checked (c * x)
    let s ← dotChecked acc cs xs
    acc.fit .checked (p + s)
  | _, _ => some 0

/-- The encoded input `a / d`: `f` fractional bits, nearest-even. -/
def Plan.encode (pl : Plan) (a : Int) (d : Nat) : Int := pl.input.encode .nearestEven a d

/-- The computation of a plan on encoded inputs, every step checked: the inputs in the input
format, the products and partial sums in the accumulator, the rounded result in the output
format. -/
def Plan.run (pl : Plan) (mode : Mode) (xs : List Int) : Option Int := do
  let xs ← xs.mapM (pl.input.fit .checked)
  let s ← dotChecked pl.acc pl.qcoeffs xs
  pl.output.fit .checked (divRound mode s (2 ^ pl.frac))

/-! ## Lemmas -/

theorem signed_inRange {w : Nat} {f : Nat} {n : Int} (h : n.natAbs < 2 ^ w) :
    Format.InRange ⟨true, w + 1, f⟩ n := by
  have := Format.cast_two_pow w
  simp only [Format.InRange, Format.lo, Format.hi, if_true, Nat.add_sub_cancel]
  constructor <;> omega

theorem dotChecked_eq (acc : Format) (hacc : acc = ⟨true, 32, acc.frac⟩) (xm : Nat) :
    ∀ (cs xs : List Int), (∀ x ∈ xs, x.natAbs ≤ xm) → absSum cs * xm ≤ 2 ^ 31 - 1 →
      dotChecked acc cs xs = some (dotInt cs xs) ∧ (dotInt cs xs).natAbs ≤ absSum cs * xm
  | [], _, _, _ => by simp [dotChecked, dotInt]
  | _ :: _, [], _, _ => by simp [dotChecked, dotInt]
  | c :: cs, x :: xs, hx, hs => by
    have hx0 := hx x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, y.natAbs ≤ xm := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have hs' : absSum cs * xm ≤ 2 ^ 31 - 1 := by
      simp only [absSum, Nat.add_mul] at hs; omega
    obtain ⟨ih, ihb⟩ := dotChecked_eq acc hacc xm cs xs hxs hs'
    have hp : (c * x).natAbs ≤ c.natAbs * xm := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hx0
    have hsum : (c * x + dotInt cs xs).natAbs ≤ absSum (c :: cs) * xm := by
      have := Int.natAbs_add_le (c * x) (dotInt cs xs)
      simp only [absSum, Nat.add_mul]; omega
    have hin : ∀ n : Int, n.natAbs ≤ 2 ^ 31 - 1 → acc.InRange n := by
      intro n hn
      rw [hacc]
      exact signed_inRange (w := 31) (by omega)
    have h1 : acc.fit .checked (c * x) = some (c * x) :=
      Format.fit_of_inRange acc (by rw [hacc]; exact Nat.zero_lt_succ _) _
        (hin _ (by simp only [absSum, Nat.add_mul] at hs; omega))
    have h2 : acc.fit .checked (c * x + dotInt cs xs) = some (c * x + dotInt cs xs) :=
      Format.fit_of_inRange acc (by rw [hacc]; exact Nat.zero_lt_succ _) _ (hin _ (by omega))
    refine ⟨?_, hsum⟩
    simp only [dotChecked, h1, ih, h2, dotInt, Option.bind_eq_bind, Option.bind_some]

theorem mapM_fit (F : Format) (hw : 0 < F.width) :
    ∀ (xs : List Int), (∀ x ∈ xs, F.InRange x) → xs.mapM (F.fit .checked) = some xs
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.mapM_cons, Format.fit_of_inRange F hw _ (h x (List.mem_cons_self ..)),
      mapM_fit F hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

/-- One term: `2 · |X · C · d · cden - a · b · K²| ≤ |C| · cden · d + |a| · K · cden`, from the
two encoding errors. -/
theorem term_err (a b X C : Int) (d cden K : Nat)
    (hX : 2 * (X * d - a * K).natAbs ≤ d) (hC : 2 * (C * cden - b * K).natAbs ≤ cden) :
    2 * (C * X * (d * cden) - b * a * (K * K)).natAbs ≤ C.natAbs * cden * d + a.natAbs * K * cden := by
  have he : C * X * (d * cden) - b * a * (K * K) =
      C * cden * (X * d - a * K) + a * K * (C * cden - b * K) := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  rw [he]
  have h1 := Int.natAbs_add_le (C * cden * (X * d - a * K)) (a * K * (C * cden - b * K))
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
  have h2 := Nat.mul_le_mul_left (C.natAbs * cden) hX
  have h3 := Nat.mul_le_mul_left (a.natAbs * K) hC
  simp only [Nat.two_mul, Nat.mul_two] at h1 h2 h3 ⊢
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at h1 h2 h3 ⊢
  omega

theorem encode_half (f : Nat) (a : Int) {d : Nat} (hd : 0 < d) :
    2 * (divRound .nearestEven (a * (2 ^ f : Nat)) d * d - a * (2 ^ f : Nat)).natAbs ≤ d := by
  have := divRound_err .nearestEven (a * (2 ^ f : Nat)) hd
  simp only [Mode.halves] at this
  omega

/-- The sum: `2 · |S · d · cden - K² · Σ b_i a_i| ≤ Σ|C_i| · cden · d + K · cden · Σ|a_i|`. -/
theorem sum_err (f d cden : Nat) (hd : 0 < d) (hc : 0 < cden) :
    ∀ (bs as : List Int), bs.length = as.length →
      2 * (dotInt (bs.map fun b => divRound .nearestEven (b * (2 ^ f : Nat)) cden)
          (as.map fun a => divRound .nearestEven (a * (2 ^ f : Nat)) d) * (d * cden) -
        dotInt bs as * (((2 ^ f : Nat) : Int) * ((2 ^ f : Nat) : Int))).natAbs ≤
      absSum (bs.map fun b => divRound .nearestEven (b * (2 ^ f : Nat)) cden) * cden * d +
        2 ^ f * cden * absSum as
  | [], [], _ => by simp [dotInt, absSum]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | b :: bs, a :: as, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := sum_err f d cden hd hc bs as h
    have ht := term_err a b (divRound .nearestEven (a * (2 ^ f : Nat)) d)
      (divRound .nearestEven (b * (2 ^ f : Nat)) cden) d cden (2 ^ f)
      (encode_half f a hd) (encode_half f b hc)
    simp only [List.map_cons, dotInt, absSum]
    generalize divRound .nearestEven (a * (2 ^ f : Nat)) d = X at ht ⊢
    generalize divRound .nearestEven (b * (2 ^ f : Nat)) cden = C at ht ⊢
    generalize dotInt (bs.map fun b => divRound .nearestEven (b * (2 ^ f : Nat)) cden)
      (as.map fun a => divRound .nearestEven (a * (2 ^ f : Nat)) d) = S at ih ⊢
    generalize absSum (bs.map fun b => divRound .nearestEven (b * (2 ^ f : Nat)) cden) = CS at ih ⊢
    have he : ∀ D Q : Int, (C * X + S) * D - (b * a + dotInt bs as) * Q =
        (C * X * D - b * a * Q) + (S * D - dotInt bs as * Q) := by
      intro D Q; simp only [Int.add_mul]; omega
    rw [he]
    have := Int.natAbs_add_le (C * X * (d * cden) - b * a * (((2 ^ f : Nat) : Int) * ((2 ^ f : Nat) : Int)))
      (S * (d * cden) - dotInt bs as * (((2 ^ f : Nat) : Int) * ((2 ^ f : Nat) : Int)))
    simp only [Nat.two_mul, Nat.mul_two] at ih ht this ⊢
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at ih ht this ⊢
    omega

/-- `Σ |a_i| · rden ≤ n · amax · d` for inputs in the range. -/
theorem absSum_range (lo hi : Int) (rden d : Nat) :
    ∀ (as : List Int), (∀ a ∈ as, lo * d ≤ a * rden ∧ a * rden ≤ hi * d) →
      absSum as * rden ≤ as.length * max lo.natAbs hi.natAbs * d
  | [], _ => by simp [absSum]
  | a :: as, h => by
    have h0 := h a (List.mem_cons_self ..)
    have ih := absSum_range lo hi rden d as (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have ha : a.natAbs * rden ≤ max lo.natAbs hi.natAbs * d := by
      have e1 : ((a.natAbs * rden : Nat) : Int) = (a * rden).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      have e2 : ((max lo.natAbs hi.natAbs * d : Nat) : Int) =
          (max lo.natAbs hi.natAbs : Nat) * (d : Int) := Int.natCast_mul _ _
      have m1 : (lo * d).natAbs ≤ max lo.natAbs hi.natAbs * d := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_right _ (Nat.le_max_left ..)
      have m2 : (hi * d).natAbs ≤ max lo.natAbs hi.natAbs * d := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_right _ (Nat.le_max_right ..)
      omega
    simp only [absSum, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- An encoded input in the range has magnitude at most `xmax`. -/
theorem encode_le_xmax (P : Problem) (f : Nat) (hr : 0 < P.rden) {a : Int} {d : Nat} (hd : 0 < d)
    (ha : P.lo * d ≤ a * P.rden ∧ a * P.rden ≤ P.hi * d) :
    (divRound .nearestEven (a * (2 ^ f : Nat)) d).natAbs ≤ P.xmax f := by
  have he := encode_half f a hd
  have hA := absSum_range P.lo P.hi P.rden d [a] (by simpa using ha)
  simp only [absSum, List.length_singleton, Nat.one_mul, Nat.add_zero] at hA
  generalize divRound .nearestEven (a * (2 ^ f : Nat)) d = X at he ⊢
  simp only [Problem.xmax, Problem.amax]
  apply (Nat.le_div_iff_mul_le (by omega)).2
  -- 2 · |X| · d ≤ d + 2 · |a| · K, then times rden, and |a| · rden ≤ amax · d
  have h1 : 2 * (X.natAbs * d) ≤ d + 2 * (a.natAbs * 2 ^ f) := by
    have t := Int.natAbs_add_le (X * d - a * (2 ^ f : Nat)) (a * (2 ^ f : Nat))
    rw [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at t
    omega
  have h2 := Nat.mul_le_mul_right P.rden h1
  have h3 := Nat.mul_le_mul_left (2 * 2 ^ f) hA
  have h4 : d * (X.natAbs * (2 * P.rden)) ≤ d * (2 * max P.lo.natAbs P.hi.natAbs * 2 ^ f + P.rden) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at h2 h3 ⊢
    omega
  exact Nat.le_of_mul_le_mul_left h4 hd

/-- A run that returns, returns the rounded sum of products: the checks only fail, they never
change a value. -/
theorem dotChecked_some (acc : Format) :
    ∀ (cs xs : List Int) (v : Int), dotChecked acc cs xs = some v → v = dotInt cs xs
  | [], _, v, h => by simp [dotChecked] at h; simp [dotInt, h]
  | _ :: _, [], v, h => by simp [dotChecked] at h; simp [dotInt, h]
  | c :: cs, x :: xs, v, h => by
    simp only [dotChecked, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, t, ht, hv⟩ := h
    have hp' : p = c * x := by
      simp only [Format.fit] at hp; split at hp <;> simp_all
    have hv' : v = p + t := by
      simp only [Format.fit] at hv; split at hv <;> simp_all
    rw [hv', hp', dotChecked_some acc cs xs t ht, dotInt]

theorem mapM_fit_some (F : Format) :
    ∀ (xs ys : List Int), xs.mapM (F.fit .checked) = some ys → ys = xs
  | [], ys, h => by simp at h; exact h
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, zs, hzs, rfl⟩ := h
    have : y = x := by simp only [Format.fit] at hy; split at hy <;> simp_all
    rw [this, mapM_fit_some F xs zs hzs]

/-- The value of a run: the sum of products rounded by the mode. -/
theorem run_some {pl : Plan} {mode : Mode} {xs : List Int} {y : Int} (h : pl.run mode xs = some y) :
    y = divRound mode (dotInt pl.qcoeffs xs) (2 ^ pl.frac) := by
  simp only [Plan.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ys, hys, s, hs, hy⟩ := h
  rw [mapM_fit_some _ xs ys hys] at hs
  rw [← dotChecked_some _ _ _ s hs]
  simp only [Format.fit] at hy; split at hy <;> simp_all

/-! ## Soundness of the derived plan -/

/-- The plan of `f` meets the tolerance and does not overflow, if `errorOk f` and `accOk f`
hold: for every input vector `a_i / d` in the range, the run of the plan on the encoded inputs
returns a result `y` (no step overflows its format) with
`|y · 2^-f - Σ (coeffs[i] / cden) · (a_i / d)| ≤ tol / tden`, written with the denominators
multiplied out. -/
theorem planAt_sound (P : Problem) (f : Nat) (hv : P.valid = true) (he : P.errorOk f = true)
    (hacc : P.accOk f = true) (as : List Int) (d : Nat) (hd : 0 < d)
    (hlen : as.length = P.coeffs.length)
    (hr : ∀ a ∈ as, P.lo * d ≤ a * P.rden ∧ a * P.rden ≤ P.hi * d) :
    ∃ y, (P.planAt f).run P.mode (as.map ((P.planAt f).encode · d)) = some y ∧
      P.tden * (y * d * P.cden - (2 ^ f : Nat) * dotInt P.coeffs as).natAbs ≤
        P.tol * 2 ^ f * d * P.cden := by
  simp only [Problem.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hc, hrd⟩, ht⟩ := hv
  simp only [Problem.errorOk, decide_eq_true_eq] at he
  simp only [Problem.accOk, decide_eq_true_eq] at hacc
  have hK : 0 < 2 ^ f := Nat.two_pow_pos f
  -- the encoded inputs
  have henc : as.map ((P.planAt f).encode · d) =
      as.map fun a => divRound .nearestEven (a * (2 ^ f : Nat)) d := by
    simp only [Plan.encode, Format.encode, Problem.planAt]
  rw [henc]
  generalize hxs : (as.map fun a => divRound .nearestEven (a * (2 ^ f : Nat)) d) = xs
  have hxm : ∀ x ∈ xs, x.natAbs ≤ P.xmax f := by
    intro x hx
    rw [← hxs, List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact encode_le_xmax P f hrd hd (hr a ha)
  -- every input in the input format
  have hin : xs.mapM ((P.planAt f).input.fit .checked) = some xs :=
    mapM_fit _ (by simp [Problem.planAt]) xs fun x hx =>
      signed_inRange (Nat.lt_of_le_of_lt (hxm x hx) (lt_bitsFor _))
  -- the accumulator
  obtain ⟨hdot, hdotb⟩ := dotChecked_eq (P.planAt f).acc rfl (P.xmax f) (P.qcoeffs f) xs hxm
    (by simp only [Problem.smax, Problem.csum] at hacc; rw [Nat.mul_comm]; exact hacc)
  generalize hS : dotInt (P.qcoeffs f) xs = S at hdot hdotb
  have hSb : S.natAbs ≤ P.smax f := by
    simp only [Problem.smax, Problem.csum]; rw [Nat.mul_comm]; exact hdotb
  -- the result
  have hy := divRound_err P.mode S hK
  have hhalves : P.mode.halves ≤ 2 := by cases P.mode <;> decide
  have hyb : (divRound P.mode S (2 ^ f)).natAbs ≤ P.ymax f := by
    simp only [Problem.ymax]
    have hyK : (divRound P.mode S (2 ^ f)).natAbs * 2 ^ f ≤ P.smax f + 2 ^ f := by
      have t := Int.natAbs_add_le (S - divRound P.mode S (2 ^ f) * (2 ^ f : Nat)) S
      have e : (S - divRound P.mode S (2 ^ f) * (2 ^ f : Nat) - S) =
          -(divRound P.mode S (2 ^ f) * (2 ^ f : Nat)) := by omega
      have t2 : (divRound P.mode S (2 ^ f) * (2 ^ f : Nat)).natAbs ≤
          (S - divRound P.mode S (2 ^ f) * (2 ^ f : Nat)).natAbs + S.natAbs := by
        have := Int.natAbs_sub_le S (S - divRound P.mode S (2 ^ f) * (2 ^ f : Nat))
        rw [show S - (S - divRound P.mode S (2 ^ f) * (2 ^ f : Nat)) =
          divRound P.mode S (2 ^ f) * (2 ^ f : Nat) by omega] at this
        omega
      rw [Int.natAbs_mul, Int.natAbs_natCast] at t2
      have : 2 * (S - divRound P.mode S (2 ^ f) * (2 ^ f : Nat)).natAbs ≤ 2 * 2 ^ f :=
        Nat.le_trans hy (Nat.mul_le_mul_right _ hhalves)
      omega
    have := (Nat.le_div_iff_mul_le hK).2 hyK
    rw [Nat.add_div_right _ hK] at this
    exact this
  have hout : (P.planAt f).output.fit .checked (divRound P.mode S (2 ^ f)) =
      some (divRound P.mode S (2 ^ f)) :=
    Format.fit_of_inRange _ (by simp [Problem.planAt]) _
      (signed_inRange (Nat.lt_of_le_of_lt hyb (lt_bitsFor _)))
  refine ⟨divRound P.mode S (2 ^ f), ?_, ?_⟩
  · simp only [Plan.run, hin, Option.bind_eq_bind, Option.bind_some]
    simp only [Problem.planAt] at hdot hout ⊢
    rw [hdot]
    exact hout
  · -- the error
    have hsum := sum_err f d P.cden hd hc P.coeffs as hlen.symm
    rw [hxs] at hsum
    simp only [Problem.qcoeffs] at hS
    rw [hS] at hsum
    have hA := absSum_range P.lo P.hi P.rden d as hr
    rw [hlen] at hA
    simp only [Problem.csum, Problem.qcoeffs, Problem.amax] at he
    generalize divRound P.mode S (2 ^ f) = y at hy ⊢
    generalize dotInt P.coeffs as = Pd at hsum ⊢
    generalize absSum (List.map (fun b => divRound .nearestEven (b * ↑(2 ^ f)) P.cden) P.coeffs) = CS
      at hsum he
    generalize absSum as = A at hsum hA
    generalize P.coeffs.length * max P.lo.natAbs P.hi.natAbs = NA at hA he
    generalize 2 ^ f = K at *
    have hid : (K : Int) * (y * d * P.cden - K * Pd) =
        -((S - y * K) * (d * P.cden)) + (S * (d * P.cden) - Pd * (K * K)) := by
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      omega
    have F1 : K * (y * d * P.cden - K * Pd).natAbs ≤
        (S - y * K).natAbs * (d * P.cden) + (S * (d * P.cden) - Pd * (K * K)).natAbs := by
      have t := Int.natAbs_add_le (-((S - y * K) * (d * P.cden))) (S * (d * P.cden) - Pd * (K * K))
      rw [← hid, Int.natAbs_neg] at t
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at t
      exact t
    generalize (y * d * P.cden - K * Pd).natAbs = e at F1 ⊢
    generalize (S - y * K).natAbs = u at F1 hy
    generalize (S * (d * P.cden) - Pd * (K * K)).natAbs = v at F1 hsum
    have a1 := Nat.mul_le_mul_right (P.rden * P.tden) F1
    have a2 := Nat.mul_le_mul_right (d * P.cden * P.rden * P.tden) hy
    have a3 := Nat.mul_le_mul_right (P.rden * P.tden) hsum
    have a4 := Nat.mul_le_mul_right (K * P.cden * P.tden) hA
    have a5 := Nat.mul_le_mul_right (d * P.cden) he
    have hpos : 0 < K * P.rden := Nat.mul_pos hK hrd
    apply Nat.le_of_mul_le_mul_left (c := K * P.rden) _ hpos
    simp only [Nat.two_mul, Nat.mul_two] at a1 a2 a3 a4 a5 ⊢
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      at a1 a2 a3 a4 a5 ⊢
    omega

/-- The derived plan meets the tolerance and does not overflow (`planAt_sound` for the `f`
that `derive` chose). The plan is sufficient; it is not claimed to be the least. -/
theorem derive_sound {P : Problem} {pl : Plan} (h : P.derive = some pl) (as : List Int) (d : Nat)
    (hd : 0 < d) (hlen : as.length = P.coeffs.length)
    (hr : ∀ a ∈ as, P.lo * d ≤ a * P.rden ∧ a * P.rden ≤ P.hi * d) :
    ∃ y, pl.run P.mode (as.map (pl.encode · d)) = some y ∧
      P.tden * (y * d * P.cden - (2 ^ pl.frac : Nat) * dotInt P.coeffs as).natAbs ≤
        P.tol * 2 ^ pl.frac * d * P.cden := by
  simp only [Problem.derive] at h
  split at h
  · rename_i hv
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 h
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true] at hp
    exact planAt_sound P f hv hp.1 hp.2 as d hd hlen hr
  · contradiction

end FixedPoint
