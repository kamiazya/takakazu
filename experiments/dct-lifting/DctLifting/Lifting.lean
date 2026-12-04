/-!
# Lifting steps, the reversible LeGall 5/3 transform and the S-transform

A lifting scheme splits a signal `x` into its even samples `s` (`s[i] = x[2i]`) and its odd
samples `d` (`d[i] = x[2i+1]`) and then alternates two kinds of steps:

* a predict step replaces each `d[i]` by `d[i] - P(s[i], s[i+1])`;
* an update step replaces each `s[i]` by `s[i] + U(d[i-1], d[i])`.

Each step changes one of the two lists by a function of the other, so it is undone by the same
step with `+` and `-` exchanged, whatever `P` and `U` are and whatever they round
(`predictStep_undo`, `updateStep_undo`). That is why an integer transform built from lifting
steps is exactly reversible although `P` and `U` round.

The neighbours beyond the ends of a list are given by an extension `E`. `sym` repeats the end
sample, `s[|s|] = s[|s| - 1]` and `d[-1] = d[0]`; on the interleaved signal this is the
whole-sample symmetric extension `x[-j] = x[j]`, `x[N-1+j] = x[N-1-j]`: `clamp_even` and
`clamp_odd` are the index identities, and `analysis53_high` and `analysis53_low` write both
bands of the 5/3 transform on the samples with reflected indices (the low band for `N ≥ 2`; a
single sample is returned unchanged, `analysis53_single`, where the update step reads the
default `0` of the empty list of odd samples).

Instances over `Int`:

* the reversible LeGall 5/3 transform of JPEG 2000 Part 1 (ITU-T T.800, Annex F), one level,
  for signals of every length: `d[i] = x[2i+1] - ⌊(x[2i] + x[2i+2]) / 2⌋`, then
  `s[i] = x[2i] + ⌊(d[i-1] + d[i] + 2) / 4⌋` (`analysis53`, `synthesis53`);
* the S-transform, the reversible Haar transform of pairs: `d = b - a`, `s = a + ⌊d / 2⌋`,
  which is `⌊(a + b) / 2⌋` (`fwdS`, `invS`, `sTransform_mean`).

`/` on `Int` is `Int.ediv`, the floor for a positive divisor.

The module uses Lean core only. A search of Lean core (v4.19.0) and of mathlib (v4.19.0) for
`wavelet`, `lifting scheme`, `LeGall` and `Haar` found no discrete wavelet or lifting transform
(mathlib's `Haar` is the Haar measure).
-/

namespace DctLifting

/-- `i` moved into `[0, n - 1]`. -/
def clamp (n : Nat) (i : Int) : Int := min (max i 0) ((n : Int) - 1)

/-- The sample `i` of `l` extended beyond its ends by repeating the end samples (`z` for the
empty list). -/
def sym {α : Type} (z : α) (l : List α) (i : Int) : α :=
  l.getD (clamp l.length i).toNat z

/-- The whole-sample symmetric reflection of the index `j` into a signal of `N` samples:
`x[-j] = x[j]` and `x[N-1+j] = x[N-1-j]`. -/
def reflect (N : Nat) (j : Int) : Int :=
  if j < 0 then -j else if (N : Int) ≤ j then 2 * ((N : Int) - 1) - j else j

/-- Repeating the end sample of the even samples (there are `(N + 1) / 2` of them) is the
whole-sample symmetric extension of the signal: the right neighbour `x[2i+2]` of the odd sample
`2i+1 < N` is read at `reflect N (2i+2)`. -/
theorem clamp_even (N : Nat) (i : Int) (h0 : 0 ≤ i) (h : 2 * i + 1 < N) :
    2 * clamp ((N + 1) / 2) i = 2 * i ∧ 2 * clamp ((N + 1) / 2) (i + 1) = reflect N (2 * i + 2) := by
  unfold clamp reflect
  omega

/-- Repeating the end sample of the odd samples (there are `N / 2` of them) is the whole-sample
symmetric extension of the signal, for `N ≥ 2`: the neighbours `x[2i-1]` and `x[2i+1]` of the
even sample `2i < N` are read at `reflect N (2i-1)` and `reflect N (2i+1)`. -/
theorem clamp_odd (N : Nat) (i : Int) (hN : 2 ≤ N) (h0 : 0 ≤ i) (h : 2 * i < N) :
    2 * clamp (N / 2) (i - 1) + 1 = reflect N (2 * i - 1) ∧
      2 * clamp (N / 2) i + 1 = reflect N (2 * i + 1) := by
  unfold clamp reflect
  omega

/-- A predict step: each `d[i]` combined by `op` with `P` of its two even neighbours. -/
def predictStep {α : Type} (op P : α → α → α) (E : List α → Int → α) (s d : List α) : List α :=
  d.mapIdx fun i v => op v (P (E s i) (E s ((i : Int) + 1)))

/-- An update step: each `s[i]` combined by `op` with `U` of its two odd neighbours. -/
def updateStep {α : Type} (op U : α → α → α) (E : List α → Int → α) (s d : List α) : List α :=
  s.mapIdx fun i v => op v (U (E d ((i : Int) - 1)) (E d i))

/-- A predict step is undone by the predict step with the inverse operation, for every `P`,
every extension and all lists. -/
theorem predictStep_undo {α : Type} (add sub P : α → α → α) (E : List α → Int → α)
    (h : ∀ a b, add (sub a b) b = a) (s d : List α) :
    predictStep add P E s (predictStep sub P E s d) = d := by
  apply List.ext_getElem?
  intro i
  simp only [predictStep, List.getElem?_mapIdx]
  cases d[i]? <;> simp [h]

/-- An update step is undone by the update step with the inverse operation. -/
theorem updateStep_undo {α : Type} (add sub U : α → α → α) (E : List α → Int → α)
    (h : ∀ a b, add (sub a b) b = a) (s d : List α) :
    updateStep add U E (updateStep sub U E s d) d = s := by
  apply List.ext_getElem?
  intro i
  simp only [updateStep, List.getElem?_mapIdx]
  cases s[i]? <;> simp [h]

/-- A predict step followed by an update step. -/
def liftFwd {α : Type} (add sub P U : α → α → α) (E : List α → Int → α) (s d : List α) :
    List α × List α :=
  (updateStep add U E s (predictStep sub P E s d), predictStep sub P E s d)

/-- The update step undone, then the predict step undone. -/
def liftInv {α : Type} (add sub P U : α → α → α) (E : List α → Int → α) (s d : List α) :
    List α × List α :=
  (updateStep sub U E s d, predictStep add P E (updateStep sub U E s d) d)

/-- Perfect reconstruction of a predict step and an update step: for every `P` and `U`
(rounding or not), every extension `E` and all lists of every length, when `add` and `sub`
undo each other. -/
theorem liftInv_liftFwd {α : Type} (add sub P U : α → α → α) (E : List α → Int → α)
    (h₁ : ∀ a b, add (sub a b) b = a) (h₂ : ∀ a b, sub (add a b) b = a) (s d : List α) :
    liftInv add sub P U E (liftFwd add sub P U E s d).1 (liftFwd add sub P U E s d).2 = (s, d) := by
  simp only [liftInv, liftFwd]
  rw [updateStep_undo sub add U E h₂, predictStep_undo add sub P E h₁]

/-- The other composition: the forward steps undo the inverse steps. -/
theorem liftFwd_liftInv {α : Type} (add sub P U : α → α → α) (E : List α → Int → α)
    (h₁ : ∀ a b, add (sub a b) b = a) (h₂ : ∀ a b, sub (add a b) b = a) (s d : List α) :
    liftFwd add sub P U E (liftInv add sub P U E s d).1 (liftInv add sub P U E s d).2 = (s, d) := by
  simp only [liftInv, liftFwd]
  rw [predictStep_undo sub add P E h₂, updateStep_undo add sub U E h₁]

/-! ## Even and odd samples -/

/-- The even samples and the odd samples of a signal. -/
def split {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: l => (a :: (split l).1, b :: (split l).2)

/-- The signal with the even samples `s` and the odd samples `d`. -/
def merge {α : Type} : List α → List α → List α
  | [], d => d
  | s, [] => s
  | a :: s, b :: d => a :: b :: merge s d

theorem merge_split {α : Type} (x : List α) : merge (split x).1 (split x).2 = x := by
  induction x using split.induct with
  | case1 => rfl
  | case2 a => rfl
  | case3 a b l ih => simp [split, merge, ih]

/-- A signal of `N` samples has `(N + 1) / 2` even samples and `N / 2` odd samples. -/
theorem split_length {α : Type} (x : List α) :
    (split x).1.length = (x.length + 1) / 2 ∧ (split x).2.length = x.length / 2 := by
  induction x using split.induct with
  | case1 => simp [split]
  | case2 a => simp [split]
  | case3 a b l ih => simp only [split, List.length_cons]; omega

/-- `s[i] = x[2i]` and `d[i] = x[2i+1]`. -/
theorem split_getD {α : Type} (z : α) (x : List α) (i : Nat) :
    (split x).1.getD i z = x.getD (2 * i) z ∧ (split x).2.getD i z = x.getD (2 * i + 1) z := by
  induction x using split.induct generalizing i with
  | case1 => simp [split]
  | case2 a => cases i <;> simp [split, Nat.mul_add]
  | case3 a b l ih =>
    cases i with
    | zero => simp [split]
    | succ i =>
      have := ih i
      simp only [split, List.getD_cons_succ, Nat.mul_add, Nat.mul_one]
      exact this

/-! ## The reversible LeGall 5/3 transform -/

/-- The prediction of an odd sample from its even neighbours: `⌊(a + c) / 2⌋`. -/
def half (a c : Int) : Int := (a + c) / 2

/-- The update of an even sample from its odd neighbours: `⌊(a + b + 2) / 4⌋`. -/
def quarter (a b : Int) : Int := (a + b + 2) / 4

/-- One level of the reversible 5/3 transform on the even samples `s` and the odd samples `d`:
the low-pass and the high-pass coefficients. -/
def fwd53 (s d : List Int) : List Int × List Int :=
  liftFwd (· + ·) (· - ·) half quarter (sym 0) s d

/-- Its inverse. -/
def inv53 (s d : List Int) : List Int × List Int :=
  liftInv (· + ·) (· - ·) half quarter (sym 0) s d

/-- The reversible 5/3 transform of a signal: its low-pass and high-pass coefficients. -/
def analysis53 (x : List Int) : List Int × List Int := fwd53 (split x).1 (split x).2

/-- The signal with the given coefficients. -/
def synthesis53 (c : List Int × List Int) : List Int := merge (inv53 c.1 c.2).1 (inv53 c.1 c.2).2

theorem inv53_fwd53 (s d : List Int) : inv53 (fwd53 s d).1 (fwd53 s d).2 = (s, d) :=
  liftInv_liftFwd _ _ _ _ _ (fun a b => by omega) (fun a b => by omega) s d

theorem fwd53_inv53 (s d : List Int) : fwd53 (inv53 s d).1 (inv53 s d).2 = (s, d) :=
  liftFwd_liftInv _ _ _ _ _ (fun a b => by omega) (fun a b => by omega) s d

/-- Perfect reconstruction of the reversible 5/3 transform, for every integer signal of every
length (the empty signal and a single sample included), with the symmetric extension. -/
theorem synthesis53_analysis53 (x : List Int) : synthesis53 (analysis53 x) = x := by
  simp only [synthesis53, analysis53, inv53_fwd53, merge_split]

/-- The high-pass coefficient `i` of a signal is `x[2i+1] - ⌊(x[2i] + x[r]) / 2⌋` with
`r = reflect N (2i+2)`, the right neighbour under the whole-sample symmetric extension. -/
theorem analysis53_high (x : List Int) (i : Nat) (h : 2 * i + 1 < x.length) :
    (analysis53 x).2.getD i 0 =
      x.getD (2 * i + 1) 0 - (x.getD (2 * i) 0 + x.getD (reflect x.length (2 * i + 2)).toNat 0) / 2 := by
  have hl := split_length x
  have hd : i < (split x).2.length := by omega
  obtain ⟨c1, c2⟩ := clamp_even x.length i (by omega) (by omega)
  simp only [analysis53, fwd53, liftFwd, predictStep, sym, half, List.getD_eq_getElem?_getD,
    List.getElem?_mapIdx, List.getElem?_eq_getElem hd, Option.map_some', Option.getD_some, hl.1]
  have e1 := (split_getD 0 x (clamp ((x.length + 1) / 2) i).toNat).1
  have e2 := (split_getD 0 x (clamp ((x.length + 1) / 2) (i + 1)).toNat).1
  have e3 := (split_getD 0 x i).2
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd, Option.getD_some] at e1 e2 e3
  rw [e1, e2, e3]
  have i1 : 2 * (clamp ((x.length + 1) / 2) i).toNat = 2 * i := by omega
  have i2 : 2 * (clamp ((x.length + 1) / 2) (i + 1)).toNat = (reflect x.length (2 * i + 2)).toNat := by
    omega
  rw [i1, i2]

/-- The high-pass value at the odd position `m` of a signal, written on the samples with the
whole-sample symmetric extension: `x[m] - ⌊(x[m-1] + x[r]) / 2⌋` with `r = reflect N (m+1)`. -/
def highAt (x : List Int) (m : Int) : Int :=
  x.getD m.toNat 0 - (x.getD (m - 1).toNat 0 + x.getD (reflect x.length (m + 1)).toNat 0) / 2

/-- `analysis53_high` with `highAt`: the high-pass coefficient `i` is `highAt x (2i+1)`. -/
theorem analysis53_high_eq (x : List Int) (i : Nat) (h : 2 * i + 1 < x.length) :
    (analysis53 x).2.getD i 0 = highAt x (2 * i + 1) := by
  have a1 : (2 * (i : Int) + 1).toNat = 2 * i + 1 := by omega
  have a2 : (2 * (i : Int) + 1 - 1).toNat = 2 * i := by omega
  have a3 : 2 * (i : Int) + 1 + 1 = 2 * (i : Int) + 2 := by omega
  rw [analysis53_high x i h, highAt, a1, a2, a3]

/-- The low-pass coefficient `i` of a signal of `N ≥ 2` samples, written on the samples with
the whole-sample symmetric extension: `x[2i] + ⌊(h(2i-1) + h(2i+1) + 2) / 4⌋`, where `h(m)` is
the high-pass value at the reflection of the odd position `m` into the signal
(`h(-1) = h(1)`, and `h(N) = h(N-2)` for odd `N`). -/
theorem analysis53_low (x : List Int) (i : Nat) (hN : 2 ≤ x.length) (h : 2 * i < x.length) :
    (analysis53 x).1.getD i 0 =
      x.getD (2 * i) 0 + (highAt x (reflect x.length (2 * i - 1)) +
        highAt x (reflect x.length (2 * i + 1)) + 2) / 4 := by
  have hl := split_length x
  have hs : i < (split x).1.length := by omega
  obtain ⟨c1, c2⟩ := clamp_odd x.length i hN (by omega) (by omega)
  have key : ∀ j : Int, sym 0 (analysis53 x).2 j = highAt x (2 * clamp (x.length / 2) j + 1) := by
    intro j
    have hlen : (analysis53 x).2.length = x.length / 2 := by
      simp [analysis53, fwd53, liftFwd, predictStep, hl.2]
    have hk : 2 * (clamp (x.length / 2) j).toNat + 1 < x.length := by unfold clamp; omega
    unfold sym
    rw [hlen, analysis53_high_eq x _ hk]
    congr 1
    unfold clamp
    omega
  have e : (analysis53 x).1.getD i 0 =
      (split x).1.getD i 0 + quarter (sym 0 (analysis53 x).2 ((i : Int) - 1))
        (sym 0 (analysis53 x).2 i) := by
    simp only [analysis53, fwd53, liftFwd, updateStep, List.getD_eq_getElem?_getD,
      List.getElem?_mapIdx, List.getElem?_eq_getElem hs, Option.map_some', Option.getD_some]
  rw [e, key, key, (split_getD 0 x i).1, quarter, c1, c2]

/-- A signal of one sample is its own low-pass coefficient: there is no odd sample, the update
step reads the default `0` of the empty list (`sym`), and `⌊(0 + 0 + 2) / 4⌋ = 0`. The
symmetric extension of a single sample is not involved. -/
theorem analysis53_single (a : Int) : analysis53 [a] = ([a], []) := by
  show ([a + 0], ([] : List Int)) = ([a], [])
  rw [Int.add_zero]

/-- The empty signal has no coefficients. -/
theorem analysis53_nil : analysis53 [] = ([], []) := rfl

/-! ## The S-transform -/

/-- The S-transform of the pairs `(s[i], d[i])`: `d' = d - s`, then `s' = s + ⌊d' / 2⌋`. No
neighbour is read, so no extension is involved. -/
def fwdS (s d : List Int) : List Int × List Int :=
  liftFwd (· + ·) (· - ·) (fun a _ => a) (fun _ b => b / 2) (sym 0) s d

def invS (s d : List Int) : List Int × List Int :=
  liftInv (· + ·) (· - ·) (fun a _ => a) (fun _ b => b / 2) (sym 0) s d

/-- Perfect reconstruction of the S-transform, for all integer lists. -/
theorem invS_fwdS (s d : List Int) : invS (fwdS s d).1 (fwdS s d).2 = (s, d) :=
  liftInv_liftFwd _ _ _ _ _ (fun a b => by omega) (fun a b => by omega) s d

/-- The low-pass coefficient of the S-transform of a pair is the mean rounded down. -/
theorem sTransform_mean (a b : Int) : a + (b - a) / 2 = (a + b) / 2 := by omega

end DctLifting
