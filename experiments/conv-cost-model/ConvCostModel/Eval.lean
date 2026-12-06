import ConvCostModel.Select

/-!
# Evaluation by the generator

The chains of `run` and `ref` recompute every intermediate result at each use. The generator
evaluates `runA` and `refA` instead, which compute each intermediate result once, as an array of
its values below the length it is read at. `runA_eq` and `refA_eq` prove that they have the
values of `run` and `ref` on every index of the result, for an applicable candidate.
-/

namespace ConvCostModel

open NttConvolution Radix2Fft

/-- The radix-2 transform reads its argument below `2^t` only. -/
theorem fft_congr (m : Nat) : ∀ (t w : Nat) (x x' : Nat → Nat), (∀ j, j < 2 ^ t → x j = x' j) →
    ∀ k, fft m w t x k = fft m w t x' k
  | 0, _, _, _, hx, _ => by simp only [fft]; rw [hx 0 (by simp)]
  | t + 1, w, x, x', hx, k => by
    have he := fft_congr m t (w ^ 2 % m) (evens x) (evens x') (fun j hj => by
      simp only [evens]; exact hx _ (by rw [Nat.pow_succ]; omega))
    have ho := fft_congr m t (w ^ 2 % m) (odds x) (odds x') (fun j hj => by
      simp only [odds]; exact hx _ (by rw [Nat.pow_succ]; omega))
    simp only [fft, he, ho]

theorem nttStep_reads (m : Nat) (p : Params) : ReadsBelow p.n (nttStep m p) :=
  fun y y' h hy k _ => by
    have : ∀ i, ntt m p.n p.w y i = ntt m p.n p.w y' i :=
      fun i => ntt_congr (fun j hj => by rw [hy j hj]) i
    simp only [nttStep, this]

theorem fftStep_reads (m : Nat) (p : Params) (h2 : 2 ^ lg2 p.n = p.n) :
    ReadsBelow p.n (fftStep m p) := fun y y' h hy k _ => by
  have : ∀ i, fft m p.w (lg2 p.n) y i = fft m p.w (lg2 p.n) y' i :=
    fft_congr m _ _ _ _ (fun j hj => hy j (h2 ▸ hj))
  simp only [fftStep, this]

theorem conv8Step_reads (m : Nat) (p : Params) : ReadsBelow 8 (conv8Step m p) :=
  fun y y' h hy k _ => by
    have : words8 m y = words8 m y' :=
      List.map_congr_left fun j hj => by rw [hy j (List.mem_range.1 hj)]
    simp only [conv8Step, this]

/-! ## Chains on arrays

Compiled code would recompute a step at each index it is read at, so the generator applies the
steps to arrays: each step computes the transform of its argument once (`nttArr`, `fftArr`) and
returns the values of the step below the length. `chainArr_eq` relates the array chain to the
tabulated chain, and `chainArr_val` to the chain of the definitions. -/

/-- The values of `f` below `n`. -/
def arrOf (n : Nat) (f : Nat → Nat) : Array Nat := ((List.range n).map f).toArray

/-- Apply the array step `sa` with the truncated filters in turn. -/
def chainArr (sa : Array Nat → (Nat → Nat) → Array Nat) (hs : Nat → Nat → Nat) :
    Nat → List Nat → Array Nat → Array Nat
  | _, [], a => a
  | i, l :: ls, a => chainArr sa hs (i + 1) ls (sa a (trunc l (hs i)))

theorem chainArr_eq {n : Nat} {st : (Nat → Nat) → (Nat → Nat) → Nat → Nat}
    {sa : Array Nat → (Nat → Nat) → Array Nat}
    (hsa : ∀ a h, tabAt (sa a h) = tab n (st (tabAt a) h)) (hs : Nat → Nat → Nat) :
    ∀ (lens : List Nat) (i : Nat) (a : Array Nat),
      tabAt (chainArr sa hs i lens a) = chainWith (fun y h => tab n (st y h)) hs i lens (tabAt a)
  | [], _, _ => rfl
  | l :: ls, i, a => by
    simp only [chainArr, chainWith]
    rw [chainArr_eq hsa hs ls (i + 1), hsa]

/-- The array chain has the values of the chain of the definitions below `n`. -/
theorem chainArr_val {n : Nat} {st : (Nat → Nat) → (Nat → Nat) → Nat → Nat}
    {sa : Array Nat → (Nat → Nat) → Array Nat} (hst : ReadsBelow n st)
    (hsa : ∀ a h, tabAt (sa a h) = tab n (st (tabAt a) h)) (hs : Nat → Nat → Nat)
    (lens : List Nat) (x : Nat → Nat) {k : Nat} (hk : k < n) :
    tabAt (chainArr sa hs 0 lens (arrOf n x)) k = chainWith st hs 0 lens x k := by
  rw [chainArr_eq hsa]
  exact chainWith_tab hst hs lens 0 _ x (fun j hj => tab_eq x hj) k hk

/-- A filter through the quadratic transform, the spectra computed once. -/
def nttArr (m : Nat) (p : Params) (a : Array Nat) (h : Nat → Nat) : Array Nat :=
  let y := tabAt a
  let z := arrOf p.n fun i => ntt m p.n p.w y i * ntt m p.n p.w h i % m
  arrOf p.n (intt m p.n p.winv p.ninv (tabAt z))

/-- A filter through the radix-2 transform, the spectra computed once. -/
def fftArr (m : Nat) (p : Params) (a : Array Nat) (h : Nat → Nat) : Array Nat :=
  let y := tabAt a
  let z := arrOf p.n fun i => fft m p.w (lg2 p.n) y i * fft m p.w (lg2 p.n) h i % m
  arrOf p.n (ifft m (lg2 p.n) p.winv p.ninv (tabAt z))

def stepArr (n : Nat) (st : (Nat → Nat) → (Nat → Nat) → Nat → Nat) (a : Array Nat)
    (h : Nat → Nat) : Array Nat := arrOf n (st (tabAt a) h)

/-- The reference, evaluated on arrays. -/
def refA (r : Req) (hs : Nat → Nat → Nat) (x : Nat → Nat) (k : Nat) : Nat :=
  match r.kind with
  | .cyclic n => tabAt (chainArr (stepArr n fun y h => cconv n y h) hs 0 r.lens (arrOf n x)) k % r.m
  | .linear la => tabAt (chainArr (stepArr r.outLen fun y h => lconv r.outLen y h) hs 0 r.lens
      (arrOf r.outLen (trunc la x))) k % r.m

/-- A candidate, evaluated on arrays. -/
def runA (r : Req) (c : Cand) (hs : Nat → Nat → Nat) (x : Nat → Nat) (k : Nat) : Nat :=
  match c with
  | .direct => refA r hs x k
  | .nttStaged p => tabAt (chainArr (nttArr r.m p) hs 0 r.lens (arrOf p.n (r.start x))) k % r.m
  | .radix2Staged p => tabAt (chainArr (fftArr r.m p) hs 0 r.lens (arrOf p.n (r.start x))) k % r.m
  | .conv8 p => tabAt (chainArr (stepArr 8 (conv8Step r.m p)) hs 0 r.lens (arrOf 8 (r.start x))) k % r.m

theorem refA_eq (r : Req) (hs : Nat → Nat → Nat) (x : Nat → Nat) {k : Nat} (hk : k < r.outLen) :
    refA r hs x k = ref r hs x k := by
  unfold refA ref
  unfold Req.outLen at hk
  split
  · next n hkind =>
    simp only [hkind] at hk
    rw [chainArr_val (sa := stepArr n fun y h => cconv n y h) (cconv_reads n) (fun _ _ => rfl) hs r.lens x hk, hkind]
  · next la hkind =>
    have hL : r.outLen = la + growth r.lens := by simp [Req.outLen, hkind]
    rw [chainArr_val (sa := stepArr r.outLen fun y h => lconv r.outLen y h) (lconv_reads r.outLen)
      (fun _ _ => rfl) hs r.lens _ (by
      simp only [hkind] at hk; omega), hkind]

/-- The generator's evaluation of an applicable candidate has the values of `run` on every index
of the result. -/
theorem runA_eq {r : Req} {c : Cand} (h : Applicable r c) (hs : Nat → Nat → Nat) (x : Nat → Nat)
    {k : Nat} (hk : k < r.outLen) : runA r c hs x k = run r c hs x k := by
  -- The transform length is at least the length of the result.
  have hlen : ∀ n, LengthOk r n → r.outLen ≤ n := fun n hl => by
    unfold LengthOk at hl; unfold Req.outLen
    split at hl <;> simp_all
  cases c with
  | direct => exact refA_eq r hs x hk
  | nttStaged p =>
    exact congrArg (· % r.m) (chainArr_val (sa := nttArr r.m p) (nttStep_reads r.m p) (fun _ _ => rfl) hs r.lens _
      (Nat.lt_of_lt_of_le hk (hlen _ h.2.2.2)))
  | radix2Staged p =>
    exact congrArg (· % r.m) (chainArr_val (sa := fftArr r.m p) (fftStep_reads r.m p h.2) (fun _ _ => rfl) hs r.lens _
      (Nat.lt_of_lt_of_le hk (hlen _ h.1.2.2.2)))
  | conv8 p =>
    have h8 : r.outLen = 8 := by simp [Req.outLen, h.1]
    exact congrArg (· % r.m) (chainArr_val (sa := stepArr 8 (conv8Step r.m p)) (conv8Step_reads r.m p)
      (fun _ _ => rfl) hs r.lens _
      (by omega))

end ConvCostModel
