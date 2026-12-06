import ConvFusion.Assoc

/-!
# Fusion of two convolutions in the transform domain

One convolution with a fixed filter, realized through the transform, returns to the original
domain (`stage`): a forward transform of the signal, a pointwise product with the spectrum of
the filter, an inverse transform. Two of them in a row (`staged`) do an inverse transform that
the next forward transform undoes. The fused form (`fused`) stays in the transform domain:
one forward transform of the signal, one pointwise product with the precomputed spectrum
`spec12 = H1 · H2`, one inverse transform. `fusedWith H` is the fused form for a spectrum
computed once and reused for every signal (preprocessing amortization).

Compatibility is a hypothesis by the form of every statement: both stages and the fused form
use the same length `n`, modulus `m`, root `w`, inverse root `winv` and inverse of the length
`ninv`. The parameters are those of `NttConvolution.intt_ntt`: `Admissible m n w ninv` and
`winv % m = w^(n-1) % m`. Results are about the indices below `n`.

* `ntt_stage`: the forward transform of a stage is the pointwise product of the spectra,
  modulo `m`: an inverse transform followed by a forward transform of the same values is the
  identity on these values (they are a transform of a signal; no statement is made for
  arbitrary spectra).
* `staged_eq_fused`: the staged and the fused forms return the same residues.
* `fused_eq_conv`, `staged_eq_conv`: both are `cconv n x (cconv n h1 h2) k % m`, which is
  `cconv n (cconv n x h1) h2 k % m` (`cconv_assoc`).
* `fused_norm_twice`: normalization. The fused form applies `ninv` once, in its one inverse
  transform; the staged form applies it once per stage, which is right there since each stage
  has its own inverse transform. An inverse transform with `ninv * ninv` (the normalization of
  both stages applied to the fused form) returns `ninv` times the fused result, modulo `m`.

This module depends on Lean core and `NttConvolution` only.
-/

namespace ConvFusion

open NttConvolution

/-- One convolution with the spectrum `H` that returns to the original domain: forward
transform of `y`, pointwise product with `H`, inverse transform. -/
def stage (m n w winv ninv : Nat) (H y : Nat → Nat) : Nat → Nat :=
  intt m n winv ninv (fun i => ntt m n w y i * H i % m)

/-- The staged chain: `x` convolved with `h1`, back to the original domain, then with `h2`. -/
def staged (m n w winv ninv : Nat) (x h1 h2 : Nat → Nat) : Nat → Nat :=
  stage m n w winv ninv (ntt m n w h2) (stage m n w winv ninv (ntt m n w h1) x)

/-- The precomputed spectrum of the two filters: `H1 · H2` modulo `m`. -/
def spec12 (m n w : Nat) (h1 h2 : Nat → Nat) : Nat → Nat :=
  fun i => ntt m n w h1 i * ntt m n w h2 i % m

/-- The fused form for a precomputed spectrum `H`: one forward transform of `x`, one pointwise
product, one inverse transform. It is `stage` with that spectrum. -/
def fusedWith (m n w winv ninv : Nat) (H x : Nat → Nat) : Nat → Nat :=
  stage m n w winv ninv H x

/-- The fused chain: `fusedWith` the precomputed `spec12`. -/
def fused (m n w winv ninv : Nat) (x h1 h2 : Nat → Nat) : Nat → Nat :=
  fusedWith m n w winv ninv (spec12 m n w h1 h2) x

/-- Three factors modulo `m`, grouped either way. -/
theorem mul_mod_assoc3 (m a b c : Nat) : a * b % m * c % m = a * (b * c % m) % m := by
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

/-- A stage reads its spectrum and its signal on the indices below `n` only. -/
theorem stage_congr {m n w winv ninv : Nat} {H H' y y' : Nat → Nat}
    (hH : ∀ i, i < n → H i = H' i) (hy : ∀ j, j < n → y j = y' j) (k : Nat) :
    stage m n w winv ninv H y k = stage m n w winv ninv H' y' k := by
  unfold stage
  apply intt_congr
  intro i hi
  rw [ntt_congr (fun j hj => by rw [hy j hj]), hH i hi]

/-- A stage with the spectrum of `h` is the cyclic convolution with `h`, modulo `m`
(`NttConvolution.intt_mul_ntt`). -/
theorem stage_eq {m n w ninv winv : Nat} (h : Admissible m n w ninv)
    (hwinv : winv % m = w ^ (n - 1) % m) (y f : Nat → Nat) {k : Nat} (hk : k < n) :
    stage m n w winv ninv (ntt m n w f) y k = cconv n y f k % m :=
  intt_mul_ntt h hwinv y f hk

/-- The forward transform of a stage is the pointwise product of the transforms, modulo `m`,
on every index: the inverse transform at the end of a stage and the forward transform at the
start of the next cancel. -/
theorem ntt_stage {m n w ninv winv : Nat} (h : Admissible m n w ninv)
    (hwinv : winv % m = w ^ (n - 1) % m) (y f : Nat → Nat) (i : Nat) :
    ntt m n w (stage m n w winv ninv (ntt m n w f) y) i = ntt m n w y i * ntt m n w f i % m := by
  rw [ntt_congr (y := cconv n y f) (fun j hj => by rw [stage_eq h hwinv y f hj, Nat.mod_mod]),
    ntt_cconv h.root h.n_pos]

/-- The staged and the fused forms return the same residues on every index below `n`. -/
theorem staged_eq_fused {m n w ninv winv : Nat} (h : Admissible m n w ninv)
    (hwinv : winv % m = w ^ (n - 1) % m) (x h1 h2 : Nat → Nat) (k : Nat) :
    staged m n w winv ninv x h1 h2 k = fused m n w winv ninv x h1 h2 k := by
  show intt m n winv ninv (fun i => ntt m n w (stage m n w winv ninv (ntt m n w h1) x) i *
      ntt m n w h2 i % m) k =
    intt m n winv ninv (fun i => ntt m n w x i * (ntt m n w h1 i * ntt m n w h2 i % m) % m) k
  apply intt_congr
  intro i _
  rw [ntt_stage h hwinv, mul_mod_assoc3]

/-- The fused form, with the spectrum `spec12` of the two filters `h1` and `h2`, is the
convolution with the convolution of `h1` and `h2`, modulo `m`, below `n`. -/
theorem fused_eq_conv {m n w ninv winv : Nat} (h : Admissible m n w ninv)
    (hwinv : winv % m = w ^ (n - 1) % m) (x h1 h2 : Nat → Nat) {k : Nat} (hk : k < n) :
    fused m n w winv ninv x h1 h2 k = cconv n x (cconv n h1 h2) k % m := by
  have e : spec12 m n w h1 h2 = ntt m n w (cconv n h1 h2) :=
    funext fun i => (ntt_cconv h.root h.n_pos h1 h2 i).symm
  rw [fused, e]
  exact stage_eq h hwinv x _ hk

/-- The staged chain is the two convolutions in a row, modulo `m`, and both groupings agree
(`cconv_assoc`). -/
theorem staged_eq_conv {m n w ninv winv : Nat} (h : Admissible m n w ninv)
    (hwinv : winv % m = w ^ (n - 1) % m) (x h1 h2 : Nat → Nat) {k : Nat} (hk : k < n) :
    staged m n w winv ninv x h1 h2 k = cconv n (cconv n x h1) h2 k % m := by
  rw [staged_eq_fused h hwinv, fused_eq_conv h hwinv x h1 h2 hk, cconv_assoc]

/-- Amortization: for every signal of a batch, the fused form with the spectrum computed once
is the staged chain. -/
theorem fusedWith_batch {m n w ninv winv : Nat} (h : Admissible m n w ninv)
    (hwinv : winv % m = w ^ (n - 1) % m) (h1 h2 : Nat → Nat) (xs : List (Nat → Nat))
    {k : Nat} (hk : k < n) :
    xs.map (fun x => fusedWith m n w winv ninv (spec12 m n w h1 h2) x k) =
      xs.map (fun x => cconv n (cconv n x h1) h2 k % m) := by
  apply List.map_congr_left
  intro x _
  rw [← fused, ← staged_eq_fused h hwinv, staged_eq_conv h hwinv x h1 h2 hk]

/-- Normalization applied once per fused stage: an inverse transform with `ninv * ninv` returns
`ninv` times the fused result, modulo `m`, for every parameters. -/
theorem fused_norm_twice (m n w winv ninv : Nat) (x h1 h2 : Nat → Nat) (k : Nat) :
    intt m n winv (ninv * ninv) (fun i => ntt m n w x i * spec12 m n w h1 h2 i % m) k =
      ninv * fused m n w winv ninv x h1 h2 k % m := by
  unfold fused fusedWith stage intt
  rw [Nat.mul_mod_mod, Nat.mul_assoc]

/-- The same, as a convolution: for admissible parameters, `ninv` times the convolution. -/
theorem fused_norm_twice_conv {m n w ninv winv : Nat} (h : Admissible m n w ninv)
    (hwinv : winv % m = w ^ (n - 1) % m) (x h1 h2 : Nat → Nat) {k : Nat} (hk : k < n) :
    intt m n winv (ninv * ninv) (fun i => ntt m n w x i * spec12 m n w h1 h2 i % m) k =
      ninv * cconv n x (cconv n h1 h2) k % m := by
  rw [fused_norm_twice, fused_eq_conv h hwinv x h1 h2 hk, Nat.mul_mod_mod]

end ConvFusion
