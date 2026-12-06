import ConvFusion.Fusion

/-!
# Fusion as a rewrite of a chain of steps

A chain is a list of steps applied in order to a signal: a convolution with a fixed filter
(`filter h`, realized as a `stage`, which returns to the original domain), or a step that is
not a convolution and acts on the residues of each index: `crop c` (zero from the index `c`),
`clip b` (`min` with `b`), `square` (modulo `m`), `remod q` (reduction modulo another number
`q`), `halve` (floor of the half).

`fuse` rewrites the chain into a plan of `spectral H` steps (one forward transform, a product
with the spectrum `H`, one inverse transform) and `point` steps. It merges each maximal run of
consecutive filters into one spectral step whose spectrum is the product of their spectra; a
non-filter step ends a run, so `fuse` never merges across one. `fuse_run` proves that the plan
returns what the chain returns, on every index below `n`, for every chain and every signal,
under the parameters of `NttConvolution.intt_ntt`. The negative controls
(`ConvFusion.Controls`) show that moving a non-filter step across a filter changes the result.

The number of transforms of the plan is two per spectral step; `spectral_le_filters` bounds the
spectral steps by the filters, and a chain of `s ≥ 1` filters only becomes one spectral step
(`fuse_filters`).

This module depends on Lean core and `NttConvolution` only.
-/

namespace ConvFusion

open NttConvolution

/-- A step of a chain. -/
inductive Step where
  | filter (h : Nat → Nat)
  | crop (c : Nat)
  | clip (b : Nat)
  | square
  | remod (q : Nat)
  | halve

/-- A step of a fused plan. -/
inductive Plan where
  | spectral (H : Nat → Nat)
  | point (s : Step)

/-- One step on a signal; a filter is a `stage`. -/
def Step.run (m n w winv ninv : Nat) : Step → (Nat → Nat) → (Nat → Nat)
  | .filter h, y => stage m n w winv ninv (ntt m n w h) y
  | .crop c, y => fun i => if i < c then y i else 0
  | .clip b, y => fun i => min (y i) b
  | .square, y => fun i => y i * y i % m
  | .remod q, y => fun i => y i % q
  | .halve, y => fun i => y i / 2

/-- A chain, step by step. -/
def runChain (m n w winv ninv : Nat) : List Step → (Nat → Nat) → (Nat → Nat)
  | [], y => y
  | s :: rest, y => runChain m n w winv ninv rest (s.run m n w winv ninv y)

/-- One step of a plan; a spectral step is a `stage` with its spectrum. -/
def Plan.run (m n w winv ninv : Nat) : Plan → (Nat → Nat) → (Nat → Nat)
  | .spectral H, y => stage m n w winv ninv H y
  | .point s, y => s.run m n w winv ninv y

/-- A plan, step by step. -/
def runPlan (m n w winv ninv : Nat) : List Plan → (Nat → Nat) → (Nat → Nat)
  | [], y => y
  | p :: rest, y => runPlan m n w winv ninv rest (p.run m n w winv ninv y)

/-- The rewrite: each maximal run of filters becomes one spectral step with the product of
their spectra; every other step is kept, in order. -/
def fuse (m n w : Nat) : List Step → List Plan
  | [] => []
  | .filter h :: rest =>
    match fuse m n w rest with
    | .spectral H :: r => .spectral (fun i => ntt m n w h i * H i % m) :: r
    | r => .spectral (ntt m n w h) :: r
  | s :: rest => .point s :: fuse m n w rest

/-- The number of spectral steps of a plan. -/
def spectralCount : List Plan → Nat
  | [] => 0
  | .spectral _ :: r => spectralCount r + 1
  | .point _ :: r => spectralCount r

/-- The number of filters of a chain. -/
def filterCount : List Step → Nat
  | [] => 0
  | .filter _ :: r => filterCount r + 1
  | _ :: r => filterCount r

/-- A step reads its signal on the indices below `n` only, for the indices below `n`. -/
theorem Step.run_congr {m n w winv ninv : Nat} (s : Step) {y y' : Nat → Nat}
    (hy : ∀ j, j < n → y j = y' j) (k : Nat) (hk : k < n) :
    s.run m n w winv ninv y k = s.run m n w winv ninv y' k := by
  cases s with
  | filter h => exact stage_congr (fun _ _ => rfl) hy k
  | crop c => simp only [Step.run, hy k hk]
  | clip b => simp only [Step.run, hy k hk]
  | square => simp only [Step.run, hy k hk]
  | remod q => simp only [Step.run, hy k hk]
  | halve => simp only [Step.run, hy k hk]

theorem Plan.run_congr {m n w winv ninv : Nat} (p : Plan) {y y' : Nat → Nat}
    (hy : ∀ j, j < n → y j = y' j) (k : Nat) (hk : k < n) :
    p.run m n w winv ninv y k = p.run m n w winv ninv y' k := by
  cases p with
  | spectral H => exact stage_congr (fun _ _ => rfl) hy k
  | point s => exact s.run_congr hy k hk

theorem runPlan_congr {m n w winv ninv : Nat} (ps : List Plan) {y y' : Nat → Nat}
    (hy : ∀ j, j < n → y j = y' j) (k : Nat) (hk : k < n) :
    runPlan m n w winv ninv ps y k = runPlan m n w winv ninv ps y' k := by
  induction ps generalizing y y' with
  | nil => exact hy k hk
  | cons p rest ih => exact ih (fun j hj => p.run_congr hy j hj)

/-- A filter followed by a spectral step is one spectral step with the product of the
spectra, on the indices below `n` (`ntt_stage`). -/
theorem stage_merge {m n w ninv winv : Nat} (h : Admissible m n w ninv)
    (hwinv : winv % m = w ^ (n - 1) % m) (f H y : Nat → Nat) (k : Nat) :
    stage m n w winv ninv H (stage m n w winv ninv (ntt m n w f) y) k =
      stage m n w winv ninv (fun i => ntt m n w f i * H i % m) y k := by
  show intt m n winv ninv (fun i => ntt m n w (stage m n w winv ninv (ntt m n w f) y) i *
      H i % m) k =
    intt m n winv ninv (fun i => ntt m n w y i * (ntt m n w f i * H i % m) % m) k
  apply intt_congr
  intro i _
  rw [ntt_stage h hwinv, mul_mod_assoc3]

/-- The rewrite is exact: the fused plan returns what the chain returns, on every index below
`n`, for every chain and every signal. -/
theorem fuse_run {m n w ninv winv : Nat} (h : Admissible m n w ninv)
    (hwinv : winv % m = w ^ (n - 1) % m) (ss : List Step) (y : Nat → Nat) {k : Nat}
    (hk : k < n) :
    runPlan m n w winv ninv (fuse m n w ss) y k = runChain m n w winv ninv ss y k := by
  induction ss generalizing y k with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | filter f =>
      rw [runChain, ← ih _ hk]
      simp only [fuse]
      split
      · rename_i H r heq
        rw [heq]
        simp only [runPlan, Plan.run, Step.run]
        exact runPlan_congr r (fun j _ => (stage_merge h hwinv f H y j).symm) k hk
      · rfl
    | _ => simp only [fuse, runPlan, runChain, Plan.run]; exact ih _ hk

/-- The rewrite does not add spectral steps: at most one per filter. -/
theorem spectral_le_filters (m n w : Nat) (ss : List Step) :
    spectralCount (fuse m n w ss) ≤ filterCount ss := by
  induction ss with
  | nil => exact Nat.le_refl 0
  | cons s rest ih =>
    cases s with
    | filter f =>
      simp only [fuse, filterCount]
      split
      · rename_i H r heq
        rw [heq] at ih
        simp only [spectralCount] at ih ⊢
        omega
      · simp only [spectralCount]; omega
    | _ => simp only [fuse, spectralCount, filterCount]; exact ih

/-- A chain of `s + 1` filters and nothing else becomes one spectral step. -/
theorem fuse_filters (m n w : Nat) (hs : List (Nat → Nat)) (f : Nat → Nat) :
    ∃ H, fuse m n w ((f :: hs).map Step.filter) = [.spectral H] := by
  induction hs generalizing f with
  | nil => exact ⟨ntt m n w f, rfl⟩
  | cons g rest ih =>
    obtain ⟨H, hH⟩ := ih g
    refine ⟨fun i => ntt m n w f i * H i % m, ?_⟩
    simp only [List.map] at hH ⊢
    rw [fuse, hH]

end ConvFusion
