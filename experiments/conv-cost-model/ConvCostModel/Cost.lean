import ConvCostModel.Select
import Radix2Fft.Cost

/-!
# Two static cost models

A cost plan (`Plan`) is a candidate of the selector or a realization that is only costed here:
direct convolution with the filters combined first (`directCombined`) and the fused forms
(`nttFused`, `radix2Fused`), which need the associativity and fusion theorems of conv-fusion and
are not candidates of the proven selector.

`planCost W spectra r plan` counts, with the weights `W`:

* a direct convolution of a sequence of length `a` by a filter of length `l` as `a * min l c`
  product terms, `c` the length of the result (`n` for a cyclic request); the length after it is
  `min c (a + min l c - 1)` (`terms`, `lenOf`);
* a quadratic transform of length `n` as `n * n` (the factor `1/n` folded into the constants of
  the inverse, as `invC` of ntt-convolution), a radix-2 transform as `Radix2Fft.butterflies`
  butterflies, a pointwise product as `n`, the factor `1/n` of the radix-2 inverse as `n`, a call
  of the generated `conv8` as one unit;
* the filter spectra (or the combined filter, or the product spectrum) once per request, and the
  per-signal work `k` times. With `spectra = false` the `s` transforms of the filters are dropped
  (the mutant model of the negative controls).

`wMul` counts products only; `wOps` counts operations with weights fixed in advance (a product
term 3, a quadratic transform `3 n^2`, a butterfly 9, a pointwise product 2, the factor `1/n` 2
per element, `conv8` 592 per call, its `Evidentc.Cost` count, checked by the generator).

These are models. Nothing here is a statement about time.
-/

namespace ConvCostModel

open Radix2Fft

/-- A realization that is costed: the candidates of the selector and the cost-only plans. -/
inductive Plan where
  | direct
  | directCombined
  | nttStaged (p : Params)
  | nttFused (p : Params)
  | radix2Staged (p : Params)
  | radix2Fused (p : Params)
  | conv8 (p : Params)
  deriving Repr, DecidableEq

def Cand.toPlan : Cand → Plan
  | .direct => .direct
  | .nttStaged p => .nttStaged p
  | .radix2Staged p => .radix2Staged p
  | .conv8 p => .conv8 p

/-- The weights of a cost model. -/
structure Weights where
  term : Nat
  quad : Nat
  bfly : Nat
  point : Nat
  ninv : Nat
  conv8 : Nat

/-- Products only. -/
def wMul : Weights := ⟨1, 1, 1, 1, 1, 200⟩
/-- Operations. -/
def wOps : Weights := ⟨3, 3, 9, 2, 2, 592⟩

/-- Product terms of direct convolutions from the length `a`, the cap `c` being the length of the
result. -/
def terms (c : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | a, l :: ls => a * min l c + terms c (min c (a + min l c - 1)) ls

/-- The length after the direct convolutions. -/
def lenOf (c : Nat) : Nat → List Nat → Nat
  | a, [] => a
  | a, l :: ls => lenOf c (min c (a + min l c - 1)) ls

def Req.startLen (r : Req) : Nat :=
  match r.kind with
  | .cyclic n => n
  | .linear la => la

def directCost (W : Weights) (r : Req) : Nat := W.term * r.k * terms r.outLen r.startLen r.lens

def combinedCost (W : Weights) (r : Req) : Nat :=
  match r.lens with
  | [] => 0
  | l :: ls => W.term * terms r.outLen (min l r.outLen) ls +
      W.term * r.k * (r.startLen * lenOf r.outLen (min l r.outLen) ls)

/-- `s` filters, per signal one transform pair and one pointwise product per filter. -/
def stagedCost (W : Weights) (spectra : Bool) (r : Req) (T ninvW n : Nat) : Nat :=
  let s := r.lens.length
  (if spectra then s * T else 0) + r.k * s * (2 * T + W.point * n + ninvW * n)

/-- The product spectrum once, per signal one transform pair and one pointwise product. -/
def fusedCost (W : Weights) (spectra : Bool) (r : Req) (T ninvW n : Nat) : Nat :=
  let s := r.lens.length
  (if spectra then s * T else 0) + (s - 1) * (W.point * n) + r.k * (2 * T + W.point * n + ninvW * n)

def quadT (W : Weights) (n : Nat) : Nat := W.quad * (n * n)
def radixT (W : Weights) (n : Nat) : Nat := W.bfly * butterflies (lg2 n)

def planCost (W : Weights) (spectra : Bool) (r : Req) : Plan → Nat
  | .direct => directCost W r
  | .directCombined => combinedCost W r
  | .nttStaged p => stagedCost W spectra r (quadT W p.n) 0 p.n
  | .nttFused p => fusedCost W spectra r (quadT W p.n) 0 p.n
  | .radix2Staged p => stagedCost W spectra r (radixT W p.n) W.ninv p.n
  | .radix2Fused p => fusedCost W spectra r (radixT W p.n) W.ninv p.n
  | .conv8 _ => W.conv8 * r.lens.length * r.k

def costMul (r : Req) (c : Cand) : Nat := planCost wMul true r c.toPlan
def costOps (r : Req) (c : Cand) : Nat := planCost wOps true r c.toPlan
/-- The mutant model: `costOps` without the transforms of the filters. -/
def costOpsNoSpectra (r : Req) (c : Cand) : Nat := planCost wOps false r c.toPlan

/-- Words of workspace besides the inputs and the output: spectra, combined filter, twiddles.
Reported, not ranked. -/
def workspace (r : Req) : Plan → Nat
  | .direct => r.outLen
  | .directCombined => 2 * r.outLen
  | .nttStaged p => r.lens.length * p.n + p.n
  | .nttFused p => 2 * p.n
  | .radix2Staged p => r.lens.length * p.n + p.n + p.n / 2
  | .radix2Fused p => 2 * p.n + p.n / 2
  | .conv8 _ => 0

/-! ## Closed forms for full-length filters -/

/-- A cyclic request of length `n` with `s` filters of length `n` and `k` signals. -/
def fullReq (n s k : Nat) : Req := ⟨0, .cyclic n, List.replicate s n, k, []⟩

/-- A parameter set of length `n` (the costs read only the length). -/
def len (n : Nat) : Params := ⟨n, 0, 0, 0⟩

theorem terms_full {n : Nat} (hn : 1 ≤ n) :
    ∀ s, terms n n (List.replicate s n) = s * (n * n) ∧ lenOf n n (List.replicate s n) = n
  | 0 => ⟨by simp [terms], rfl⟩
  | s + 1 => by
    have h := terms_full hn s
    simp only [List.replicate, terms, lenOf, Nat.min_self,
      show min n (n + n - 1) = n by omega, h.1, h.2]
    exact ⟨by rw [Nat.succ_mul]; omega, trivial⟩

/-- The costs of the plans for full-length filters, for every `n ≥ 1, s ≥ 1, k`, weights and
parameter set of length `n`: the table of the pre-registration. -/
theorem full_costs (W : Weights) {n s k : Nat} (hn : 1 ≤ n) (hs : 1 ≤ s) (p : Params)
    (hp : p.n = n) :
    planCost W true (fullReq n s k) .direct = W.term * k * (s * (n * n)) ∧
    planCost W true (fullReq n s k) .directCombined =
      W.term * ((s - 1) * (n * n)) + W.term * k * (n * n) ∧
    planCost W true (fullReq n s k) (.nttStaged p) =
      s * (W.quad * (n * n)) + k * s * (2 * (W.quad * (n * n)) + W.point * n) ∧
    planCost W true (fullReq n s k) (.nttFused p) =
      s * (W.quad * (n * n)) + (s - 1) * (W.point * n) + k * (2 * (W.quad * (n * n)) + W.point * n) ∧
    planCost W true (fullReq n s k) (.radix2Staged p) =
      s * (W.bfly * butterflies (lg2 n)) +
        k * s * (2 * (W.bfly * butterflies (lg2 n)) + W.point * n + W.ninv * n) ∧
    planCost W true (fullReq n s k) (.radix2Fused p) =
      s * (W.bfly * butterflies (lg2 n)) + (s - 1) * (W.point * n) +
        k * (2 * (W.bfly * butterflies (lg2 n)) + W.point * n + W.ninv * n) ∧
    planCost W true (fullReq n s k) (.conv8 p) = W.conv8 * s * k := by
  subst hp
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have ht := terms_full hn s'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [planCost, directCost, fullReq, Req.outLen, Req.startLen, (terms_full hn (s' + 1)).1]
  · simp only [planCost, combinedCost, fullReq, Req.outLen, Req.startLen, List.replicate_succ,
      Nat.min_self, ht.1, ht.2, Nat.add_sub_cancel]
  all_goals simp [planCost, stagedCost, fusedCost, quadT, radixT, fullReq]

/-- Combining the filters first never costs more than direct convolution per filter
(`s, k ≥ 1`, every weight). -/
theorem combined_le_direct (W : Weights) {n s k : Nat} (hn : 1 ≤ n) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    planCost W true (fullReq n s k) .directCombined ≤ planCost W true (fullReq n s k) .direct := by
  obtain ⟨h1, h2, -⟩ := full_costs W (k := k) hn hs (len n) rfl
  rw [h1, h2]
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have e : W.term * (k' + 1) * ((s' + 1) * (n * n)) =
      W.term * (s' * (n * n)) + W.term * (k' + 1) * (n * n) + W.term * (k' * (s' * (n * n))) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm]
    omega
  rw [e, Nat.add_sub_cancel]
  exact Nat.le_add_right _ _

/-- With a quadratic transform at least as heavy as a product term, the transform plans cost
more than direct convolution with the filters combined first (`n, s, k ≥ 1`). True of `wMul`
and `wOps`. -/
theorem combined_lt_quad (W : Weights) (hw : W.term ≤ W.quad) (hq : 1 ≤ W.quad) {n s k : Nat}
    (hn : 1 ≤ n) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    planCost W true (fullReq n s k) .directCombined <
        planCost W true (fullReq n s k) (.nttFused (len n)) ∧
      planCost W true (fullReq n s k) .directCombined <
        planCost W true (fullReq n s k) (.nttStaged (len n)) := by
  obtain ⟨-, h2, h3, h4, -⟩ := full_costs W (k := k) hn hs (len n) rfl
  rw [h2, h3, h4]
  have hQ : 1 ≤ n * n := Nat.mul_le_mul hn hn
  have a1 : W.term * ((s - 1) * (n * n)) ≤ s * (W.quad * (n * n)) := by
    calc W.term * ((s - 1) * (n * n)) ≤ W.quad * (s * (n * n)) :=
          Nat.mul_le_mul hw (Nat.mul_le_mul_right _ (Nat.sub_le s 1))
      _ = s * (W.quad * (n * n)) := Nat.mul_left_comm _ _ _
  have a2 : W.term * k * (n * n) < k * (2 * (W.quad * (n * n))) := by
    have : W.term * (n * n) < 2 * (W.quad * (n * n)) := by
      have : W.term * (n * n) ≤ W.quad * (n * n) := Nat.mul_le_mul_right _ hw
      have : 1 ≤ W.quad * (n * n) := Nat.mul_le_mul hq hQ
      omega
    rw [Nat.mul_comm W.term k, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left this (by omega)
  have a3 : k * (2 * (W.quad * (n * n))) ≤ k * s * (2 * (W.quad * (n * n))) := by
    rw [Nat.mul_comm k s, Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by omega)
  constructor
  · have : k * (2 * (W.quad * (n * n))) ≤ k * (2 * (W.quad * (n * n)) + W.point * n) :=
      Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    calc _ < s * (W.quad * (n * n)) + k * (2 * (W.quad * (n * n)) + W.point * n) :=
          Nat.add_lt_add_of_le_of_lt a1 (Nat.lt_of_lt_of_le a2 this)
      _ ≤ _ := by omega
  · have : k * s * (2 * (W.quad * (n * n))) ≤ k * s * (2 * (W.quad * (n * n)) + W.point * n) :=
      Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    exact Nat.add_lt_add_of_le_of_lt a1 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le a2 a3) this)

/-! ## Crossovers of the models (decided by the kernel) -/

/-- `costOps`: for `s = 2` full-length filters and `k ∈ {1, 16}`, at the lengths `n = 2^t`,
`1 ≤ t ≤ 12`, the fused radix-2 plan is cheaper than direct convolution with the filters combined
first exactly from `n = 16` on. -/
theorem crossover_ops : ∀ k ∈ [1, 16], ∀ t, t < 12 →
    (planCost wOps true (fullReq (2 ^ (t + 1)) 2 k) (.radix2Fused (len (2 ^ (t + 1)))) <
      planCost wOps true (fullReq (2 ^ (t + 1)) 2 k) .directCombined ↔ 16 ≤ 2 ^ (t + 1)) := by
  decide +kernel

/-- `costMul`: the same exactly from `n = 4` on. -/
theorem crossover_mul : ∀ k ∈ [1, 16], ∀ t, t < 12 →
    (planCost wMul true (fullReq (2 ^ (t + 1)) 2 k) (.radix2Fused (len (2 ^ (t + 1)))) <
      planCost wMul true (fullReq (2 ^ (t + 1)) 2 k) .directCombined ↔ 4 ≤ 2 ^ (t + 1)) := by
  decide +kernel

/-- The numbers of the pre-registration at the crossovers. -/
theorem crossover_numbers :
    planCost wOps true (fullReq 8 2 1) (.radix2Fused (len 8)) = 480 ∧
    planCost wOps true (fullReq 8 2 1) .directCombined = 384 ∧
    planCost wOps true (fullReq 16 2 1) (.radix2Fused (len 16)) = 1248 ∧
    planCost wOps true (fullReq 16 2 1) .directCombined = 1536 ∧
    planCost wOps true (fullReq 8 2 16) (.radix2Fused (len 8)) = 4200 ∧
    planCost wOps true (fullReq 8 2 16) .directCombined = 3264 ∧
    planCost wOps true (fullReq 16 2 16) (.radix2Fused (len 16)) = 10848 ∧
    planCost wOps true (fullReq 16 2 16) .directCombined = 13056 ∧
    planCost wMul true (fullReq 4 2 1) (.radix2Fused (len 4)) = 28 ∧
    planCost wMul true (fullReq 4 2 1) .directCombined = 32 ∧
    planCost wMul true (fullReq 4 2 16) (.radix2Fused (len 4)) = 268 ∧
    planCost wMul true (fullReq 4 2 16) .directCombined = 272 ∧
    planCost wOps true (fullReq 8 2 16) (.conv8 (len 8)) = 18944 := by
  decide +kernel

/-- A linear request with one filter of length 3, `k = 16`, a signal of length `la = 2^j`,
`4 ≤ j ≤ 12`, and the transforms of length `2 la`: direct convolution costs less than every
transform plan and no more than combining, in both models. -/
def smallReq (la : Nat) : Req := ⟨0, .linear la, [3], 16, []⟩

theorem small_filter_direct : ∀ j, j < 9 → ∀ W ∈ [wMul, wOps],
    let la := 2 ^ (j + 4)
    let r := smallReq la
    let p := len (2 * la)
    planCost W true r .direct ≤ planCost W true r .directCombined ∧
    planCost W true r .direct < planCost W true r (.nttStaged p) ∧
    planCost W true r .direct < planCost W true r (.nttFused p) ∧
    planCost W true r .direct < planCost W true r (.radix2Staged p) ∧
    planCost W true r .direct < planCost W true r (.radix2Fused p) := by
  decide +kernel

end ConvCostModel
