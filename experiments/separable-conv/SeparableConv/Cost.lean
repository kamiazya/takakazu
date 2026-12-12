import SeparableConv.Conv2
import ConvCostModel.Cost

/-!
# Operation counts and the cost model of conv-cost-model (H4)

Counts are of the definitions as written: one product per term whose indices are in range, and
one addition per term after the first of each output. Each counting function is the nested sum
of a definition of `SeparableConv.Conv2` with each term replaced by `if cond then 1 else 0`,
`cond` being the sum's own condition and the bounds of every `trunc` it reads; the sums are
`NttConvolution.sum` over `Nat`.

* `nMulC2`, `nMulL2`: per output of `cconv2` and `lconv2`;
* `nMulC1`, `nMulL1`: per output of one pass of `sepC` and `sepL` (`cconv n` with a kernel
  `trunc k`, `lconv N` on `trunc n` and `trunc k`). The separable form stores the row pass, so
  each of its outputs is counted once: `n1 × n2` intermediate words (`n1 × (n2 + k2 - 1)` linear).

`counts_cyclic`, `counts_linear`: the closed forms for every size. `sep_lt_direct_iff`: per
output, where the separable cyclic form has fewer, as many or more products. `costModel_wMul`,
`costModel_wOps`: the readings of `ConvCostModel.directCost` fixed by the pre-registration equal
the product counts (`wMul`) and three times them (`wOps`). `table`: the rows of the prediction.
-/

namespace SeparableConv

open NttConvolution (sum sum_congr sum_const)
open ConvCostModel (Req Weights directCost wMul wOps)

def nMulC2 (n1 n2 k1 k2 a b : Nat) : Nat :=
  sum n1 fun i => sum n2 fun j => sum k1 fun p => sum k2 fun q =>
    if (i + p) % n1 = a ∧ (j + q) % n2 = b then 1 else 0

def nMulL2 (n1 n2 k1 k2 a b : Nat) : Nat :=
  sum n1 fun i => sum n2 fun j => sum k1 fun p => sum k2 fun q =>
    if i + p = a ∧ j + q = b then 1 else 0

def nMulC1 (n k b : Nat) : Nat :=
  sum n fun j => sum n fun q => if (j + q) % n = b ∧ q < k then 1 else 0

def nMulL1 (N n k b : Nat) : Nat :=
  sum N fun j => sum N fun q => if j + q = b ∧ j < n ∧ q < k then 1 else 0

/-- The sum over the outputs `a < A`, `b < B`. -/
def total (A B : Nat) (f : Nat → Nat → Nat) : Nat := sum A fun a => sum B fun b => f a b

def mulC2 (n1 n2 k1 k2 : Nat) : Nat := total n1 n2 (nMulC2 n1 n2 k1 k2)
def addC2 (n1 n2 k1 k2 : Nat) : Nat := total n1 n2 fun a b => nMulC2 n1 n2 k1 k2 a b - 1
def mulSepC (n1 n2 k1 k2 : Nat) : Nat :=
  total n1 n2 (fun _ b => nMulC1 n2 k2 b) + total n1 n2 (fun a _ => nMulC1 n1 k1 a)
def addSepC (n1 n2 k1 k2 : Nat) : Nat :=
  total n1 n2 (fun _ b => nMulC1 n2 k2 b - 1) + total n1 n2 (fun a _ => nMulC1 n1 k1 a - 1)
def interC (n1 n2 : Nat) : Nat := total n1 n2 fun _ _ => 1

def mulL2 (n1 n2 k1 k2 : Nat) : Nat := total (n1 + k1 - 1) (n2 + k2 - 1) (nMulL2 n1 n2 k1 k2)
def addL2 (n1 n2 k1 k2 : Nat) : Nat :=
  total (n1 + k1 - 1) (n2 + k2 - 1) fun a b => nMulL2 n1 n2 k1 k2 a b - 1
def mulSepL (n1 n2 k1 k2 : Nat) : Nat :=
  total n1 (n2 + k2 - 1) (fun _ b => nMulL1 (n2 + k2 - 1) n2 k2 b) +
    total (n1 + k1 - 1) (n2 + k2 - 1) (fun a _ => nMulL1 (n1 + k1 - 1) n1 k1 a)
def addSepL (n1 n2 k1 k2 : Nat) : Nat :=
  total n1 (n2 + k2 - 1) (fun _ b => nMulL1 (n2 + k2 - 1) n2 k2 b - 1) +
    total (n1 + k1 - 1) (n2 + k2 - 1) (fun a _ => nMulL1 (n1 + k1 - 1) n1 k1 a - 1)
def interL (n1 n2 k2 : Nat) : Nat := total n1 (n2 + k2 - 1) fun _ _ => 1

/-! ## Per output -/

theorem sum_cast (n : Nat) (f : Nat → Nat) : ((sum n f : Nat) : Int) = isum n (fun i => (f i : Int)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sum, isum, ih]

theorem cast_ite1 (c : Prop) [Decidable c] : ((if c then 1 else 0 : Nat) : Int) = if c then 1 else 0 := by
  split <;> rfl

theorem isum_const (n : Nat) (c : Int) : isum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [isum]
  | succ n ih => simp [isum, ih, Int.add_mul]

theorem nMulC2_eq {n1 n2 k1 k2 a b : Nat} (ha : a < n1) (hb : b < n2) (h1 : k1 ≤ n1) (h2 : k2 ≤ n2) :
    nMulC2 n1 n2 k1 k2 a b = k1 * k2 := by
  have e : ((nMulC2 n1 n2 k1 k2 a b : Nat) : Int) = cconv2 n1 n2 k1 k2 (fun _ _ => 1) (fun _ _ => 1) a b := by
    simp only [nMulC2, cconv2, sum_cast, cast_ite1, Int.mul_one]
  rw [cconv2_eq ha hb h1 h2] at e
  simp only [Int.mul_one, isum_const] at e
  omega

theorem nMulC1_eq {n k b : Nat} (hb : b < n) (hk : k ≤ n) : nMulC1 n k b = k := by
  have e : ((nMulC1 n k b : Nat) : Int) = cconv n (fun _ => 1) (trunc k (fun _ => 1)) b := by
    simp only [nMulC1, cconv, sum_cast, cast_ite1, trunc]
    exact isum_congr fun j _ => isum_congr fun q _ => by by_cases h : q < k <;> simp [h]
  rw [cconv_eq hb, isum_trunc hk] at e
  simp only [Int.mul_one, isum_const] at e
  omega

/-! ## Totals -/

theorem total_const {A B c : Nat} {f : Nat → Nat → Nat} (h : ∀ a, a < A → ∀ b, b < B → f a b = c) :
    total A B f = A * B * c := by
  rw [total, sum_congr fun a ha => sum_congr fun b hb => h a ha b hb]
  simp [sum_const, Nat.mul_assoc]

/-- The one output that a term reaches. -/
theorem isum_out {n r : Nat} {R : Prop} [Decidable R] (h : R → r < n) (c : Int) :
    isum n (fun b => if r = b ∧ R then c else 0) = if R then c else 0 := by
  by_cases hR : R
  · simp only [hR, and_true, if_true]
    exact isum_pick (h hR) (fun b _ => eq_comm) (fun _ => c)
  · simp [hR, isum_zero]

theorem isum_lt {N n : Nat} (h : n ≤ N) (c : Int) : isum N (fun j => if j < n then c else 0) = n * c := by
  rw [isum_stop (k := n) fun j hj => if_neg (by omega), isum_congr fun j hj => if_pos hj, isum_const]

/-- The products of one pass of `sepL`, over its `N` outputs. -/
theorem pass_total {N n k : Nat} (hn : n ≤ N) (hk : 0 < n → k ≤ N) (hnk : n + k ≤ N + 1) :
    isum N (fun b => ((nMulL1 N n k b : Nat) : Int)) = n * k := by
  simp only [nMulL1, sum_cast, cast_ite1]
  rw [isum_comm, isum_congr fun j _ => isum_comm N N _]
  rw [isum_congr fun j _ => isum_congr fun q _ => isum_out (n := N) (R := j < n ∧ q < k) (by omega) 1]
  rw [isum_congr fun j _ => (by
      by_cases hj : j < n
      · simp [hj, isum_lt (hk (by omega))]
      · simp [hj, isum_zero] :
    isum N (fun q => if j < n ∧ q < k then (1 : Int) else 0) = if j < n then (k : Int) else 0), isum_lt hn,
    Int.mul_comm]

theorem counts_cyclic {n1 n2 k1 k2 : Nat} (h1 : k1 ≤ n1) (h2 : k2 ≤ n2) :
    mulC2 n1 n2 k1 k2 = n1 * n2 * (k1 * k2) ∧ addC2 n1 n2 k1 k2 = n1 * n2 * (k1 * k2 - 1) ∧
      mulSepC n1 n2 k1 k2 = n1 * n2 * k2 + n1 * n2 * k1 ∧
      addSepC n1 n2 k1 k2 = n1 * n2 * (k2 - 1) + n1 * n2 * (k1 - 1) ∧ interC n1 n2 = n1 * n2 := by
  refine ⟨total_const fun a ha b hb => nMulC2_eq ha hb h1 h2,
    total_const fun a ha b hb => by rw [nMulC2_eq ha hb h1 h2], ?_, ?_, ?_⟩
  · rw [mulSepC, total_const fun _ _ b hb => nMulC1_eq hb h2, total_const fun a ha _ _ => nMulC1_eq ha h1]
  · rw [addSepC, total_const fun _ _ b hb => by rw [nMulC1_eq hb h2],
      total_const fun a ha _ _ => by rw [nMulC1_eq ha h1]]
  · rw [interC, total_const fun _ _ _ _ => rfl, Nat.mul_one]

theorem counts_linear {n1 n2 k1 k2 : Nat} (h1 : 1 ≤ k1) (h2 : 1 ≤ k2) :
    mulL2 n1 n2 k1 k2 = n1 * n2 * (k1 * k2) ∧
      mulSepL n1 n2 k1 k2 = n1 * n2 * k2 + n1 * (n2 + k2 - 1) * k1 ∧
      interL n1 n2 k2 = n1 * (n2 + k2 - 1) := by
  refine ⟨?_, ?_, by rw [interL, total_const fun _ _ _ _ => rfl, Nat.mul_one]⟩
  · suffices e : ((mulL2 n1 n2 k1 k2 : Nat) : Int) = n1 * n2 * (k1 * k2) by exact_mod_cast e
    have hterm : ∀ i, i < n1 → ∀ j, j < n2 → isum (n1 + k1 - 1) (fun a => isum (n2 + k2 - 1) fun b =>
        isum k1 fun p => isum k2 fun q => if i + p = a ∧ j + q = b then (1 : Int) else 0) = k1 * k2 := by
      intro i hi j hj
      rw [isum4_swap, isum_congr fun p hp => isum_congr fun q hq => by
        rw [isum2_and, isum_congr fun a _ => by
          rw [isum_pick (by omega : j + q < n2 + k2 - 1) (fun b _ => eq_comm) (fun _ => (1 : Int))],
          isum_pick (by omega : i + p < n1 + k1 - 1) (fun a _ => eq_comm) (fun _ => (1 : Int))]]
      simp [isum_const]
    simp only [mulL2, total, nMulL2, sum_cast, cast_ite1]
    rw [isum4_swap (n1 + k1 - 1) (n2 + k2 - 1) n1 n2 (fun a b i j => isum k1 fun p => isum k2 fun q =>
      if i + p = a ∧ j + q = b then (1 : Int) else 0), isum_congr fun i hi => isum_congr fun j hj => hterm i hi j hj]
    simp only [isum_const]; ac_rfl
  · suffices e : ((mulSepL n1 n2 k1 k2 : Nat) : Int) = n1 * n2 * k2 + n1 * ((n2 + k2 - 1 : Nat) : Int) * k1 by
      exact_mod_cast e
    simp only [mulSepL, total, sum_cast, Int.natCast_add]
    rw [isum_congr fun _ _ => pass_total (N := n2 + k2 - 1) (by omega) (by omega) (by omega),
      isum_comm (n1 + k1 - 1) (n2 + k2 - 1),
      isum_congr fun _ _ => pass_total (N := n1 + k1 - 1) (by omega) (by omega) (by omega)]
    simp only [isum_const]; push_cast; ac_rfl

/-- Per output, for `k1, k2 ≥ 1`: the separable cyclic form (`k1 + k2` products) has fewer
products than the direct one (`k1 k2`) exactly when `(k1 - 1) (k2 - 1) > 1`, as many when
`k1 = k2 = 2`, and more when `k1 = 1` or `k2 = 1`. -/
theorem sep_lt_direct_iff {k1 k2 : Nat} (h1 : 1 ≤ k1) (h2 : 1 ≤ k2) :
    (k1 + k2 < k1 * k2 ↔ 1 < (k1 - 1) * (k2 - 1)) ∧ (k1 + k2 = k1 * k2 ↔ k1 = 2 ∧ k2 = 2) ∧
      (k1 * k2 < k1 + k2 ↔ k1 = 1 ∨ k2 = 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, k1 = a + 1 := ⟨k1 - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, k2 = b + 1 := ⟨k2 - 1, by omega⟩
  have e : (a + 1) * (b + 1) = a * b + a + b + 1 := by simp [Nat.add_mul, Nat.mul_add]; omega
  simp only [e, Nat.add_sub_cancel]
  have i1 : a + 1 + (b + 1) = a * b + a + b + 1 ↔ a * b = 1 := by omega
  have i2 : a * b + a + b + 1 < a + 1 + (b + 1) ↔ a * b = 0 := by omega
  rw [i1, i2, Nat.mul_eq_zero]
  refine ⟨by omega, ⟨fun h => ?_, fun h => by simp_all⟩, by omega⟩
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp_all [Nat.add_mul, Nat.mul_add] <;> omega

/-! ## The cost model of conv-cost-model -/

/-- The readings of `directCost` fixed by the pre-registration: the passes of each form. -/
def modelSepC (W : Weights) (n1 n2 k1 k2 : Nat) : Nat :=
  directCost W ⟨0, .cyclic n2, [k2], n1, []⟩ + directCost W ⟨0, .cyclic n1, [k1], n2, []⟩
def modelDirC (W : Weights) (n1 n2 k1 k2 : Nat) : Nat := directCost W ⟨0, .cyclic n2, [k2], n1 * k1, []⟩
def modelSepL (W : Weights) (n1 n2 k1 k2 : Nat) : Nat :=
  directCost W ⟨0, .linear n2, [k2], n1, []⟩ + directCost W ⟨0, .linear n1, [k1], n2 + k2 - 1, []⟩
def modelDirL (W : Weights) (n1 n2 k1 k2 : Nat) : Nat := directCost W ⟨0, .linear n2, [k2], n1 * k1, []⟩

theorem costModel_wMul :
    (∀ {n1 n2 k1 k2 : Nat}, k1 ≤ n1 → k2 ≤ n2 →
      modelSepC wMul n1 n2 k1 k2 = mulSepC n1 n2 k1 k2 ∧ modelDirC wMul n1 n2 k1 k2 = mulC2 n1 n2 k1 k2) ∧
    (∀ {n1 n2 k1 k2 : Nat}, 1 ≤ n1 → 1 ≤ n2 → 1 ≤ k1 → 1 ≤ k2 →
      modelSepL wMul n1 n2 k1 k2 = mulSepL n1 n2 k1 k2 ∧ modelDirL wMul n1 n2 k1 k2 = mulL2 n1 n2 k1 k2) := by
  refine ⟨fun {n1 n2 k1 k2} h1 h2 => ?_, fun {n1 n2 k1 k2} hn1 hn2 h1 h2 => ?_⟩
  · obtain ⟨c1, -, c3, -, -⟩ := counts_cyclic h1 h2
    simp [modelSepC, modelDirC, directCost, ConvCostModel.terms, Req.outLen, Req.startLen, wMul,
      Nat.min_eq_left h1, Nat.min_eq_left h2, c1, c3]
    constructor <;> ac_rfl
  · obtain ⟨c1, c2, -⟩ := counts_linear (n1 := n1) (n2 := n2) h1 h2
    simp [modelSepL, modelDirL, directCost, ConvCostModel.terms, Req.outLen, Req.startLen,
      ConvCostModel.growth, wMul, Nat.min_eq_left (by omega : k1 ≤ n1 + (k1 - 1)),
      Nat.min_eq_left (by omega : k2 ≤ n2 + (k2 - 1)), c1, c2]
    constructor <;> ac_rfl

theorem wOps_eq (r : Req) : directCost wOps r = 3 * directCost wMul r := by
  simp [directCost, wOps, wMul, Nat.mul_assoc]

theorem costModel_wOps (n1 n2 k1 k2 : Nat) :
    modelSepC wOps n1 n2 k1 k2 = 3 * modelSepC wMul n1 n2 k1 k2 ∧
      modelDirC wOps n1 n2 k1 k2 = 3 * modelDirC wMul n1 n2 k1 k2 ∧
      modelSepL wOps n1 n2 k1 k2 = 3 * modelSepL wMul n1 n2 k1 k2 ∧
      modelDirL wOps n1 n2 k1 k2 = 3 * modelDirL wMul n1 n2 k1 k2 := by
  simp only [modelSepC, modelDirC, modelSepL, modelDirL, wOps_eq, Nat.mul_add, and_self]

/-- The rows of the prediction (section 5): products direct and separable, intermediate words,
and the readings of the cost model with `wMul` and `wOps`. Kernel-decided. -/
theorem table :
    [mulC2 4 4 3 3, mulSepC 4 4 3 3, interC 4 4, mulL2 4 4 3 3, mulSepL 4 4 3 3, interL 4 4 3,
      mulC2 8 8 5 5, mulSepC 8 8 5 5, interC 8 8, mulC2 4 4 2 2, mulSepC 4 4 2 2, interC 4 4,
      mulL2 4 4 2 2, mulSepL 4 4 2 2, interL 4 4 2, mulC2 4 4 1 3, mulSepC 4 4 1 3, interC 4 4] =
      [144, 96, 16, 144, 120, 24, 1600, 640, 64, 64, 64, 16, 64, 72, 20, 48, 64, 16] ∧
    [modelDirC wMul 4 4 3 3, modelSepC wMul 4 4 3 3, modelDirL wMul 4 4 3 3, modelSepL wMul 4 4 3 3,
      modelDirC wMul 8 8 5 5, modelSepC wMul 8 8 5 5, modelDirC wMul 4 4 2 2, modelSepC wMul 4 4 2 2,
      modelDirL wMul 4 4 2 2, modelSepL wMul 4 4 2 2, modelDirC wMul 4 4 1 3, modelSepC wMul 4 4 1 3] =
      [144, 96, 144, 120, 1600, 640, 64, 64, 64, 72, 48, 64] ∧
    [modelDirC wOps 4 4 3 3, modelSepC wOps 4 4 3 3, modelDirL wOps 4 4 3 3, modelSepL wOps 4 4 3 3] =
      [432, 288, 432, 360] := by
  decide +kernel

end SeparableConv
