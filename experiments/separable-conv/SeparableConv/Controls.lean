import SeparableConv.Finder

/-!
# Negative controls and named kernels (H1, H2, H3)

Each statement is decided by the Lean kernel (`decide +kernel`) on concrete inputs, except
`c1_every_certificate`, which applies `check_false_of_not_rank1`. They show that the checks of
the experiment fail where they should; a single input shows that a hypothesis is used, not how
often.

* C1: kernels without `Rank1` are rejected with the certificates tried, with every certificate,
  and by `separate?`;
* C2: wrong certificates of a separable kernel are rejected, a transposed one included;
* C3: `checkEdges`, which compares row 0 and column 0 only, accepts C1's kernel, and the
  separable form then differs from the direct one on an impulse;
* C4: `findNoGcd`, the finder without the gcd step, returns a certificate that `check` rejects;
* C5: the cyclic and linear conventions differ, and without `k2 ≤ n2` the cyclic forms differ;
* C6: zero and degenerate kernels are accepted by `separate?`;
* C8: `sepCorr`, the separable form written as correlation, differs from `lconv2` on Sobel;
* `named_kernels`: what `separate?` returns on the named kernels of the pre-registration (H3 b).
-/

namespace SeparableConv

/-! ## C1 -/

/-- Kernel A with one entry changed: rank two. -/
def kC1 : Nat → Nat → Int := ofRows [[1, 2, 1], [2, 4, 2], [1, 2, 2]]
/-- Rank two, mostly zero. -/
def kC1b : Nat → Nat → Int := ofRows [[1, 0, 0], [0, 1, 0], [0, 0, 0]]

theorem c1_rejected :
    ¬ Rank1 3 3 kC1 ∧ check 3 3 kC1 (ofList [1, 2, 1]) (ofList [1, 2, 1]) = false ∧
      check 3 3 kC1 (ofList [1, 2, 1]) (ofList [1, 2, 2]) = false ∧ separate? 3 3 kC1 = none ∧
    ¬ Rank1 3 3 kC1b ∧ check 3 3 kC1b (ofList [1, 2, 1]) (ofList [1, 2, 1]) = false ∧
      check 3 3 kC1b (ofList [1, 2, 1]) (ofList [1, 2, 2]) = false ∧ separate? 3 3 kC1b = none := by
  decide +kernel

theorem c1_every_certificate (u v : Nat → Int) :
    check 3 3 kC1 u v = false ∧ check 3 3 kC1b u v = false :=
  ⟨check_false_of_not_rank1 c1_rejected.1 u v, check_false_of_not_rank1 c1_rejected.2.2.2.2.1 u v⟩

/-! ## C2 -/

theorem c2_wrong_certificates :
    check 3 3 kA (ofList uA) (ofList vA) = true ∧
    check 3 3 kA (ofList [1, 2, 1]) (ofList [1, 2, 2]) = false ∧
    check 3 3 kA (ofList [2, 4, 2]) (ofList [1, 2, 1]) = false ∧
    check 3 3 kA (ofList [0, 0, 0]) (ofList [0, 0, 0]) = false ∧
    check 3 3 kB (ofList [1, 5, 9]) (ofList [3, 1, 4]) = false ∧
    check 3 3 kB (ofList uB) (ofList vB) = true := by
  decide +kernel

/-! ## C3 -/

/-- A mutant checker: row 0 and column 0 only. -/
def checkEdges (k1 k2 : Nat) (K : Nat → Nat → Int) (u v : Nat → Int) : Bool :=
  (List.range k1).all (fun p => K p 0 == u p * v 0) && (List.range k2).all (fun q => K 0 q == u 0 * v q)

/-- The impulse at `(0, 0)`. -/
def impulse (i j : Nat) : Int := if i = 0 ∧ j = 0 then 1 else 0

theorem c3_edges_only :
    checkEdges 3 3 kC1 (ofList [1, 2, 1]) (ofList [1, 2, 1]) = true ∧
    sepC 4 4 3 3 (ofList [1, 2, 1]) (ofList [1, 2, 1]) impulse 2 2 = 1 ∧
    cconv2 4 4 3 3 impulse kC1 2 2 = 2 := by
  decide +kernel

/-! ## C4 -/

/-- A mutant finder: the first non-zero row itself as `v`, no gcd. -/
def findNoGcd (k1 k2 : Nat) (K : Nat → Nat → Int) : List Int × List Int :=
  match (indices k1 k2).find? (fun pq => K pq.1 pq.2 != 0) with
  | none => (List.replicate k1 0, List.replicate k2 0)
  | some (p0, q0) => ((List.range k1).map fun p => K p q0 / K p0 q0, (List.range k2).map fun q => K p0 q)

def kC4 : Nat → Nat → Int := ofRows [[2, 2], [3, 3]]

theorem c4_no_gcd :
    findNoGcd 2 2 kC4 = ([1, 1], [2, 2]) ∧ check 2 2 kC4 (ofList [1, 1]) (ofList [2, 2]) = false ∧
    find 2 2 kC4 = ([2, 3], [1, 1]) ∧ separate? 2 2 kC4 = some ([2, 3], [1, 1]) := by
  decide +kernel

/-! ## C5 -/

def ones (_ _ : Nat) : Int := 1

theorem c5_conventions :
    (∀ a, a < 4 → ∀ b, b < 4 → cconv2 4 4 3 3 ones ones a b = 9) ∧
    (∀ a, a < 6 → ∀ b, b < 6 →
      lconv2 4 4 3 3 ones ones a b = ofList [1, 2, 3, 3, 2, 1] a * ofList [1, 2, 3, 3, 2, 1] b) := by
  decide +kernel

/-- A kernel wider than the image (`n2 = 2`, `k2 = 3`): the cyclic forms differ. -/
theorem c5_wider_kernel :
    sepC 1 2 1 3 (ofList [1]) (ofList [1, 1, 1]) ones 0 0 = 2 ∧
    cconv2 1 2 1 3 ones (outer (ofList [1]) (ofList [1, 1, 1])) 0 0 = 3 := by
  decide +kernel

/-! ## C6 -/

theorem c6_degenerate :
    separate? 3 3 (ofRows []) = some ([0, 0, 0], [0, 0, 0]) ∧
    separate? 3 3 (ofRows [[3, 0, 1], [0, 0, 0], [6, 0, 2]]) = some ([1, 0, 2], [3, 0, 1]) ∧
    separate? 1 3 (ofRows [[2, 4, 6]]) = some ([2], [1, 2, 3]) ∧
    separate? 3 1 (ofRows [[-2], [4], [6]]) = some ([-2, 4, 6], [1]) := by
  decide +kernel

/-! ## C8 -/

/-- Correlation in place of convolution: the index `k + j` in place of `k - j`. -/
def lcorr (n : Nat) (a b : Nat → Int) (k : Nat) : Int :=
  isum n (fun i => isum n (fun j => if i = k + j then a i * b j else 0))

/-- The separable linear form with both passes written as correlation. -/
def sepCorr (n1 n2 k1 k2 : Nat) (u v : Nat → Int) (x : Nat → Nat → Int) (a b : Nat) : Int :=
  lcorr (n1 + k1 - 1) (trunc n1 (fun i => lcorr (n2 + k2 - 1) (trunc n2 (x i)) (trunc k2 v) b))
    (trunc k1 u) a

/-- The Sobel kernel `(1, 2, 1) ⊗ (1, 0, -1)` and the ramp `x i j = j`. -/
def sobel : Nat → Nat → Int := outer (ofList [1, 2, 1]) (ofList [1, 0, -1])
def ramp (_ j : Nat) : Int := j

def grid5 (f : Nat → Nat → Int) : List (List Int) :=
  (List.range 5).map fun a => (List.range 5).map fun b => f a b

theorem c8_correlation :
    grid5 (lconv2 3 3 3 3 ramp sobel) =
      [[0, 1, 2, -1, -2], [0, 3, 6, -3, -6], [0, 4, 8, -4, -8], [0, 3, 6, -3, -6], [0, 1, 2, -1, -2]] ∧
    grid5 (sepCorr 3 3 3 3 (ofList [1, 2, 1]) (ofList [1, 0, -1]) ramp) =
      [[-8, 4, 8, 0, 0], [-6, 3, 6, 0, 0], [-2, 1, 2, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] := by
  decide +kernel

/-! ## Named kernels (H3 b) -/

theorem named_kernels :
    separate? 3 3 kA = some (uA, vA) ∧ separate? 3 3 kB = some (uB, vB) ∧
    separate? 5 5 (outer (ofList [1, 4, 6, 4, 1]) (ofList [1, 4, 6, 4, 1])) =
      some ([1, 4, 6, 4, 1], [1, 4, 6, 4, 1]) ∧
    separate? 3 3 ones = some ([1, 1, 1], [1, 1, 1]) ∧
    separate? 3 3 (outer (ofList [6, 12, 6]) (ofList [1, 2, 1])) = some ([6, 12, 6], [1, 2, 1]) ∧
    separate? 3 3 sobel = some ([1, 2, 1], [1, 0, -1]) := by
  decide +kernel

end SeparableConv
