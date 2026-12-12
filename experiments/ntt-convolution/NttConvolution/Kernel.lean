import NttConvolution.Transform
import ModularArithmetic.Kernel
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The 8-point transform and convolution as programs over `u32` words

Three straight-line programs of the evidentc IR, for a modulus `m ≤ 2^16`:

* `fwdProg m w` (`ntt8`): eight residues to their transform;
* `invProg m winv ninv` (`intt8`): eight residues to their inverse transform;
* `convProg m w winv ninv` (`conv8`): two sequences of eight residues to their cyclic
  convolution modulo `m`: both transforms, the eight pointwise products, the inverse transform.

Each output word is one row of a matrix of constants times the inputs (`rowE`): the sum of
the eight products `(x_j * c_j) % m`, then `% m`. The constants are `w^(j*k) % m` (`fwdC`) and
`ninv * winv^(j*k) % m` (`invC`), computed by the generator. The product is
`ModularArithmetic.mulSmallE`, the one-product multiplication of `experiments/modular-arithmetic`
for moduli up to `2^16` (`ModularArithmetic.mulSmallW_toNat`): a product of two numbers below
`2^16` does not wrap in a `u32`, and the sum of eight numbers below `2^16` does not either
(`dotW_toNat`), so no 64-bit intermediate is needed, which WGSL does not have. This is the
direct (quadratic) transform: 64 products for a transform and 200 for a convolution (the
products by the constant `1` are not removed); no butterfly network is generated.

The proofs go in two steps, as in `ModularArithmetic.Kernel`: a program returns functions of
words (`rowsProg_eval`, `convProg_eval`, by the IR's semantics, for every modulus and all
words), and the functions of words compute the transform on natural numbers (`rowW_fwd`,
`rowW_inv`, for words below `m ≤ 2^16`). With the theorems of `NttConvolution.Transform`:

* `fwdProg_ntt`, `invProg_intt`: the programs return the words of `ntt` and `intt`;
* `inv_fwd`: `intt8` after `ntt8` returns the eight residues, for admissible parameters;
* `convProg_cconv`: `conv8` returns the cyclic convolution modulo `m`;
* `convProg_exact`: and the cyclic convolution over the integers under the bound
  `8 * (A * B) < m`.

`Accepts m w winv ninv` is the decidable condition of all of these, and `kernels?` returns the
programs for accepted parameters only (`kernels?_eq_some_iff`). The emitted instance is
`m = 65521` (the modulus `M1` of `experiments/modular-arithmetic`, a prime below `2^16` by
`modulus_no_small_divisor`; `65520 = 2^4 * 4095`), `w = 7669`, a root of unity of order 8
(`instance_accepts`, `root_order`).
-/

namespace NttConvolution

open Evidentc Evidentc.Ir
open ModularArithmetic (nat mulSmallE mulSmallW mulSmallW_toNat eq_ofNat_of_toNat)

/-! ## The constants -/

/-- The constant of row `k` and column `j` of the transform: `w^(j*k)` modulo `m`. -/
def fwdC (m w k j : Nat) : Nat := w ^ (j * k) % m

/-- The constant of row `k` and column `j` of the inverse transform: `ninv * winv^(j*k)`
modulo `m`. -/
def invC (m winv ninv k j : Nat) : Nat := ninv * winv ^ (j * k) % m

/-- The transform as a sum of products reduced one by one. -/
theorem ntt_eq_rows (m n w : Nat) (x : Nat → Nat) (k : Nat) :
    ntt m n w x k = sum n (fun j => fwdC m w k j * x j % m) % m :=
  sum_mod_congr fun j _ => by rw [fwdC, Nat.mod_mod, Nat.mod_mul_mod]

theorem intt_eq_rows (m n winv ninv : Nat) (x : Nat → Nat) (k : Nat) :
    intt m n winv ninv x k = sum n (fun j => invC m winv ninv k j * x j % m) % m := by
  rw [intt, ntt, Nat.mul_mod_mod, mul_sum]
  exact sum_mod_congr fun j _ => by rw [invC, Nat.mod_mod, Nat.mod_mul_mod, Nat.mul_assoc]

/-! ## One row on words -/

/-- The sum of the products `(x j * c j) % m` for `j` from `0` to `n`, on words. -/
def dotW (m : Nat) (c : Nat → Nat) (x : Nat → BitVec 32) : Nat → BitVec 32
  | 0 => mulSmallW m (x 0) (BitVec.ofNat 32 (c 0))
  | n + 1 => dotW m c x n + mulSmallW m (x (n + 1)) (BitVec.ofNat 32 (c (n + 1)))

/-- One output word: the sum of `dotW`, reduced modulo `m`. -/
def rowW (m : Nat) (c : Nat → Nat) (x : Nat → BitVec 32) (n : Nat) : BitVec 32 :=
  dotW m c x n % BitVec.ofNat 32 m

/-- The expression of `dotW`. -/
def dotE (m : Nat) (c : Nat → Nat) (x : Nat → Expr) : Nat → Expr
  | 0 => mulSmallE m (x 0) (nat (c 0))
  | n + 1 => .add (dotE m c x n) (mulSmallE m (x (n + 1)) (nat (c (n + 1))))

/-- The expression of `rowW`. -/
def rowE (m : Nat) (c : Nat → Nat) (x : Nat → Expr) (n : Nat) : Expr :=
  .rem (dotE m c x n) (nat m)

theorem dotE_eval (m : Nat) (c : Nat → Nat) (x : Nat → Expr) (xv : Nat → BitVec 32) (env : Env)
    (n : Nat) (h : ∀ j, j ≤ n → (x j).eval env = some (xv j)) :
    (dotE m c x n).eval env = some (dotW m c xv n) := by
  induction n with
  | zero => simp [dotE, dotW, mulSmallE, mulSmallW, Expr.eval, h 0 (Nat.le_refl 0)]
  | succ n ih =>
    simp [dotE, dotW, mulSmallE, mulSmallW, Expr.eval, h (n + 1) (Nat.le_refl _),
      ih (fun j hj => h j (Nat.le_succ_of_le hj))]

theorem rowE_eval (m : Nat) (c : Nat → Nat) (x : Nat → Expr) (xv : Nat → BitVec 32) (env : Env)
    (n : Nat) (h : ∀ j, j ≤ n → (x j).eval env = some (xv j)) :
    (rowE m c x n).eval env = some (rowW m c xv n) := by
  simp [rowE, rowW, Expr.eval, dotE_eval m c x xv env n h]

/-- No sum of a row wraps: for `m ≤ 2^16`, at most `2^16` terms, constants below `m` and words
below `m`, the word of `dotW` is the integer sum of the reduced products. -/
theorem dotW_toNat {m : Nat} (hm : m ≤ 2 ^ 16) {c : Nat → Nat} {x : Nat → BitVec 32} (n : Nat)
    (hn : n < 2 ^ 16) (hc : ∀ j, j ≤ n → c j < m) (hx : ∀ j, j ≤ n → (x j).toNat < m) :
    (dotW m c x n).toNat = sum (n + 1) (fun j => c j * (x j).toNat % m) := by
  have term : ∀ j, j ≤ n →
      (mulSmallW m (x j) (BitVec.ofNat 32 (c j))).toNat = c j * (x j).toNat % m := by
    intro j hj
    have hcj := hc j hj
    have e : (BitVec.ofNat 32 (c j)).toNat = c j := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [mulSmallW_toNat hm (hx j hj) (by rw [e]; exact hcj), e, Nat.mul_comm]
  induction n with
  | zero => simp only [dotW, sum, Nat.zero_add, term 0 (Nat.le_refl 0)]
  | succ n ih =>
    have ih' := ih (by omega) (fun j hj => hc j (Nat.le_succ_of_le hj))
      (fun j hj => hx j (Nat.le_succ_of_le hj)) (fun j hj => term j (Nat.le_succ_of_le hj))
    have hb : sum (n + 2) (fun j => c j * (x j).toNat % m) ≤ (n + 2) * (m - 1) :=
      sum_le fun j hj => by
        have := Nat.mod_lt (c j * (x j).toNat) (by have := hc 0 (Nat.zero_le _); omega : 0 < m)
        omega
    have hb2 : (n + 2) * (m - 1) ≤ 65536 * 65535 := Nat.mul_le_mul (by omega) (by omega)
    rw [dotW, BitVec.toNat_add, ih', term (n + 1) (Nat.le_refl _)]
    simp only [sum] at hb ⊢
    omega

/-- The word of a row is the sum of the products modulo `m`. -/
theorem rowW_toNat {m : Nat} (hm : m ≤ 2 ^ 16) {c : Nat → Nat} {x : Nat → BitVec 32} (n : Nat)
    (hn : n < 2 ^ 16) (hc : ∀ j, j ≤ n → c j < m) (hx : ∀ j, j ≤ n → (x j).toNat < m) :
    (rowW m c x n).toNat = sum (n + 1) (fun j => c j * (x j).toNat % m) % m := by
  rw [rowW, BitVec.toNat_umod, dotW_toNat hm n hn hc hx, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : m < 2 ^ 32)]

/-- A row of the constants `fwdC` on eight words below `m` is the transform. -/
theorem rowW_fwd {m : Nat} (hm0 : 0 < m) (hm : m ≤ 2 ^ 16) (w k : Nat) {x : Nat → BitVec 32}
    (hx : ∀ j, j < 8 → (x j).toNat < m) :
    (rowW m (fwdC m w k) x 7).toNat = ntt m 8 w (fun j => (x j).toNat) k := by
  rw [rowW_toNat (c := fwdC m w k) hm 7 (by decide) (fun j _ => Nat.mod_lt _ hm0)
    (fun j hj => hx j (by omega)), ntt_eq_rows]

/-- A row of the constants `invC` on eight words below `m` is the inverse transform. -/
theorem rowW_inv {m : Nat} (hm0 : 0 < m) (hm : m ≤ 2 ^ 16) (winv ninv k : Nat)
    {x : Nat → BitVec 32} (hx : ∀ j, j < 8 → (x j).toNat < m) :
    (rowW m (invC m winv ninv k) x 7).toNat = intt m 8 winv ninv (fun j => (x j).toNat) k := by
  rw [rowW_toNat (c := invC m winv ninv k) hm 7 (by decide) (fun j _ => Nat.mod_lt _ hm0)
    (fun j hj => hx j (by omega)), intt_eq_rows]

/-! ## The programs -/

def xNames : List String := ["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"]
def aNames : List String := ["a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7"]
def bNames : List String := ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"]
def faNames : List String := ["fa0", "fa1", "fa2", "fa3", "fa4", "fa5", "fa6", "fa7"]
def fbNames : List String := ["fb0", "fb1", "fb2", "fb3", "fb4", "fb5", "fb6", "fb7"]
def fcNames : List String := ["fc0", "fc1", "fc2", "fc3", "fc4", "fc5", "fc6", "fc7"]

/-- The variable of index `j` of a list of names. -/
def varOf (names : List String) (j : Nat) : Expr := .var (names.getD j "")

/-- Eight rows of constants `c k` on the parameters `x0, ..., x7`. -/
def rowsProg (m : Nat) (c : Nat → Nat → Nat) : ArrayProgram where
  params := xNames
  body := []
  results := (List.range 8).map fun k => rowE m (c k) (varOf xNames) 7

/-- `ntt8`: the transform of eight residues modulo `m` with the root `w`. -/
def fwdProg (m w : Nat) : ArrayProgram := rowsProg m (fwdC m w)

/-- `intt8`: the inverse transform, with the root `winv` and the factor `ninv`. -/
def invProg (m winv ninv : Nat) : ArrayProgram := rowsProg m (invC m winv ninv)

/-- `conv8`: the transforms of `a0, ..., a7` and `b0, ..., b7`, their pointwise products, and
the inverse transform of the products. -/
def convProg (m w winv ninv : Nat) : ArrayProgram where
  params := aNames ++ bNames
  body :=
    ((List.range 8).map fun k => .decl (faNames.getD k "") (rowE m (fwdC m w k) (varOf aNames) 7)) ++
    ((List.range 8).map fun k => .decl (fbNames.getD k "") (rowE m (fwdC m w k) (varOf bNames) 7)) ++
    ((List.range 8).map fun k =>
      .decl (fcNames.getD k "") (mulSmallE m (varOf faNames k) (varOf fbNames k)))
  results := (List.range 8).map fun k => rowE m (invC m winv ninv k) (varOf fcNames) 7

/-- A program of rows returns the rows on words, on every eight words and for every modulus
and constants. -/
theorem rowsProg_eval (m : Nat) (c : Nat → Nat → Nat) (x : Nat → BitVec 32) :
    (rowsProg m c).eval ((List.range 8).map x) =
      some ((List.range 8).map fun k => rowW m (c k) x 7) := by
  have hp : (rowsProg m c).params.Nodup ∧
      ((List.range 8).map x).length = (rowsProg m c).params.length := ⟨(by decide : xNames.Nodup), rfl⟩
  rw [ArrayProgram.eval, if_pos hp]
  rfl

/-- `conv8` returns, on every sixteen words, the rows of the inverse constants on the products
of the rows of the forward constants. -/
theorem convProg_eval (m w winv ninv : Nat) (a b : Nat → BitVec 32) :
    (convProg m w winv ninv).eval ((List.range 8).map a ++ (List.range 8).map b) =
      some ((List.range 8).map fun k => rowW m (invC m winv ninv k)
        (fun j => mulSmallW m (rowW m (fwdC m w j) a 7) (rowW m (fwdC m w j) b 7)) 7) := by
  have hp : (convProg m w winv ninv).params.Nodup ∧
      ((List.range 8).map a ++ (List.range 8).map b).length =
        (convProg m w winv ninv).params.length :=
    ⟨(by decide : (aNames ++ bNames).Nodup), rfl⟩
  rw [ArrayProgram.eval, if_pos hp]
  rfl

/-- The list of eight words, each given by its number. -/
theorem map_ofNat_congr {f : Nat → BitVec 32} {g : Nat → Nat}
    (h : ∀ k, k < 8 → (f k).toNat = g k) :
    (List.range 8).map f = (List.range 8).map fun k => BitVec.ofNat 32 (g k) :=
  List.map_congr_left fun k hk => eq_ofNat_of_toNat (h k (List.mem_range.1 hk))

/-- `ntt8` returns the words of the transform of eight residues, for every modulus
`0 < m ≤ 2^16` and every root. -/
theorem fwdProg_ntt {m : Nat} (hm0 : 0 < m) (hm : m ≤ 2 ^ 16) (w : Nat) {x : Nat → BitVec 32}
    (hx : ∀ j, j < 8 → (x j).toNat < m) :
    (fwdProg m w).eval ((List.range 8).map x) =
      some ((List.range 8).map fun k => BitVec.ofNat 32 (ntt m 8 w (fun j => (x j).toNat) k)) := by
  rw [fwdProg, rowsProg_eval]
  exact congrArg some (map_ofNat_congr fun k _ => rowW_fwd hm0 hm w k hx)

/-- `intt8` returns the words of the inverse transform of eight residues. -/
theorem invProg_intt {m : Nat} (hm0 : 0 < m) (hm : m ≤ 2 ^ 16) (winv ninv : Nat)
    {x : Nat → BitVec 32} (hx : ∀ j, j < 8 → (x j).toNat < m) :
    (invProg m winv ninv).eval ((List.range 8).map x) =
      some ((List.range 8).map fun k =>
        BitVec.ofNat 32 (intt m 8 winv ninv (fun j => (x j).toNat) k)) := by
  rw [invProg, rowsProg_eval]
  exact congrArg some (map_ofNat_congr fun k _ => rowW_inv hm0 hm winv ninv k hx)

/-- The parameters for which the programs are proven: admissible for the length 8, with
`winv = w^7` modulo `m`, and a modulus from `1` to `2^16`. -/
def Accepts (m w winv ninv : Nat) : Prop :=
  Admissible m 8 w ninv ∧ winv % m = w ^ 7 % m ∧ 0 < m ∧ m ≤ 2 ^ 16

instance (m w winv ninv : Nat) : Decidable (Accepts m w winv ninv) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem toNat_ofNat_lt {v m : Nat} (hv : v < m) (hm : m ≤ 2 ^ 16) :
    (BitVec.ofNat 32 v).toNat = v := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- `intt8` after `ntt8` returns the eight residues, for accepted parameters. -/
theorem inv_fwd {m w winv ninv : Nat} (h : Accepts m w winv ninv) {x : Nat → BitVec 32}
    (hx : ∀ j, j < 8 → (x j).toNat < m) :
    ((fwdProg m w).eval ((List.range 8).map x)).bind (invProg m winv ninv).eval =
      some ((List.range 8).map x) := by
  obtain ⟨ha, hwinv, hm0, hm⟩ := h
  have hy : ∀ j, j < 8 → (BitVec.ofNat 32 (ntt m 8 w (fun j => (x j).toNat) j)).toNat < m :=
    fun j _ => by rw [toNat_ofNat_lt (ntt_lt hm0 ..) hm]; exact ntt_lt hm0 ..
  rw [fwdProg_ntt hm0 hm w hx, Option.bind_some, invProg_intt hm0 hm winv ninv hy]
  refine congrArg some (List.map_congr_left fun k hk => ?_)
  have hk8 := List.mem_range.1 hk
  rw [show (fun j => (BitVec.ofNat 32 (ntt m 8 w (fun j => (x j).toNat) j)).toNat) =
      ntt m 8 w (fun j => (x j).toNat) from
    funext fun j => toNat_ofNat_lt (ntt_lt hm0 ..) hm,
    intt_ntt ha hwinv _ hk8, Nat.mod_eq_of_lt (hx k hk8), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `conv8` returns the words of the cyclic convolution modulo `m` of two sequences of eight
residues, for accepted parameters. -/
theorem convProg_cconv {m w winv ninv : Nat} (h : Accepts m w winv ninv) {a b : Nat → BitVec 32}
    (ha : ∀ j, j < 8 → (a j).toNat < m) (hb : ∀ j, j < 8 → (b j).toNat < m) :
    (convProg m w winv ninv).eval ((List.range 8).map a ++ (List.range 8).map b) =
      some ((List.range 8).map fun k =>
        BitVec.ofNat 32 (cconv 8 (fun j => (a j).toNat) (fun j => (b j).toNat) k % m)) := by
  obtain ⟨hadm, hwinv, hm0, hm⟩ := h
  rw [convProg_eval]
  refine congrArg some (map_ofNat_congr fun k hk => ?_)
  have hc : ∀ j, j < 8 →
      (mulSmallW m (rowW m (fwdC m w j) a 7) (rowW m (fwdC m w j) b 7)).toNat =
        ntt m 8 w (fun j => (a j).toNat) j * ntt m 8 w (fun j => (b j).toNat) j % m := by
    intro j _
    have ea := rowW_fwd hm0 hm w j ha
    have eb := rowW_fwd hm0 hm w j hb
    rw [mulSmallW_toNat hm (ea ▸ ntt_lt hm0 ..) (eb ▸ ntt_lt hm0 ..), ea, eb]
  rw [rowW_inv hm0 hm winv ninv k (fun j hj => by rw [hc j hj]; exact Nat.mod_lt _ hm0),
    intt_congr (y := fun i => ntt m 8 w (fun j => (a j).toNat) i *
      ntt m 8 w (fun j => (b j).toNat) i % m) (fun j hj => by rw [hc j hj]),
    intt_mul_ntt hadm hwinv _ _ hk]

/-- Exact integer convolution by `conv8`: for residues bounded by `A` and `B` with
`8 * (A * B) < m`, the program returns the words of the cyclic convolution over the integers. -/
theorem convProg_exact {m w winv ninv A B : Nat} (h : Accepts m w winv ninv)
    {a b : Nat → BitVec 32} (ha : ∀ j, j < 8 → (a j).toNat < m) (hb : ∀ j, j < 8 → (b j).toNat < m)
    (hA : ∀ j, j < 8 → (a j).toNat ≤ A) (hB : ∀ j, j < 8 → (b j).toNat ≤ B)
    (hAB : 8 * (A * B) < m) :
    (convProg m w winv ninv).eval ((List.range 8).map a ++ (List.range 8).map b) =
      some ((List.range 8).map fun k =>
        BitVec.ofNat 32 (cconv 8 (fun j => (a j).toNat) (fun j => (b j).toNat) k)) := by
  rw [convProg_cconv h ha hb]
  refine congrArg some (List.map_congr_left fun k hk => ?_)
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (cconv_le (List.mem_range.1 hk) hA hB) hAB)]

/-! ## Accepted parameters only -/

def fwdName : String := "ntt8"
def invName : String := "intt8"
def convName : String := "conv8"

/-- The three programs, by name. -/
def kernelFns (m w winv ninv : Nat) : List (String × ArrayProgram) :=
  [(fwdName, fwdProg m w), (invName, invProg m winv ninv), (convName, convProg m w winv ninv)]

/-- The programs of the parameters, if they are accepted. -/
def kernels? (m w winv ninv : Nat) : Option (List (String × ArrayProgram)) :=
  if Accepts m w winv ninv then some (kernelFns m w winv ninv) else none

/-- `kernels?` returns programs exactly for accepted parameters, and then the three programs
of these parameters. -/
theorem kernels?_eq_some_iff (m w winv ninv : Nat) (fns : List (String × ArrayProgram)) :
    kernels? m w winv ninv = some fns ↔ Accepts m w winv ninv ∧ fns = kernelFns m w winv ninv := by
  unfold kernels?
  split
  · next h => simp [h, eq_comm]
  · next h => simp [h]

/-! ## The emitted instance -/

/-- The modulus: `ModularArithmetic.M1`, below `2^16` (`modulus_no_small_divisor`). -/
def M : Nat := 65521
/-- A root of unity of order 8 modulo `M`. -/
def W : Nat := 7669
/-- Its inverse, `W^7` modulo `M`. -/
def WINV : Nat := 57490
/-- The inverse of `8` modulo `M`. -/
def NINV : Nat := 57331

theorem modulus_eq : M = ModularArithmetic.M1 := rfl

theorem instance_accepts : Accepts M W WINV NINV := by decide +kernel

/-- `W` has order exactly 8 modulo `M`: its powers from the first to the eighth are `7669`,
`41224`, `8031`, `65520` (which is `M - 1`), `57852`, `24297`, `57490` and `1`. -/
theorem root_order : (List.range 8).map (fun e => W ^ (e + 1) % M) =
    [7669, 41224, 8031, 65520, 57852, 24297, 57490, 1] := by decide +kernel

/-- `M` has no divisor from `2` to `255`, and `256^2 > M`: it is prime. No theorem uses it. -/
theorem modulus_no_small_divisor : (∀ d, d < 256 → 2 ≤ d → M % d ≠ 0) ∧ M < 256 * 256 := by
  decide +kernel

/-- The emitted programs. -/
def instanceFns : List (String × ArrayProgram) := kernelFns M W WINV NINV

theorem kernels_instance : kernels? M W WINV NINV = some instanceFns :=
  (kernels?_eq_some_iff ..).2 ⟨instance_accepts, rfl⟩

theorem programs_checked : instanceFns.all (·.2.checked) = true := by decide +kernel

/-! ## Rust and WGSL -/

def rustOf (name : String) (p : ArrayProgram) : Rust.ArrayFnDef := p.toRust name
def wgslOf (name : String) (p : ArrayProgram) : Wgsl.ArrayFnDef := p.toWgsl name

/-- For a checked program, the Rust AST returns what the program returns on every list of
arguments (`Ir.ArrayProgram.toRust_eval`). -/
theorem rust_eval (name : String) (p : ArrayProgram) (h : p.checked = true)
    (args : List (BitVec 32)) : (rustOf name p).eval args = p.eval args :=
  p.toRust_eval name h args

theorem wgsl_eval (name : String) (p : ArrayProgram) (h : p.checked = true)
    (args : List (BitVec 32)) : (wgslOf name p).eval args = p.eval args :=
  p.toWgsl_eval name h args

theorem wgsl_noConstArith (name : String) (p : ArrayProgram) (h : p.checked = true) :
    (wgslOf name p).noConstArith = true :=
  p.toWgsl_noConstArith name h

end NttConvolution
