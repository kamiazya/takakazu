import Radix2Fft.Fft
import NttConvolution.Kernel
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# The 8-point fast transform as a program over `u32` words

`fftProg m w` (`fft8`) is a straight-line program of the evidentc IR, generated from the
recursion of `Radix2Fft.fft` (`fftStmts`): for each of the seven sub-transforms of length 2, 4
and 8, one product by a twiddle factor for each pair of outputs (`t = (o * c) % m`), then the
butterfly `e + t` and `e - t` modulo `m`. The operations on words are those of
`experiments/modular-arithmetic`, whose values on residues are proven there:
`ModularArithmetic.mulSmallE` (the one-product multiplication, `mulSmallW_toNat`, for
`m ≤ 2^16`), `addE` and `subE` (`addW_toNat`, `subW_toNat`, for `m < 2^32`). The twiddle
factors `w^k % m` are constants computed by the generator. No 64-bit intermediate is used.

The proof is in two steps, as in `NttConvolution.Kernel`:

* `fftProg_eval`: the program returns the eight words of `fftW m w 3 x`, the recursion of
  `fft` on words, for every modulus, root and words (by the IR's semantics);
* `fftW_toNat`: on words below `m ≤ 2^16`, `fftW` computes `fft` on their numbers.

With `fft_eq_ntt`, `fftProg_ntt` states that `fft8` returns the words of the direct transform
`NttConvolution.ntt m 8 w`, the values of `ntt8` of ntt-convolution, for every modulus
`1 < m ≤ 2^16` and root `w` with `w^4 = -1` modulo `m`. `kernel?` returns the program exactly
for such parameters (`kernel?_eq_some_iff`); the emitted instance is the instance of
ntt-convolution, `m = 65521`, `w = 7669` (`instance_accepts`).
-/

namespace Radix2Fft

open Evidentc Evidentc.Ir NttConvolution
open ModularArithmetic (nat addE subE mulSmallE addW subW mulSmallW addE_computes subE_computes
  mulSmallE_computes addW_toNat subW_toNat mulSmallW_toNat eq_ofNat_of_toNat)

/-! ## The recursion on words -/

/-- `fft` on words: the leaves are the input words, and each butterfly is `addW` and `subW` of
the even word and the product `mulSmallW` of the odd word by the constant `w^k % m`. -/
def fftW (m : Nat) : (w s : Nat) → (Nat → BitVec 32) → Nat → BitVec 32
  | _, 0, x, _ => x 0
  | w, s + 1, x, k =>
    if k < 2 ^ s then
      addW m (fftW m (w ^ 2 % m) s (fun j => x (2 * j)) k)
        (mulSmallW m (fftW m (w ^ 2 % m) s (fun j => x (2 * j + 1)) k) (BitVec.ofNat 32 (w ^ k % m)))
    else
      subW m (fftW m (w ^ 2 % m) s (fun j => x (2 * j)) (k - 2 ^ s))
        (mulSmallW m (fftW m (w ^ 2 % m) s (fun j => x (2 * j + 1)) (k - 2 ^ s))
          (BitVec.ofNat 32 (w ^ (k - 2 ^ s) % m)))

theorem fft_lt {m : Nat} (hm : 0 < m) (w s : Nat) (x : Nat → Nat) (k : Nat) : fft m w s x k < m := by
  cases s with
  | zero => exact Nat.mod_lt _ hm
  | succ s => unfold fft; split <;> exact Nat.mod_lt _ hm

/-- On words below `m ≤ 2^16`, `fftW` computes `fft` on their numbers, on every index below
`2^s`. -/
theorem fftW_toNat {m : Nat} (hm0 : 0 < m) (hm : m ≤ 2 ^ 16) :
    ∀ (s w : Nat) (x : Nat → BitVec 32), (∀ j, j < 2 ^ s → (x j).toNat < m) →
      ∀ k, k < 2 ^ s → (fftW m w s x k).toNat = fft m w s (fun j => (x j).toNat) k := by
  intro s
  induction s with
  | zero =>
    intro w x hx k _
    simp only [fftW, fft]
    exact (Nat.mod_eq_of_lt (hx 0 (by decide))).symm
  | succ s ih =>
    intro w x hx k hk
    have hm32 : m < 2 ^ 32 := by omega
    have hxe : ∀ j, j < 2 ^ s → (x (2 * j)).toNat < m := fun j hj =>
      hx _ (by rw [Nat.pow_succ]; omega)
    have hxo : ∀ j, j < 2 ^ s → (x (2 * j + 1)).toNat < m := fun j hj =>
      hx _ (by rw [Nat.pow_succ]; omega)
    have hc : ∀ e, (BitVec.ofNat 32 (w ^ e % m)).toNat = w ^ e % m := fun e => by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := Nat.mod_lt (w ^ e) hm0; omega)
    -- The two half transforms and the product by the twiddle, at an index below `2^s`.
    have parts : ∀ k', k' < 2 ^ s →
        (fftW m (w ^ 2 % m) s (fun j => x (2 * j)) k').toNat =
          fft m (w ^ 2 % m) s (evens fun j => (x j).toNat) k' ∧
        (mulSmallW m (fftW m (w ^ 2 % m) s (fun j => x (2 * j + 1)) k')
          (BitVec.ofNat 32 (w ^ k' % m))).toNat =
          w ^ k' % m * fft m (w ^ 2 % m) s (odds fun j => (x j).toNat) k' % m := by
      intro k' hk'
      have he := ih (w ^ 2 % m) _ hxe k' hk'
      have ho := ih (w ^ 2 % m) _ hxo k' hk'
      refine ⟨he, ?_⟩
      rw [mulSmallW_toNat hm (by rw [ho]; exact fft_lt hm0 ..)
        (by rw [hc]; exact Nat.mod_lt _ hm0), ho, hc, Nat.mul_comm]
      rfl
    unfold fftW fft
    split
    · next hlt =>
      obtain ⟨he, ht⟩ := parts k hlt
      rw [addW_toNat hm32 (by rw [he]; exact fft_lt hm0 ..) (by rw [ht]; exact Nat.mod_lt _ hm0),
        he, ht]
    · next hge =>
      have hk' : k - 2 ^ s < 2 ^ s := by rw [Nat.pow_succ] at hk; omega
      obtain ⟨he, ht⟩ := parts (k - 2 ^ s) hk'
      rw [subW_toNat hm32 (by rw [he]; exact fft_lt hm0 ..) (by rw [ht]; exact Nat.mod_lt _ hm0),
        he, ht, Nat.add_comm]

/-! ## The program -/

/-- The digits of the indices of the names. -/
def digit (k : Nat) : String := ["0", "1", "2", "3", "4", "5", "6", "7"].getD k "_"

/-- The statements of the transform of length `2^s` of the expressions `x`, with the names that
start with `pre`, and the expressions of its results: the statements of the even and the odd
half (prefixes `pre ++ "e"` and `pre ++ "o"`), then for each `k < 2^(s-1)` the product
`pre t k` and the two outputs `pre y k` and `pre y (k + 2^(s-1))`. -/
def fftStmts (m : Nat) : (w s : Nat) → String → (Nat → Expr) → List Stmt × (Nat → Expr)
  | _, 0, _, x => ([], fun _ => x 0)
  | w, s + 1, pre, x =>
    let ev := fftStmts m (w ^ 2 % m) s (pre ++ "e") (fun j => x (2 * j))
    let od := fftStmts m (w ^ 2 % m) s (pre ++ "o") (fun j => x (2 * j + 1))
    let t := fun k => pre ++ "t" ++ digit k
    let y := fun k => pre ++ "y" ++ digit k
    (ev.1 ++ od.1 ++ (List.range (2 ^ s)).flatMap (fun k =>
      [.decl (t k) (mulSmallE m (od.2 k) (nat (w ^ k % m))),
       .decl (y k) (addE m (ev.2 k) (.var (t k))),
       .decl (y (k + 2 ^ s)) (subE m (ev.2 k) (.var (t k)))]),
     fun k => .var (y k))

/-- `fft8`: the fast transform of `x0, ..., x7` modulo `m` with the root `w`. -/
def fftProg (m w : Nat) : ArrayProgram where
  params := xNames
  body := (fftStmts m w 3 "f" (varOf xNames)).1
  results := (List.range 8).map (fftStmts m w 3 "f" (varOf xNames)).2

set_option maxHeartbeats 4000000 in
/-- `fft8` returns the eight words of `fftW m w 3`, on every eight words, modulus and root. -/
theorem fftProg_eval (m w : Nat) (x : Nat → BitVec 32) :
    (fftProg m w).eval ((List.range 8).map x) =
      some ((List.range 8).map fun k => fftW m w 3 x k) := by
  have hp : (fftProg m w).params.Nodup ∧
      ((List.range 8).map x).length = (fftProg m w).params.length := ⟨(by decide : xNames.Nodup), rfl⟩
  rw [ArrayProgram.eval, if_pos hp]
  rfl

/-- `fft8` returns the words of the direct transform `ntt m 8 w` of eight residues, for every
modulus `1 < m ≤ 2^16` and root `w` with `w^4 = -1` modulo `m`. -/
theorem fftProg_ntt {m w : Nat} (hm1 : 1 < m) (hm : m ≤ 2 ^ 16) (ht : HalfTurn m 2 w)
    {x : Nat → BitVec 32} (hx : ∀ j, j < 8 → (x j).toNat < m) :
    (fftProg m w).eval ((List.range 8).map x) =
      some ((List.range 8).map fun k => BitVec.ofNat 32 (ntt m 8 w (fun j => (x j).toNat) k)) := by
  have hm0 : 0 < m := by omega
  rw [fftProg_eval]
  exact congrArg some (map_ofNat_congr fun k hk =>
    (fftW_toNat hm0 hm 3 w x hx k hk).trans (fft_eq_ntt hm0 3 w _ ht k hk))

/-- `fft8` can replace `ntt8` of ntt-convolution: on eight words below `m`, both programs
return the same words, for every modulus `1 < m ≤ 2^16` and root with `w^4 = -1` modulo `m`. -/
theorem fftProg_eq_fwdProg {m w : Nat} (hm1 : 1 < m) (hm : m ≤ 2 ^ 16) (ht : HalfTurn m 2 w)
    {x : Nat → BitVec 32} (hx : ∀ j, j < 8 → (x j).toNat < m) :
    (fftProg m w).eval ((List.range 8).map x) = (fwdProg m w).eval ((List.range 8).map x) := by
  rw [fftProg_ntt hm1 hm ht hx, fwdProg_ntt (by omega) hm w hx]

/-! ## Accepted parameters only -/

/-- The parameters for which `fft8` is proven: a modulus from `2` to `2^16` and a root with
`w^4 = -1` modulo `m`. -/
def Accepts (m w : Nat) : Prop := 1 < m ∧ m ≤ 2 ^ 16 ∧ HalfTurn m 2 w

instance (m w : Nat) : Decidable (Accepts m w) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def fftName : String := "fft8"

/-- The program of the parameters, if they are accepted. -/
def kernel? (m w : Nat) : Option (List (String × ArrayProgram)) :=
  if Accepts m w then some [(fftName, fftProg m w)] else none

theorem kernel?_eq_some_iff (m w : Nat) (fns : List (String × ArrayProgram)) :
    kernel? m w = some fns ↔ Accepts m w ∧ fns = [(fftName, fftProg m w)] := by
  unfold kernel?
  split
  · next h => simp [h, eq_comm]
  · next h => simp [h]

/-! ## The emitted instance -/

/-- The instance of ntt-convolution, `m = 65521` and `w = 7669`, is accepted: `7669^4 = 65520`
modulo `65521`. -/
theorem instance_accepts : Accepts M W := by decide +kernel

def instanceFns : List (String × ArrayProgram) := [(fftName, fftProg M W)]

theorem kernel_instance : kernel? M W = some instanceFns :=
  (kernel?_eq_some_iff ..).2 ⟨instance_accepts, rfl⟩

/-- The emitted program passes `Ir.ArrayProgram.checked`, so the lowering theorems of
ntt-convolution (`NttConvolution.rust_eval`, `NttConvolution.wgsl_eval`,
`NttConvolution.wgsl_noConstArith`, from `Evidentc.Ir.ArrayProgram.toRust_eval` and
`toWgsl_eval`) apply to it. -/
theorem programs_checked : instanceFns.all (·.2.checked) = true := by decide +kernel

/-- The Rust AST of `fft8` returns the words of the direct transform, on eight words below
`65521`. -/
theorem fft8_rust_ntt {x : Nat → BitVec 32} (hx : ∀ j, j < 8 → (x j).toNat < M) :
    (rustOf fftName (fftProg M W)).eval ((List.range 8).map x) =
      some ((List.range 8).map fun k => BitVec.ofNat 32 (ntt M 8 W (fun j => (x j).toNat) k)) := by
  have hc : (fftProg M W).checked = true := by decide +kernel
  rw [rust_eval _ _ hc, fftProg_ntt (by decide) (by decide) instance_accepts.2.2 hx]

/-- The WGSL AST of `fft8` returns the words of the direct transform, on eight words below
`65521`. -/
theorem fft8_wgsl_ntt {x : Nat → BitVec 32} (hx : ∀ j, j < 8 → (x j).toNat < M) :
    (wgslOf fftName (fftProg M W)).eval ((List.range 8).map x) =
      some ((List.range 8).map fun k => BitVec.ofNat 32 (ntt M 8 W (fun j => (x j).toNat) k)) := by
  have hc : (fftProg M W).checked = true := by decide +kernel
  rw [wgsl_eval _ _ hc, fftProg_ntt (by decide) (by decide) instance_accepts.2.2 hx]

end Radix2Fft
