import Evidentc.Ir

/-!
# One try of a uniform integer below a bound

`arc4random_uniform(upper_bound)` of OpenBSD (`lib/libc/crypt/arc4random_uniform.c`) returns
an integer that is uniform in `[0, upper_bound)` when its candidates are uniform `u32`
values. It rejects the candidates below `2^32 mod upper_bound`, so that the accepted ones
cover each residue modulo `upper_bound` equally often, and reduces the first accepted one
with `%`. On `uint32_t`:

```
if (upper_bound < 2)
        return 0;
/* 2**32 % x == (2**32 - x) % x */
min = -upper_bound % upper_bound;
for (;;) {
        r = arc4random();
        if (r >= min)
                break;
}
return r % upper_bound;
```

This model is one iteration of that loop for a given candidate `r`, without the loop: the
kernel takes a candidate and the bound and returns two words, the value and whether the
candidate is accepted. The caller draws candidates from its own generator until one is
accepted, so the generated code has no loop (see the README of this experiment for why
loops are not in the IR).

`tryWords` is the reference, written as the C code above with `BitVec 32`. `tryProgram` is a
program of the straight-line IR (`Evidentc.Ir.ArrayProgram`) with the comparison, `select`
and `%` of the IR: the guard `if bound == 0 then 1 else bound` makes the divisor non-zero,
and a bound of `0` or `1` gives the value `0`, accepted, as the C code returns `0` for both
without drawing. `tryProgram_eval` proves that the program returns the reference on every
candidate and bound. `accept_iff` and `value_toNat` restate the reference on natural
numbers, and `count_accepted` proves the property the rejection is for: among the accepted
candidates, every residue below the bound occurs exactly `2^32 / bound` times. No proof uses
`bv_decide`, so none trusts the compiler (`Lean.ofReduceBool`).
-/

namespace BoundedU32

open Evidentc

/-! ## Reference -/

/-- The two words of one try with the candidate `r` and the bound `upperBound`, from the C
code: the value `r % upper_bound` and `1` if the loop stops at `r` (`r >= min`), or the value
`0` and `1` if `upper_bound < 2`. When the second word is `0`, the C code draws again and the
first word is not used. -/
def tryWords (r upperBound : BitVec 32) : List (BitVec 32) :=
  if upperBound < 2 then [0, 1]
  else
    let min := -upperBound % upperBound
    [r % upperBound, if r ≥ min then 1 else 0]

/-- Known values, by evaluation in the kernel: a bound of 0 and of 1; the bound 3, where
`min = 2^32 mod 3 = 1`, so the candidate 0 is rejected and 1 accepted; and the bound
`2^31 + 1`, where `min = 2^31 - 1`, so about half of the candidates are rejected. -/
theorem reference_vectors :
    tryWords 12345 0 = [0, 1] ∧ tryWords 12345 1 = [0, 1] ∧
      tryWords 0 3 = [0, 0] ∧ tryWords 1 3 = [1, 1] ∧ tryWords 0xFFFFFFFF 3 = [0, 1] ∧
      tryWords 0x7FFFFFFE 0x80000001 = [0x7FFFFFFE, 0] ∧
      tryWords 0x7FFFFFFF 0x80000001 = [0x7FFFFFFF, 1] ∧
      tryWords 0xFFFFFFFF 0x80000001 = [0x7FFFFFFE, 1] := by
  decide

/-! ## The straight-line program -/

open Ir in
/-- `if bound == 0 then 1 else bound`: the divisor, non-zero by `Ir.Expr.nonZero`. -/
def divisor : Expr := .select .eq (.var "bound") (.lit 0) (.lit 1) (.var "bound")

open Ir in
/-- One try: the candidate `r` and the bound `bound` as parameters, and the two words of
`tryWords` as results. `(bound ^ 0xFFFFFFFF) + 1` is `-bound` (two's complement), and
`select .lt r t 0 1` is `0` if `r < t` and `1` otherwise. -/
def tryProgram : ArrayProgram where
  params := ["r", "bound"]
  body := []
  results := [
    .rem (.var "r") divisor,
    .select .lt (.var "r") (.rem (.add (.xor (.var "bound") (.lit 0xFFFFFFFF)) (.lit 1)) divisor)
      (.lit 0) (.lit 1)]

theorem tryProgram_checked : tryProgram.checked = true := by decide

/-! ## Equivalence -/

/-- `-x`, as the program writes it: `(x ^ 0xFFFFFFFF) + 1`. -/
theorem xor_add_eq_neg (x : BitVec 32) : (x ^^^ 0xFFFFFFFF) + 1 = -x := by
  rw [BitVec.neg_eq_not_add]
  have h : (0xFFFFFFFF : BitVec 32) = BitVec.allOnes 32 := by decide
  rw [h, BitVec.xor_allOnes]
  rfl

/-- The program returns the two words of the reference on every candidate and bound. -/
theorem tryProgram_eval (r bound : BitVec 32) :
    tryProgram.eval [r, bound] = some (tryWords r bound) := by
  have hp : tryProgram.params.Nodup ∧ [r, bound].length = tryProgram.params.length :=
    ⟨by decide, rfl⟩
  rw [Ir.ArrayProgram.eval, if_pos hp]
  by_cases h0 : bound = 0
  · subst h0
    rw [tryWords, if_pos (by decide)]
    simp [tryProgram, divisor, Ir.paramEnv, Ir.execStmts, Ir.Expr.eval, Ir.Env.lookup,
      Ir.CmpOp.apply, BitVec.ult_eq_decide]
  · by_cases h1 : bound = 1
    · subst h1
      rw [tryWords, if_pos (by decide)]
      simp [tryProgram, divisor, Ir.paramEnv, Ir.execStmts, Ir.Expr.eval, Ir.Env.lookup,
        Ir.CmpOp.apply, BitVec.ult_eq_decide]
    · have h2 : ¬ bound < 2 := by bv_omega
      rw [tryWords, if_neg h2]
      have hb : (bound == 0) = false := by simpa using h0
      simp only [tryProgram, divisor, Ir.paramEnv, Ir.execStmts, Ir.Expr.eval, Ir.Env.lookup,
        Ir.CmpOp.apply, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
        List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.some_bind, Option.pure_def,
        Option.map_some', hb, Bool.false_eq_true, if_false, if_true, xor_add_eq_neg,
        BitVec.ult_eq_decide_lt, String.reduceEq, ite_true, ite_false]
      by_cases hr : r < -bound % bound
      · simp [hr, BitVec.not_le.mpr hr]
      · simp [hr, BitVec.not_lt.mp hr]

/-! ## The reference on natural numbers -/

/-- `-u % u` on `u32` is `2^32 mod u` for `u ≥ 2`, as the comment of the C code says. -/
theorem min_toNat (u : BitVec 32) (h : ¬ u < 2) : (-u % u).toNat = 2 ^ 32 % u.toNat := by
  have hu2 : 2 ≤ u.toNat := by bv_omega
  have hu : u.toNat < 2 ^ 32 := u.isLt
  rw [BitVec.toNat_umod, BitVec.toNat_neg, Nat.mod_eq_of_lt (show 2 ^ 32 - u.toNat < 2 ^ 32 by omega)]
  have : 2 ^ 32 = (2 ^ 32 - u.toNat) + u.toNat := by omega
  conv => rhs; rw [this, Nat.add_mod_right]

/-- For a bound of at least 2, a candidate is accepted exactly when it is at least
`2^32 mod bound`. -/
theorem accept_iff (r u : BitVec 32) (h : ¬ u < 2) :
    (tryWords r u)[1]? = some 1 ↔ 2 ^ 32 % u.toNat ≤ r.toNat := by
  rw [← min_toNat u h, tryWords, if_neg h]
  show [r % u, if r ≥ -u % u then 1 else 0][1]? = some 1 ↔ _
  by_cases hr : r ≥ -u % u
  · rw [if_pos hr]
    exact ⟨fun _ => BitVec.le_def.mp hr, fun _ => rfl⟩
  · rw [if_neg hr]
    refine ⟨fun e => ?_, fun e => absurd (BitVec.le_def.mpr e) hr⟩
    simp at e

/-- For a bound of at least 2, the value is the candidate modulo the bound. -/
theorem value_toNat (r u : BitVec 32) (h : ¬ u < 2) :
    ((tryWords r u)[0]?).map BitVec.toNat = some (r.toNat % u.toNat) := by
  rw [tryWords, if_neg h]
  rfl

/-! ## Uniformity of the accepted candidates -/

/-- `s` consecutive natural numbers hold each residue below `s` once. -/
theorem countP_range'_mod_block (s v : Nat) (hv : v < s) :
    ∀ a, (List.range' a s).countP (fun r => r % s == v) = 1 := by
  have base : (List.range' 0 s).countP (fun r => r % s == v) = 1 := by
    have e : List.range' 0 s = List.range' 0 v ++ List.range' (0 + v) (s - v) := by
      rw [List.range'_append_1, Nat.add_sub_cancel' (Nat.le_of_lt hv)]
    obtain ⟨k, hk⟩ : ∃ k, s - v = k + 1 := ⟨s - v - 1, by omega⟩
    rw [e, hk, List.range'_succ, List.countP_append, List.countP_cons]
    have h1 : (List.range' 0 v).countP (fun r => r % s == v) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      simp only [List.mem_range'_1] at hx
      simp only [Nat.mod_eq_of_lt (show x < s by omega), beq_iff_eq]
      omega
    have h2 : (List.range' (0 + v + 1) k).countP (fun r => r % s == v) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      simp only [List.mem_range'_1] at hx
      simp only [Nat.mod_eq_of_lt (show x < s by omega), beq_iff_eq]
      omega
    rw [h1, h2]
    simp [Nat.mod_eq_of_lt hv]
  intro a
  induction a with
  | zero => exact base
  | succ a ih =>
    have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le v) hv
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    rw [List.range'_succ] at ih
    have hsplit : List.range' (a + 1) (k + 1) = List.range' (a + 1) k ++ [a + 1 + k] :=
      List.range'_1_concat
    rw [hsplit, List.countP_append]
    rw [List.countP_cons] at ih
    have hm : (a + 1 + k) % (k + 1) = a % (k + 1) := by
      rw [show a + 1 + k = a + (k + 1) by omega, Nat.add_mod_right]
    simp only [List.countP_singleton, hm]
    omega

/-- In `s * q` consecutive natural numbers from `a`, each residue below `s` occurs `q`
times. -/
theorem countP_range'_mod (s v : Nat) (hv : v < s) (a : Nat) :
    ∀ q, (List.range' a (s * q)).countP (fun r => r % s == v) = q
  | 0 => by simp
  | q + 1 => by
    rw [Nat.mul_succ, ← List.range'_append_1, List.countP_append,
      countP_range'_mod s v hv a q, countP_range'_mod_block s v hv]

/-- The candidates a bound `u ≥ 1` accepts, `2^32 mod u` to `2^32 - 1` (`accept_iff`), hold
each residue `v < u` exactly `2^32 / u` times. So when the candidate is uniform on `u32` and
accepted, its residue, the value, is uniform below `u`; the C code draws until a candidate
is accepted. -/
theorem count_accepted (u v : Nat) (hv : v < u) :
    (List.range' (2 ^ 32 % u) (2 ^ 32 - 2 ^ 32 % u)).countP (fun r => r % u == v) =
      2 ^ 32 / u := by
  have h : 2 ^ 32 - 2 ^ 32 % u = u * (2 ^ 32 / u) := by
    have := Nat.div_add_mod (2 ^ 32) u
    omega
  rw [h, countP_range'_mod u v hv]

end BoundedU32
