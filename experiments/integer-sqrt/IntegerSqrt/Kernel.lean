import IntegerSqrt.Program
import IntegerSqrt.Gain
import Evidentc.Ir.IndexedLower

/-!
# The composite kernel: the variance of a 7×7 window, then a clamped gain

`gainProgram` is an indexed program of the evidentc IR over one array of 51 words: words `0` to
`48` are the samples of a 7×7 window (bytes, each held in a `u32`), word `49` is the gain factor
`g`, and word `50` receives the result. It computes

```
s = Σ x_j;  q = Σ x_j²                      (a loop over the 49 samples)
m = 49 · q - s²                             (the variance times 49², by a wrapping subtraction)
n = g · g · (m / 2401 + 29) / 7424          (g² · (v + k) / (k · d²), with k = 29 and d = 16)
r = isqrt n                                 (the 16 iterations of IntegerSqrt.isqrtBody)
state[50] = min(r, 8)
```

`gainProgram_run`: on every array of 51 words whose 49 samples are at most `255` and whose gain
factor is at most `256`, the program stores `IntegerSqrt.windowGain` of the samples and the
factor, and changes no other word. On that range no `u32` operation wraps (the proof goes
through the natural numbers of `window_range`; the subtraction `49 · q - s²`, written
`49 · q + (!(s²) + 1)`, does not borrow by the Cauchy–Schwarz inequality), every division is by
a non-zero literal, and every index is below 51 (the check of the lowering,
`gainProgram_checked`). Outside the range the operations wrap and the result is not specified
(`IntegerSqrt.Controls` has an input on which it differs from the model).
-/

namespace IntegerSqrt

open Evidentc Evidentc.Ir

/-- The body of the loop over the samples. -/
def accBody : List IStmt := [
  .load "x" (.var "i"),
  .stmt (.assign "s" (.add (.var "s") (.var "x"))),
  .stmt (.assign "q" (.add (.var "q") (.mul (.var "x") (.var "x"))))]

/-- The statements after the loop over the samples, before the square root: `g`, the variance
times `49²`, and the radicand `n`. -/
def radicandStmts : List IStmt := [
  .load "g" (.lit 49),
  .stmt (.decl "m" (.add (.mul (.var "q") (.lit 49))
    (.add (.not (.mul (.var "s") (.var "s"))) (.lit 1)))),
  .stmt (.decl "n" (.div (.mul (.mul (.var "g") (.var "g"))
    (.add (.div (.var "m") (.lit 2401)) (.lit 29))) (.lit 7424)))]

/-- The kernel. -/
def gainProgram : IndexedProgram where
  len := 51
  body := [.stmt (.decl "s" (.lit 0)), .stmt (.decl "q" (.lit 0)), .loop "i" 49 accBody] ++
    radicandStmts ++ isqrtInit.map .stmt ++
    [.loop "_k" 16 (isqrtBody.map .stmt),
      .store (.lit 50) (.select .lt (.var "r") (.lit 8) (.var "r") (.lit 8))]

def stateName : String := "state"

theorem gainProgram_checked : gainProgram.stateChecked stateName = true := by
  decide +kernel

/-! ## Scalar statements inside an indexed program -/

/-- Scalar statements run in an indexed program as they run on their own; the array is
untouched. -/
theorem execIStmts_stmts (o : Oob) (a : List (BitVec 32)) :
    ∀ (ss : List Stmt) (env : Env),
      execIStmts o (env, a) (ss.map .stmt) = (execStmts env ss).map (·, a)
  | [], _ => rfl
  | s :: ss, env => by
    simp only [List.map_cons, execIStmts, IStmt.exec, execStmts, Option.bind_eq_bind]
    cases s.exec env with
    | none => rfl
    | some env' => exact execIStmts_stmts o a ss env'

/-- One iteration of an indexed loop of scalar statements. -/
theorem iLoopIter_stmts (o : Oob) (i : String) (ss : List Stmt) (k : Nat) (env : Env)
    (a : List (BitVec 32)) :
    iLoopIter o i (ss.map .stmt) k (env, a) = (loopIter i ss k env).map (·, a) := by
  simp only [iLoopIter, loopIter, execIStmts_stmts]
  cases execStmts ((i, false, BitVec.ofNat 32 k) :: env) ss <;> rfl

/-- The 16 iterations of the square root, inside the indexed program. -/
theorem isqrt_iloop (o : Oob) (E : Env) (mu : Bool) (n : BitVec 32) (a : List (BitVec 32))
    (hE : E.lookup "n" = some (mu, n)) :
    ∀ m, forRange (iLoopIter o "_k" (isqrtBody.map .stmt)) m
        (("bit", true, 32768) :: ("r", true, 0) :: E, a) =
      some (("bit", true, (wordIter n m).1) :: ("r", true, (wordIter n m).2) :: E, a)
  | 0 => rfl
  | m + 1 => by
    rw [forRange_succ, isqrt_iloop o E mu n a hE m, Option.bind_some, iLoopIter_stmts,
      isqrt_iter E mu n _ _ hE m]
    rfl

/-! ## The sums of the window -/

/-- The wrapping sum of the first `k` words. -/
def wsum (a : List (BitVec 32)) : Nat → BitVec 32
  | 0 => 0
  | k + 1 => wsum a k + a.getD k 0

/-- The wrapping sum of the squares of the first `k` words. -/
def wsq (a : List (BitVec 32)) : Nat → BitVec 32
  | 0 => 0
  | k + 1 => wsq a k + a.getD k 0 * a.getD k 0

/-- The samples of an array, as numbers. -/
def samples (a : List (BitVec 32)) : Nat → Nat := fun j => (a.getD j 0).toNat

/-- One iteration of the loop over the samples. -/
theorem acc_iter (E : Env) (a : List (BitVec 32)) (k : Nat) (hk : k < a.length)
    (hn : a.length < 2 ^ 32) :
    iLoopIter Oob.trap "i" accBody k (("q", true, wsq a k) :: ("s", true, wsum a k) :: E, a) =
      some (("q", true, wsq a (k + 1)) :: ("s", true, wsum a (k + 1)) :: E, a) := by
  have e : (BitVec.ofNat 32 k).toNat = k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have l : Oob.trap.load a (BitVec.ofNat 32 k) = some (a.getD k 0) := by
    rw [Oob.load_eq _ (by rw [e]; exact hk)]
    simp [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  simp only [iLoopIter, accBody, execIStmts, IStmt.exec, Expr.eval, Env.lookup, if_true,
    Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, l]
  simp [Stmt.exec, Env.lookup, Env.set, Expr.eval, dropScope, wsum, wsq] <;> rfl

/-- The loop over the first `k` samples. -/
theorem acc_loop (E : Env) (a : List (BitVec 32)) (hn : a.length < 2 ^ 32) :
    ∀ k, k ≤ a.length → forRange (iLoopIter Oob.trap "i" accBody) k
        (("q", true, 0) :: ("s", true, 0) :: E, a) =
      some (("q", true, wsq a k) :: ("s", true, wsum a k) :: E, a)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [forRange_succ, acc_loop E a hn k (by omega), Option.bind_some, acc_iter E a k (by omega) hn]

/-- The sums of samples of at most `255` do not wrap: the words hold the sums. -/
theorem wsum_toNat (a : List (BitVec 32)) :
    ∀ k, k ≤ 49 → (∀ j, j < k → samples a j ≤ 255) →
      (wsum a k).toNat = sumTo (samples a) k ∧ (wsq a k).toNat = sumTo (sq (samples a)) k
  | 0, _, _ => ⟨rfl, rfl⟩
  | k + 1, hk, h => by
    obtain ⟨i1, i2⟩ := wsum_toNat a k (by omega) (fun j hj => h j (by omega))
    have b1 := sumTo_le (samples a) 255 k (fun j hj => h j (by omega))
    have b2 := sumTo_le (sq (samples a)) 65025 k
      (fun j hj => Nat.mul_le_mul (h j (by omega)) (h j (by omega)))
    have hx : samples a k ≤ 255 := h k (by omega)
    have hxx : samples a k * samples a k ≤ 65025 := Nat.mul_le_mul hx hx
    have hm : (a.getD k 0 * a.getD k 0).toNat = samples a k * samples a k := by
      rw [BitVec.toNat_mul]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hxx (by decide))
    simp only [wsum, wsq, sumTo, sq, BitVec.toNat_add, i1, i2, hm]
    simp only [samples, sq] at b1 b2 hx hxx ⊢
    omega

/-! ## From the sums to the radicand -/

/-- The radicand on words: `g · g · ((q · 49 - s · s) / 2401 + 29) / 7424`, with the wrapping
subtraction written `+ (!(s · s) + 1)`. -/
def radicandWord (s q g : BitVec 32) : BitVec 32 :=
  g * g * ((q * 49 + (~~~(s * s) + 1)) / 2401 + 29) / 7424

/-- On the range of `window_range`, the radicand does not wrap. -/
theorem radicandWord_toNat (s q g : BitVec 32) (hq : 49 * q.toNat < 2 ^ 32)
    (hs : s.toNat * s.toNat ≤ 49 * q.toNat) (hQ : q.toNat ≤ 3186225) (hg : g.toNat ≤ 256) :
    (radicandWord s q g).toNat =
      g.toNat * g.toNat * ((49 * q.toNat - s.toNat * s.toNat) / (49 * 49) + 29) / (29 * 16 * 16) := by
  unfold radicandWord
  have hss : (s * s).toNat = s.toNat * s.toNat := by
    rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  have hq49 : (q * 49).toNat = 49 * q.toNat := by
    rw [BitVec.toNat_mul]
    show q.toNat * 49 % 2 ^ 32 = 49 * q.toNat
    omega
  have hm : (q * 49 + (~~~(s * s) + 1)).toNat = 49 * q.toNat - s.toNat * s.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_not, hss, hq49]
    show (49 * q.toNat + (2 ^ 32 - 1 - s.toNat * s.toNat + 1) % 2 ^ 32) % 2 ^ 32 = _
    generalize s.toNat * s.toNat = y at hs
    omega
  have hv : ((q * 49 + (~~~(s * s) + 1)) / 2401).toNat =
      (49 * q.toNat - s.toNat * s.toNat) / (49 * 49) := by
    rw [BitVec.toNat_udiv, hm]
    rfl
  generalize (q * 49 + (~~~(s * s) + 1)) / 2401 = v at hv ⊢
  have hvb : v.toNat ≤ 65025 := by rw [hv]; omega
  generalize (49 * q.toNat - s.toNat * s.toNat) / (49 * 49) = V at hv hvb ⊢
  have hv29 : (v + 29).toNat = V + 29 := by
    rw [BitVec.toNat_add, hv]
    show (V + 29) % 2 ^ 32 = V + 29
    omega
  have hggb : g.toNat * g.toNat ≤ 256 * 256 := Nat.mul_le_mul hg hg
  have hgg : (g * g).toNat = g.toNat * g.toNat := by
    rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  have hpb : g.toNat * g.toNat * (V + 29) ≤ 256 * 256 * (65025 + 29) :=
    Nat.mul_le_mul hggb (by omega)
  have hp : (g * g * (v + 29)).toNat = g.toNat * g.toNat * (V + 29) := by
    rw [BitVec.toNat_mul, hgg, hv29]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hpb (by decide))
  rw [BitVec.toNat_udiv, hp]
  rfl

/-- The statements between the two loops. -/
theorem radicand_exec (E : Env) (a : List (BitVec 32)) (s q : BitVec 32) (h49 : 49 < a.length) :
    execIStmts Oob.trap (("q", true, q) :: ("s", true, s) :: E, a) radicandStmts =
      some (("n", true, radicandWord s q (a.getD 49 0)) ::
        ("m", true, q * 49 + (~~~(s * s) + 1)) :: ("g", false, a.getD 49 0) ::
        ("q", true, q) :: ("s", true, s) :: E, a) := by
  have l : Oob.trap.load a (BitVec.ofNat 32 49) = some (a.getD 49 0) := by
    rw [Oob.load_eq _ (by show 49 < a.length; exact h49)]
    show some a[49] = _
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h49]
  simp [radicandStmts, execIStmts, IStmt.exec, Stmt.exec, Expr.eval, Env.lookup, l, radicandWord]

/-- The clamp `if r < 8 { r } else { 8 }` of a word is the word of `min 8 r`. -/
theorem clamp_word (r : BitVec 32) :
    (if r.ult 8 then r else 8) = BitVec.ofNat 32 (min 8 r.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat]
  have := r.isLt
  show (if decide (r.toNat < 8) = true then r else 8).toNat = _
  by_cases h : r.toNat < 8
  · rw [if_pos (by simpa using h)]; omega
  · rw [if_neg (by simpa using h)]
    show 8 = _
    omega

/-- **The kernel stores the model's gain.** On every array of 51 words whose 49 samples are at
most `255` and whose gain factor (word 49) is at most `256`, the program replaces word 50 by
`windowGain` of the samples and the factor,
`min(8, ⌊g · √((v + 29) / 29) / 16⌋)` with `v` the variance of the samples rounded down, and
changes nothing else. -/
theorem gainProgram_run (a : List (BitVec 32)) (hlen : a.length = 51)
    (hx : ∀ j, j < 49 → samples a j ≤ 255) (hg : samples a 49 ≤ 256) :
    gainProgram.run a =
      some (a.set 50 (BitVec.ofNat 32 (windowGain (samples a) (samples a 49)))) := by
  obtain ⟨r1, r2, r3, r4, -, -⟩ := window_range (samples a) (samples a 49) hx hg
  obtain ⟨t1, t2⟩ := wsum_toNat a 49 (Nat.le_refl 49) hx
  have hrad := radicandWord_toNat (wsum a 49) (wsq a 49) (a.getD 49 0) (by rw [t2]; exact r3)
    (by rw [t1, t2]; exact r4) (by rw [t2]; exact r2) hg
  rw [t1, t2] at hrad
  have hroot : (wordIter (radicandWord (wsum a 49) (wsq a 49) (a.getD 49 0)) 16).2.toNat =
      gainRoot 29 16 (samples a 49) (variance (samples a) 49) := by
    rw [wordIter_toNat, hrad]
    rfl
  have hst : ∀ v, Oob.trap.store a (50 : BitVec 32) v = some (a.set 50 v) := by
    intro v
    rw [Oob.store_eq _ (by show 50 < a.length; omega)]
    rfl
  simp only [IndexedProgram.run, IndexedProgram.runWith, if_pos (show a.length = gainProgram.len from hlen)]
  simp only [gainProgram, List.cons_append, List.nil_append, List.append_assoc, isqrtInit,
    List.map_cons, List.map_nil, execIStmts, IStmt.exec_loop, Option.bind_eq_bind]
  simp only [IStmt.exec, Stmt.exec, Expr.eval, Option.map_some, Option.bind_some, Option.pure_def,
    Option.bind_eq_bind]
  rw [acc_loop [] a (by omega) 49 (by omega), Option.bind_some,
    execIStmts_append, radicand_exec [] a _ _ (by omega)]
  simp only [Option.bind_some, execIStmts, IStmt.exec_loop, Option.bind_eq_bind]
  simp only [IStmt.exec, Stmt.exec, Expr.eval, Option.map_some, Option.bind_some, Option.pure_def,
    Option.bind_eq_bind]
  rw [isqrt_iloop Oob.trap _ true (radicandWord (wsum a 49) (wsq a 49) (a.getD 49 0)) a
    (by simp only [Env.lookup, if_true]) 16]
  simp only [Option.bind_some, Env.lookup, Option.map_some, CmpOp.apply,
    show ("bit" = "r") = False by decide, if_false, if_true, clamp_word, hroot, hst]
  -- `clamp_word` may not fire under `simp` when the `if` carries another `Decidable` instance.
  first
    | rfl
    | (rw [clamp_word, hroot] <;> rfl)
    | (rw [clamp_word] <;> rfl)
    | (congr 2; refine (clamp_word _).trans ?_; rw [hroot] <;> rfl)

/-! ## Rust and WGSL -/

def gainFnName : String := "window_gain"

def gainRust : Rust.IndexedFnDef := gainProgram.toRust gainFnName stateName
def gainWgsl : Wgsl.IndexedFnDef := gainProgram.toWgsl gainFnName stateName

theorem gainProgram_toRust? : gainProgram.toRust? gainFnName stateName = .ok gainRust := by
  unfold Ir.IndexedProgram.toRust?; rw [if_pos gainProgram_checked]; rfl

theorem gainProgram_toWgsl? : gainProgram.toWgsl? gainFnName stateName = .ok gainWgsl := by
  unfold Ir.IndexedProgram.toWgsl?; rw [if_pos gainProgram_checked]; rfl

/-- The Rust AST, called on an array in the range of `gainProgram_run`, stores the model's gain
in word 50 and changes nothing else. Rust panics on an index out of range, which its semantics
gives no value, so no index is out of range. -/
theorem gainRust_run (a : List (BitVec 32)) (hlen : a.length = 51)
    (hx : ∀ j, j < 49 → samples a j ≤ 255) (hg : samples a 49 ≤ 256) :
    gainRust.run a =
      some (a.set 50 (BitVec.ofNat 32 (windowGain (samples a) (samples a 49)))) := by
  rw [gainProgram.toRust?_run gainFnName stateName gainRust gainProgram_toRust?,
    gainProgram_run a hlen hx hg]

/-- The same for the WGSL AST, for every outcome `o` of an out-of-bounds access that the
semantics is given: no access is out of range. -/
theorem gainWgsl_run (o : Oob) (a : List (BitVec 32)) (hlen : a.length = 51)
    (hx : ∀ j, j < 49 → samples a j ≤ 255) (hg : samples a 49 ≤ 256) :
    gainWgsl.run o a =
      some (a.set 50 (BitVec.ofNat 32 (windowGain (samples a) (samples a 49)))) := by
  rw [gainProgram.toWgsl?_run gainFnName stateName gainWgsl gainProgram_toWgsl? o,
    gainProgram_run a hlen hx hg]

/-- No `+` or `*` of the WGSL AST is a const-expression. -/
theorem gainWgsl_noConstArith : gainWgsl.noConstArith = true :=
  gainProgram.toWgsl?_noConstArith gainFnName stateName gainWgsl gainProgram_toWgsl?

end IntegerSqrt
