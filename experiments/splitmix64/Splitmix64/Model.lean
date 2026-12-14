import Evidentc.Ir.U64

/-!
# SplitMix64

SplitMix64 is the fixed-increment version of the generator of Java 8's `SplittableRandom`
(Steele, Lea and Flood, "Fast splittable pseudorandom number generators", OOPSLA 2014). Its
state is one 64-bit word. In the reference C code by Sebastiano Vigna
(<https://prng.di.unimi.it/splitmix.c>, public domain), on `uint64_t`:

```
uint64_t next() {
	uint64_t z = (x += 0x9e3779b97f4a7c15);
	z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9;
	z = (z ^ (z >> 27)) * 0x94d049bb133111eb;
	return z ^ (z >> 31);
}
```

`next` is the reference, written as above with `BitVec 64` (whose `+` and `*` are modulo
`2^64`): it returns the next state and the output.

## The program

The IR has no 64-bit type (see `Evidentc.Ir.U64` for why). `nextProgram` keeps each 64-bit
value in two `u32` variables, `<name>_hi` and `<name>_lo`, and computes with the pair
expressions of `Evidentc.Ir.U64`: the sum with its carry, the shifts by 30, 27 and 31 (below
32, so the two halves exchange bits), the xors, and the two products by constants, each from
products of 16-bit halves. Its parameters are the halves of the state, and its results the
halves of the next state and of the output. `nextProgram_eval` proves that it returns the
reference on every state, from the theorems of `Evidentc.Ir.U64` (`Pair.eval_add`,
`Pair.eval_mul`, ...) and not by `bv_decide`, so no proof trusts the compiler
(`Lean.ofReduceBool`).
-/

namespace Splitmix64

open Evidentc Evidentc.Ir Evidentc.Ir.U64

/-! ## Reference -/

/-- The increment of the state, `0x9e3779b97f4a7c15`. -/
def gamma : BitVec 64 := 0x9e3779b97f4a7c15

/-- The first multiplier of the output mix. -/
def m1 : BitVec 64 := 0xbf58476d1ce4e5b9

/-- The second multiplier of the output mix. -/
def m2 : BitVec 64 := 0x94d049bb133111eb

/-- The output function of the reference C code, applied to the incremented state. -/
def mix (z : BitVec 64) : BitVec 64 :=
  let z := (z ^^^ (z >>> 30)) * m1
  let z := (z ^^^ (z >>> 27)) * m2
  z ^^^ (z >>> 31)

/-- One call of `next()` of the reference C code on the state `x`: the next state, and the
output. -/
def next (x : BitVec 64) : BitVec 64 × BitVec 64 :=
  let x := x + gamma
  (x, mix x)

/-- The outputs of `n` calls from the state `x`. -/
def outputs : Nat → BitVec 64 → List (BitVec 64)
  | 0, _ => []
  | n + 1, x => (next x).2 :: outputs n (next x).1

/-- Known values, by evaluation in the kernel: the first five outputs from the state
`1234567`, the first three from the state `0`, and the first two from the state
`2^64 - 1`, where the first increment wraps. The values are those of `check_vectors.py`, a
Python implementation written from the C code. -/
theorem reference_vectors :
    outputs 5 1234567 =
        [6457827717110365317, 3203168211198807973, 9817491932198370423,
          4593380528125082431, 16408922859458223821] ∧
      outputs 3 0 = [0xe220a8397b1dcdaf, 0x6e789e6aa1b965f4, 0x06c45d188009454f] ∧
      outputs 2 0xffffffffffffffff = [0xe4d971771b652c20, 0xe99ff867dbf682c9] := by
  decide

/-! ## The program over `u32` words -/

/-- The words of a state and an output: the halves of each, upper first. -/
def words (r : BitVec 64 × BitVec 64) : List (BitVec 32) :=
  [U64.hi r.1, U64.lo r.1, U64.hi r.2, U64.lo r.2]

/-- `next` as a program over `u32` words: `x = s + gamma`, `a = x ^ (x >> 30)`,
`b = a * m1`, `c = b ^ (b >> 27)`, `d = c * m2`, and the results `x` and `d ^ (d >> 31)`,
each 64-bit value as two `u32` variables. -/
def nextProgram : ArrayProgram where
  params := ["s_hi", "s_lo"]
  body :=
    Pair.decl "x" ((Pair.var "s").add (Pair.lit gamma)) ++
    (Pair.decl "a" ((Pair.var "x").xor ((Pair.var "x").shr 30)) ++
    (Pair.decl "b" ((Pair.var "a").mul (Pair.lit m1)) ++
    (Pair.decl "c" ((Pair.var "b").xor ((Pair.var "b").shr 27)) ++
    Pair.decl "d" ((Pair.var "c").mul (Pair.lit m2)))))
  results :=
    let z := (Pair.var "d").xor ((Pair.var "d").shr 31)
    [(Pair.var "x").hi, (Pair.var "x").lo, z.hi, z.lo]

theorem nextProgram_checked : nextProgram.checked = true := by decide

/-! ## Equivalence -/

/-- The program returns the halves of the next state and of the output, on the halves of
every state. -/
theorem nextProgram_eval (s : BitVec 64) :
    nextProgram.eval [U64.hi s, U64.lo s] = some (words (next s)) := by
  have hp : nextProgram.params.Nodup ∧ [U64.hi s, U64.lo s].length = nextProgram.params.length :=
    ⟨by decide, rfl⟩
  rw [ArrayProgram.eval, if_pos hp]
  simp only [nextProgram]
  generalize hx : s + gamma = x
  -- The value of each declared pair, in the environment after the declarations before it.
  have hs : (Pair.var "s").eval (paramEnv ["s_hi", "s_lo"] [U64.hi s, U64.lo s]) = some s := by
    rw [Pair.eval_var (mh := false) (ml := false) rfl rfl, hi_append_lo]
  have ex : ((Pair.var "s").add (Pair.lit gamma)).eval
      (paramEnv ["s_hi", "s_lo"] [U64.hi s, U64.lo s]) = some x := by
    rw [Pair.eval_add, hs, Pair.eval_lit, ← hx]; rfl
  rw [execStmts_append, execStmts_pairDecl ex (by decide), Option.bind_some]
  generalize paramEnv ["s_hi", "s_lo"] [U64.hi s, U64.lo s] = e0
  -- a = x ^ (x >> 30)
  generalize e1 : ("x" ++ "_lo", true, U64.lo x) :: ("x" ++ "_hi", true, U64.hi x) :: e0 = env1
  have vx : (Pair.var "x").eval env1 = some x := by
    rw [← e1, Pair.eval_var (mh := true) (ml := true) rfl rfl, hi_append_lo]
  have ea : ((Pair.var "x").xor ((Pair.var "x").shr 30)).eval env1 = some (x ^^^ x >>> 30) := by
    rw [Pair.eval_xor, vx, Pair.eval_shr vx (by decide)]; rfl
  rw [execStmts_append, execStmts_pairDecl ea (by decide), Option.bind_some]
  generalize ha : x ^^^ x >>> 30 = a
  -- b = a * m1
  generalize e2 : ("a" ++ "_lo", true, U64.lo a) :: ("a" ++ "_hi", true, U64.hi a) :: env1 = env2
  have va : (Pair.var "a").eval env2 = some a := by
    rw [← e2, Pair.eval_var (mh := true) (ml := true) rfl rfl, hi_append_lo]
  have eb : ((Pair.var "a").mul (Pair.lit m1)).eval env2 = some (a * m1) := by
    rw [Pair.eval_mul, va, Pair.eval_lit]; rfl
  rw [execStmts_append, execStmts_pairDecl eb (by decide), Option.bind_some]
  generalize hb : a * m1 = b
  -- c = b ^ (b >> 27)
  generalize e3 : ("b" ++ "_lo", true, U64.lo b) :: ("b" ++ "_hi", true, U64.hi b) :: env2 = env3
  have vb : (Pair.var "b").eval env3 = some b := by
    rw [← e3, Pair.eval_var (mh := true) (ml := true) rfl rfl, hi_append_lo]
  have ec : ((Pair.var "b").xor ((Pair.var "b").shr 27)).eval env3 = some (b ^^^ b >>> 27) := by
    rw [Pair.eval_xor, vb, Pair.eval_shr vb (by decide)]; rfl
  rw [execStmts_append, execStmts_pairDecl ec (by decide), Option.bind_some]
  generalize hc : b ^^^ b >>> 27 = c
  -- d = c * m2
  generalize e4 : ("c" ++ "_lo", true, U64.lo c) :: ("c" ++ "_hi", true, U64.hi c) :: env3 = env4
  have vc : (Pair.var "c").eval env4 = some c := by
    rw [← e4, Pair.eval_var (mh := true) (ml := true) rfl rfl, hi_append_lo]
  have ed : ((Pair.var "c").mul (Pair.lit m2)).eval env4 = some (c * m2) := by
    rw [Pair.eval_mul, vc, Pair.eval_lit]; rfl
  rw [execStmts_pairDecl ed (by decide), Option.bind_eq_bind, Option.bind_some]
  generalize hd : c * m2 = d
  -- The results: the halves of x and of d ^ (d >> 31).
  generalize e5 : ("d" ++ "_lo", true, U64.lo d) :: ("d" ++ "_hi", true, U64.hi d) :: env4 = env5
  have vd : (Pair.var "d").eval env5 = some d := by
    rw [← e5, Pair.eval_var (mh := true) (ml := true) rfl rfl, hi_append_lo]
  have vx5 : (Pair.var "x").eval env5 = some x := by
    rw [← e5, ← e4, ← e3, ← e2, ← e1, Pair.eval_var (mh := true) (ml := true) rfl rfl,
      hi_append_lo]
  have ez : ((Pair.var "d").xor ((Pair.var "d").shr 31)).eval env5 = some (d ^^^ d >>> 31) := by
    rw [Pair.eval_xor, vd, Pair.eval_shr vd (by decide)]; rfl
  simp only [List.mapM_cons, List.mapM_nil, Pair.eval_hi vx5, Pair.eval_lo vx5, Pair.eval_hi ez,
    Pair.eval_lo ez, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  subst hd hc hb ha hx
  rfl

end Splitmix64
