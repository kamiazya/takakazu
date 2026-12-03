import Evidentc.Target.Binary32

/-!
# The exact sum of binary32 values and its accumulator

The sum of a list of binary32 values, as one function of the multiset of inputs: the exact
sum of the finite inputs, rounded once to binary32 with round-to-nearest-even
(`Evidentc.Binary32.ofRat`), with a fixed policy for NaN, infinities and the sign of a zero
result (`reproSum`).

Every finite binary32 value is an integer multiple of `2^-149` (`Evidentc.Binary32.units`),
so the exact sum of finitely many of them is an integer number of these units (`exactUnits`).
The accumulator `Acc` holds that integer and five flags. Adding two accumulators is
associative and commutative with an identity (`Acc.add_assoc`, `Acc.add_comm`,
`Acc.zero_add`), so the accumulator of a list does not depend on the order of the inputs
(`Acc.ofList_perm`), and reducing any partition of the inputs along any binary tree, each
leaf a chunk accumulated on its own, gives the accumulator of the whole list
(`Tree.reduce_perm`). Rounding it once gives `reproSum` (`Acc.round_ofList`).

## Policy

* a NaN among the inputs, or both `+∞` and `-∞`: the quiet NaN `0x7FC00000`;
* otherwise an infinity among the inputs: that infinity;
* otherwise the exact sum `S` of the inputs (in units of `2^-149`): for `S ≠ 0` the binary32
  value nearest to `S` (ties to even), `±∞` when `|S|` rounds to `2^128` or more; for
  `S = 0`, `-0` when there is at least one input and every input is `-0`, else `+0`
  (the empty sum is `+0`).

The zero sign is chosen to be the one that a sequential sum in round-to-nearest-even gives in
every order: a sum of `-0` and `-0` is `-0`, every other exact zero sum is `+0`, and a nonzero
partial sum never rounds to zero, so the sequential sum of finite values is `-0` exactly when
every input is `-0`. That argument is not proven here for more than two inputs; for two inputs
the policy is IEEE 754 addition as modelled by `Evidentc.Binary32.add` (`reproSum_pair`).

This module depends on Lean core and the shared evidentc library only.
-/

namespace ExactSum

open Evidentc Evidentc.Binary32

/-- `+∞`. -/
def isPosInf (x : BitVec 32) : Bool := isInf x && !signBit x

/-- `-∞`. -/
def isNegInf (x : BitVec 32) : Bool := isInf x && signBit x

/-- `-0`: the sign bit is set and the magnitude is zero (`isNegZero_iff`). -/
def isNegZero (x : BitVec 32) : Bool := signBit x && units x == 0

/-- The value of an input in units of `2^-149`, `0` for a NaN or an infinity (whose effect
the flags of `Acc` carry). -/
def value (x : BitVec 32) : Int := if isFinite x then signedUnits x else 0

/-- The exact sum of the finite inputs, in units of `2^-149`. -/
def exactUnits (xs : List (BitVec 32)) : Int := (xs.map value).sum

/-- The policy: the sum of `xs` as a function of the multiset of inputs (see the module
documentation). -/
def reproSum (xs : List (BitVec 32)) : BitVec 32 :=
  if xs.any isNaN || (xs.any isPosInf && xs.any isNegInf) then nan
  else if xs.any isPosInf then inf false
  else if xs.any isNegInf then inf true
  else if exactUnits xs = 0 then zero (!xs.isEmpty && xs.all isNegZero)
  else ofRat (decide (exactUnits xs < 0)) (exactUnits xs).natAbs 1

/-- The accumulator: the exact sum of the finite inputs in units of `2^-149`, and whether
some input is a NaN, `+∞`, `-∞`, whether there is an input, and whether some input is not
`-0`. -/
structure Acc where
  sum : Int
  hasNaN : Bool
  posInf : Bool
  negInf : Bool
  seen : Bool
  nonNegZero : Bool
deriving DecidableEq, Repr

namespace Acc

/-- The accumulator of no input. -/
def zero : Acc := ⟨0, false, false, false, false, false⟩

/-- The accumulator of the inputs of `a` and of `b`: the sums added, the flags or-ed. -/
def add (a b : Acc) : Acc :=
  ⟨a.sum + b.sum, a.hasNaN || b.hasNaN, a.posInf || b.posInf, a.negInf || b.negInf, a.seen || b.seen,
    a.nonNegZero || b.nonNegZero⟩

/-- The accumulator of one input. -/
def single (x : BitVec 32) : Acc :=
  ⟨value x, isNaN x, isPosInf x, isNegInf x, true, !isNegZero x⟩

/-- The accumulator of a list, input by input. -/
def ofList (xs : List (BitVec 32)) : Acc := xs.foldr (fun x a => (single x).add a) zero

/-- The one rounding at the end (see the policy in the module documentation). -/
def round (a : Acc) : BitVec 32 :=
  if a.hasNaN || (a.posInf && a.negInf) then nan
  else if a.posInf then inf false
  else if a.negInf then inf true
  else if a.sum = 0 then Binary32.zero (a.seen && !a.nonNegZero)
  else ofRat (decide (a.sum < 0)) a.sum.natAbs 1

theorem add_assoc (a b c : Acc) : (a.add b).add c = a.add (b.add c) := by
  cases a; cases b; cases c; simp [add, Int.add_assoc, Bool.or_assoc]

theorem add_comm (a b : Acc) : a.add b = b.add a := by
  cases a; cases b; simp [add, Int.add_comm, Bool.or_comm]

theorem zero_add (a : Acc) : zero.add a = a := by
  cases a; simp [add, zero]

theorem add_zero (a : Acc) : a.add zero = a := by
  rw [add_comm, zero_add]

theorem add_left_comm (a b c : Acc) : a.add (b.add c) = b.add (a.add c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

@[simp] theorem ofList_nil : ofList [] = zero := rfl

@[simp] theorem ofList_cons (x : BitVec 32) (xs : List (BitVec 32)) :
    ofList (x :: xs) = (single x).add (ofList xs) := rfl

/-- Partition into two chunks: the accumulator of `xs ++ ys` is the sum of theirs. -/
theorem ofList_append (xs ys : List (BitVec 32)) :
    ofList (xs ++ ys) = (ofList xs).add (ofList ys) := by
  induction xs with
  | nil => simp [zero_add]
  | cons x xs ih => simp [ih, add_assoc]

/-- Permutation invariance: the accumulator does not depend on the order of the inputs. -/
theorem ofList_perm {xs ys : List (BitVec 32)} (h : xs.Perm ys) : ofList xs = ofList ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [add_left_comm]
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-- Partition into any number of chunks, accumulated on their own and added in order. -/
theorem ofList_flatten (chunks : List (List (BitVec 32))) :
    ofList chunks.flatten = (chunks.map ofList).foldr add zero := by
  induction chunks with
  | nil => rfl
  | cons c cs ih => simp [ofList_append, ih]

theorem sum_ofList (xs : List (BitVec 32)) : (ofList xs).sum = exactUnits xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [add, single, ih, exactUnits]

theorem hasNaN_ofList (xs : List (BitVec 32)) : (ofList xs).hasNaN = xs.any isNaN := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [add, single, ih]

theorem posInf_ofList (xs : List (BitVec 32)) : (ofList xs).posInf = xs.any isPosInf := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [add, single, ih]

theorem negInf_ofList (xs : List (BitVec 32)) : (ofList xs).negInf = xs.any isNegInf := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [add, single, ih]

theorem seen_ofList (xs : List (BitVec 32)) : (ofList xs).seen = !xs.isEmpty := by
  cases xs <;> simp [add, single, zero]

theorem nonNegZero_ofList (xs : List (BitVec 32)) :
    (ofList xs).nonNegZero = !xs.all isNegZero := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [add, single, ih]

/-- Final rounding: the accumulator of the inputs, rounded once, is the policy `reproSum`,
whose finite case is `Evidentc.Binary32.ofRat` (round-to-nearest-even) of the exact sum. -/
theorem round_ofList (xs : List (BitVec 32)) : (ofList xs).round = reproSum xs := by
  simp only [round, reproSum, sum_ofList, hasNaN_ofList, posInf_ofList, negInf_ofList, seen_ofList,
    nonNegZero_ofList, Bool.not_not]

end Acc

/-- A reduction tree: each leaf is a chunk of inputs accumulated on its own (by one thread, in
any order), and each node adds the accumulators of its two subtrees (a step of a workgroup or
grid reduction). -/
inductive Tree where
  | leaf (xs : List (BitVec 32))
  | node (l r : Tree)

namespace Tree

/-- The inputs of the leaves, left to right. -/
def inputs : Tree → List (BitVec 32)
  | leaf xs => xs
  | node l r => l.inputs ++ r.inputs

/-- The accumulator that the tree computes. -/
def reduce : Tree → Acc
  | leaf xs => Acc.ofList xs
  | node l r => (reduce l).add (reduce r)

theorem reduce_eq (t : Tree) : t.reduce = Acc.ofList t.inputs := by
  induction t with
  | leaf xs => rfl
  | node l r ihl ihr => simp [reduce, inputs, ihl, ihr, Acc.ofList_append]

/-- Partition and permutation invariance together: every reduction tree whose leaves hold a
permutation of `xs`, split into chunks in any way, computes the accumulator of `xs`, and so,
rounded once, `reproSum xs`. -/
theorem reduce_perm (t : Tree) (xs : List (BitVec 32)) (h : t.inputs.Perm xs) :
    t.reduce = Acc.ofList xs ∧ t.reduce.round = reproSum xs := by
  have e : t.reduce = Acc.ofList xs := (reduce_eq t).trans (Acc.ofList_perm h)
  exact ⟨e, e ▸ Acc.round_ofList xs⟩

end Tree

/-- `reproSum` depends only on the multiset of inputs. -/
theorem reproSum_perm {xs ys : List (BitVec 32)} (h : xs.Perm ys) : reproSum xs = reproSum ys := by
  rw [← Acc.round_ofList, ← Acc.round_ofList, Acc.ofList_perm h]

/-! ## The policy on two inputs is IEEE 754 addition -/

theorem expField_lt (x : BitVec 32) : expField x < 256 := Nat.mod_lt _ (by decide)

theorem fracField_lt (x : BitVec 32) : fracField x < 2 ^ 23 := Nat.mod_lt _ (by decide)

/-- The magnitude of a value is zero exactly when its exponent and fraction fields are. -/
theorem units_eq_zero_iff (x : BitVec 32) : units x = 0 ↔ expField x = 0 ∧ fracField x = 0 := by
  unfold units
  split
  · simp_all
  · constructor
    · intro h
      have : 0 < (2 ^ 23 + fracField x) * 2 ^ (expField x - 1) :=
        Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
      omega
    · intro h; omega

/-- `isNegZero x` holds exactly for the bit pattern `0x80000000`. -/
theorem isNegZero_iff (x : BitVec 32) : isNegZero x = true ↔ x = 0x80000000 := by
  simp only [isNegZero, Bool.and_eq_true, beq_iff_eq, units_eq_zero_iff, signBit,
    decide_eq_true_eq, expField, fracField]
  have hx := x.isLt
  constructor
  · rintro ⟨h1, h2, h3⟩
    apply BitVec.eq_of_toNat_eq
    show x.toNat = 2147483648
    omega
  · rintro rfl
    decide

/-- An infinity is `+∞` or `-∞` by its sign. -/
theorem eq_inf_of_isInf {x : BitVec 32} (h : isInf x = true) : x = inf (signBit x) := by
  simp only [isInf, Bool.and_eq_true, beq_iff_eq, expField, fracField] at h
  have hx := x.isLt
  apply BitVec.eq_of_toNat_eq
  cases hs : signBit x <;> simp only [signBit, decide_eq_true_eq, decide_eq_false_iff_not] at hs <;>
    simp only [inf, signed, infMag, BitVec.toNat_ofNat, ite_true, ite_false, Bool.false_eq_true] <;>
    omega

/-- A value that is neither a NaN nor an infinity is finite. -/
theorem isFinite_of {x : BitVec 32} (hn : isNaN x = false) (hi : isInf x = false) :
    isFinite x = true := by
  simp only [isNaN, isInf, isFinite] at *
  cases h : expField x == 255 <;> cases f : fracField x == 0 <;> simp_all

/-- An exact zero sum of two finite values is `-0` in IEEE 754 exactly when both are `-0`. -/
theorem negZero_pair {x y : BitVec 32} (h : signedUnits x + signedUnits y = 0) :
    (isNegZero x && isNegZero y) = (signBit x && signBit y) := by
  cases sx : signBit x <;> cases sy : signBit y <;>
    simp only [signedUnits, isNegZero, sx, sy, ite_true, ite_false, Bool.false_eq_true,
      Bool.true_and, Bool.false_and, Bool.and_false, Bool.and_true] at h ⊢ <;>
    simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] <;> omega

/-- For two inputs, the policy is IEEE 754 addition with round-to-nearest-even as the shared
library models it (`Evidentc.Binary32.add`), on every pair of bit patterns. -/
theorem reproSum_pair (x y : BitVec 32) : reproSum [x, y] = Binary32.add x y := by
  unfold reproSum Binary32.add addWith
  simp only [List.any_cons, List.any_nil, List.all_cons, List.all_nil, Bool.or_false,
    Bool.and_true, List.isEmpty_cons, Bool.not_false, Bool.true_and, exactUnits, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, isPosInf, isNegInf]
  cases nx : isNaN x
  case true => simp
  cases ny : isNaN y
  case true => simp
  cases ix : isInf x <;> cases iy : isInf y
  case true.true =>
    have ex := eq_inf_of_isInf ix
    have ey := eq_inf_of_isInf iy
    cases sx : signBit x <;> cases sy : signBit y <;> simp [sx, sy] at ex ey ⊢ <;> exact ex.symm
  case true.false =>
    have ex := eq_inf_of_isInf ix
    cases sx : signBit x <;> simp [sx] at ex ⊢ <;> exact ex.symm
  case false.true =>
    have ey := eq_inf_of_isInf iy
    cases sy : signBit y <;> simp [sy] at ey ⊢ <;> exact ey.symm
  case false.false =>
    have fx := isFinite_of nx ix
    have fy := isFinite_of ny iy
    simp only [value, fx, fy, ite_true, Bool.false_or, Bool.false_and, Bool.false_eq_true,
      ite_false, Bool.and_false]
    unfold roundSum
    split
    · next h => rw [negZero_pair h]
    · rfl

end ExactSum
