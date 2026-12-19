import LeanNativeFrontend.Hybrid

/-!
# Registered realizations: the standard `BitVec 32` operations

One theorem per operation of `Exp` whose operands are all `BitVec 32`: the right-hand side is
the operation as Lean elaborates it, with the standard instance. Shifts and rotations by a
constant `Nat` are not registered (the template has no `Nat` operand), so they are refused.
-/

namespace LeanNativeFrontend.Entries

open Evidentc.Frontend

variable {n : Nat} (ρ : List (BitVec 32)) (a b : Exp n) (x y : BitVec 32)

@[hybrid_realizes] theorem xor (ha : a.denote ρ = x) (hb : b.denote ρ = y) :
    (Exp.xor a b).denote ρ = x ^^^ y := by subst ha hb; rfl
@[hybrid_realizes] theorem and (ha : a.denote ρ = x) (hb : b.denote ρ = y) :
    (Exp.and a b).denote ρ = x &&& y := by subst ha hb; rfl
@[hybrid_realizes] theorem or (ha : a.denote ρ = x) (hb : b.denote ρ = y) :
    (Exp.or a b).denote ρ = x ||| y := by subst ha hb; rfl
@[hybrid_realizes] theorem not (ha : a.denote ρ = x) : (Exp.not a).denote ρ = ~~~x := by
  subst ha; rfl
@[hybrid_realizes] theorem add (ha : a.denote ρ = x) (hb : b.denote ρ = y) :
    (Exp.add a b).denote ρ = x + y := by subst ha hb; rfl
@[hybrid_realizes] theorem sub (ha : a.denote ρ = x) (hb : b.denote ρ = y) :
    (Exp.sub a b).denote ρ = x - y := by subst ha hb; rfl
@[hybrid_realizes] theorem mul (ha : a.denote ρ = x) (hb : b.denote ρ = y) :
    (Exp.mul a b).denote ρ = x * y := by subst ha hb; rfl
@[hybrid_realizes] theorem div (ha : a.denote ρ = x) (hb : b.denote ρ = y) :
    (Exp.div a b).denote ρ = x / y := by subst ha hb; rfl
@[hybrid_realizes] theorem rem (ha : a.denote ρ = x) (hb : b.denote ρ = y) :
    (Exp.rem a b).denote ρ = x % y := by subst ha hb; rfl
@[hybrid_realizes] theorem shlBy (ha : a.denote ρ = x) (hb : b.denote ρ = y) :
    (Exp.shlBy a b).denote ρ = x <<< y := by subst ha hb; rfl
@[hybrid_realizes] theorem shrBy (ha : a.denote ρ = x) (hb : b.denote ρ = y) :
    (Exp.shrBy a b).denote ρ = x >>> y := by subst ha hb; rfl
@[hybrid_realizes] theorem addI (u v : Int32) (ha : a.denote ρ = u.toBitVec)
    (hb : b.denote ρ = v.toBitVec) : (Exp.add a b).denote ρ = (u + v).toBitVec := by
  simp only [Exp.denote, ha, hb]; rfl

end LeanNativeFrontend.Entries
