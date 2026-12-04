import ModularArithmetic.Residue
import ModularArithmetic.Crt

/-!
# A chain of `+` and `*` in residue channels, reconstructed at the end

`Poly` is an expression of `+` and `*` over two inputs and natural constants. It has a value on
natural numbers (`Poly.evalNat`) and a value on the residues modulo `m` (`Poly.evalRes`), where
every `+` and `*` is the one of `Residue m` and reads residues modulo `m` only.

* `Poly.reduce_evalNat`: the residue of the value on natural numbers is the value on the
  residues of the inputs, for every expression and every modulus, whatever the size of the
  intermediate integers;
* `Poly.garner_evalRes`: for moduli with `m1 * u % m2 = 1`, evaluating the expression in the two
  residue channels and reconstructing once at the end returns the value on natural numbers
  whenever that value is below `m1 * m2`; and `Poly.garner_evalRes_mod`: its residue modulo
  `m1 * m2` in every case.

These are statements about natural numbers and `Fin m`. The only emitted program that composes
channels and a reconstruction is `crt_mul` (one product); no program of the IR is generated
from a `Poly`, and none is proven here.

This module depends on Lean core only.
-/

namespace ModularArithmetic

/-- An expression of `+` and `*` over two inputs `x` and `y` and natural constants. -/
inductive Poly where
  | x
  | y
  | const (n : Nat)
  | add (a b : Poly)
  | mul (a b : Poly)

/-- The value on natural numbers. -/
def Poly.evalNat (x y : Nat) : Poly → Nat
  | .x => x
  | .y => y
  | .const n => n
  | .add a b => a.evalNat x y + b.evalNat x y
  | .mul a b => a.evalNat x y * b.evalNat x y

/-- The value on the residues modulo `m`: every operation is the one of `Residue m`. -/
def Poly.evalRes (m : Nat) (h : 0 < m) (x y : Residue m) : Poly → Residue m
  | .x => x
  | .y => y
  | .const n => reduce m h n
  | .add a b => a.evalRes m h x y + b.evalRes m h x y
  | .mul a b => a.evalRes m h x y * b.evalRes m h x y

/-- The residue of the value on natural numbers is the value on the residues of the inputs. -/
theorem Poly.reduce_evalNat (m : Nat) (h : 0 < m) (x y : Nat) (e : Poly) :
    reduce m h (e.evalNat x y) = e.evalRes m h (reduce m h x) (reduce m h y) := by
  induction e with
  | x => rfl
  | y => rfl
  | const n => rfl
  | add a b iha ihb => simp only [Poly.evalNat, Poly.evalRes, reduce_add, iha, ihb]
  | mul a b iha ihb => simp only [Poly.evalNat, Poly.evalRes, reduce_mul, iha, ihb]

/-- Evaluating in the two residue channels and reconstructing at the end returns the residue
modulo `m1 * m2` of the value on natural numbers. -/
theorem Poly.garner_evalRes_mod {m1 m2 u : Nat} (hu : m1 * u % m2 = 1) (hm1 : 0 < m1)
    (hm2 : 0 < m2) (x y : Nat) (e : Poly) :
    garner m1 m2 u (e.evalRes m1 hm1 (reduce m1 hm1 x) (reduce m1 hm1 y)).val
        (e.evalRes m2 hm2 (reduce m2 hm2 x) (reduce m2 hm2 y)).val =
      e.evalNat x y % (m1 * m2) := by
  rw [← Poly.reduce_evalNat, ← Poly.reduce_evalNat, val_reduce, val_reduce]
  exact garner_mod _ hu hm1 hm2

/-- Evaluating in the two residue channels and reconstructing at the end returns the value on
natural numbers when it is below `m1 * m2`. -/
theorem Poly.garner_evalRes {m1 m2 u : Nat} (hu : m1 * u % m2 = 1) (hm1 : 0 < m1) (hm2 : 0 < m2)
    (x y : Nat) (e : Poly) (hlt : e.evalNat x y < m1 * m2) :
    garner m1 m2 u (e.evalRes m1 hm1 (reduce m1 hm1 x) (reduce m1 hm1 y)).val
        (e.evalRes m2 hm2 (reduce m2 hm2 x) (reduce m2 hm2 y)).val =
      e.evalNat x y := by
  rw [Poly.garner_evalRes_mod hu hm1 hm2, Nat.mod_eq_of_lt hlt]

end ModularArithmetic
