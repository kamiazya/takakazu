import F3.Registry
import Evidentc.Ir.RustLower

/-!
# Case D, the shared library: one type, one `u32` helper, one model, two realizations

Used by two Exports (`Export1.lean`, `Export2.lean`) and two Layouts (`Layout.lean`). Nothing
here names an Export, a Layout or a target.

* `Px`: a structure of three `u32` channels (the shared type).
* `lo8`: a `u32` helper (the low byte).
* `luma`: the model, `(2 r + 5 g + b) / 8` on the low bytes.
* `lumaW`: the shared realization, evaluating the IR program `lumaProgram`.
* `lumaW2`: a second realization, another IR program (`r << 1` for `2 r`), the candidate that
  `Export2` switches to in the edit-site check (`tools/run.sh`).
-/

namespace F3.CaseD

open Evidentc Evidentc.Outcomes
open Evident.Verification.Assurance (Claim Status)

structure Px where
  r : BitVec 32
  g : BitVec 32
  b : BitVec 32

def lo8 (x : BitVec 32) : BitVec 32 := x &&& 0xFF

/-- **The model.** -/
def luma (p : Px) : Nat := (2 * (lo8 p.r).toNat + 5 * (lo8 p.g).toNat + (lo8 p.b).toNat) / 8

def lumaProgram : Ir.Program :=
  { params := ["r", "g", "b"], body := [],
    result := .shr (.add (.add (.mul (.and (.var "r") (.lit 0xFF)) (.lit 2))
      (.mul (.and (.var "g") (.lit 0xFF)) (.lit 5))) (.and (.var "b") (.lit 0xFF))) 3 }

theorem lumaProgram_checked : lumaProgram.checked = true := by decide

theorem land255 (n : Nat) : n &&& 255 = n % 256 := Nat.and_two_pow_sub_one_eq_mod n 8

theorem toNat_lo8 (x : BitVec 32) : (lo8 x).toNat = x.toNat % 256 := by
  simp only [lo8, BitVec.toNat_and]; exact land255 _

theorem lumaProgram_eval (p : Px) :
    (lumaProgram.eval [p.r, p.g, p.b]).map BitVec.toNat = some (luma p) := by
  simp [lumaProgram, luma, lo8, Ir.Program.eval, Ir.execStmts, Ir.paramEnv, Ir.Expr.eval, Ir.Env.lookup,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, land255]
  omega

def claimOf (ev : String) : Claim :=
  { id := "luma", status := .proven, evidence := ev, scope := "every Px", premises := [], assumptions := [] }

def decl : Decl Px Nat Unit :=
  { space := fun _ => true, failures := [], success := fun p v => v == luma p, successWitness := none }

/-- **The shared realization**: the IR program on the three channels. -/
def lumaW : Realization Px Nat Unit where
  name := "lumaW"
  claim := claimOf "F3.CaseD.lumaProgram_eval"
  decl := decl
  impl p := match lumaProgram.eval [p.r, p.g, p.b] with | some w => .ok w.toNat | none => .err "arity" ()

def lumaProgram2 : Ir.Program :=
  { params := ["r", "g", "b"], body := [],
    result := .shr (.add (.add (.shl (.and (.var "r") (.lit 0xFF)) 1)
      (.mul (.and (.var "g") (.lit 0xFF)) (.lit 5))) (.and (.var "b") (.lit 0xFF))) 3 }

theorem lumaProgram2_checked : lumaProgram2.checked = true := by decide

theorem lumaProgram2_eval (p : Px) :
    (lumaProgram2.eval [p.r, p.g, p.b]).map BitVec.toNat = some (luma p) := by
  simp [lumaProgram2, luma, lo8, Ir.Program.eval, Ir.execStmts, Ir.paramEnv, Ir.Expr.eval, Ir.Env.lookup,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, land255]
  omega

/-- The second candidate: the other program. -/
def lumaW2 : Realization Px Nat Unit where
  name := "lumaW2"
  claim := claimOf "F3.CaseD.lumaProgram2_eval"
  decl := decl
  impl p := match lumaProgram2.eval [p.r, p.g, p.b] with | some w => .ok w.toNat | none => .err "arity" ()

theorem lumaW_impl (p : Px) : lumaW.impl p = .ok (luma p) := by
  have h := lumaProgram_eval p
  simp only [lumaW]
  revert h
  cases lumaProgram.eval [p.r, p.g, p.b] with
  | none => intro h; exact nomatch h
  | some w => intro h; simp only [Option.map_some, Option.some.injEq] at h; simp only [h]

theorem lumaW2_impl (p : Px) : lumaW2.impl p = .ok (luma p) := by
  have h := lumaProgram2_eval p
  simp only [lumaW2]
  revert h
  cases lumaProgram2.eval [p.r, p.g, p.b] with
  | none => intro h; exact nomatch h
  | some w => intro h; simp only [Option.map_some, Option.some.injEq] at h; simp only [h]

theorem total_rel (r : Realization Px Nat Unit) (h : ∀ p, r.impl p = .ok (luma p)) :
    Realizes luma r Rel.exact := by
  intro p _ v hv; rw [h, Outcome.ok.injEq] at hv; exact hv.symm

theorem total_sound (r : Realization Px Nat Unit) (hd : r.decl = decl)
    (h : ∀ p, r.impl p = .ok (luma p)) : r.Sound := by
  refine ⟨fun p _ _ _ he => ?_, fun p _ v hv => ?_⟩
  · rw [h] at he; exact nomatch he
  · rw [h, Outcome.ok.injEq] at hv; subst hv; simp [hd, decl, Decl.expected, firstCase]

@[f3_realizes luma] theorem lumaW_rel : Realizes luma lumaW Rel.exact := total_rel _ lumaW_impl
@[f3_realizes luma] theorem lumaW2_rel : Realizes luma lumaW2 Rel.exact := total_rel _ lumaW2_impl
theorem lumaW_sound : lumaW.Sound := total_sound _ rfl lumaW_impl
theorem lumaW2_sound : lumaW2.Sound := total_sound _ rfl lumaW2_impl

/-- What an Export may need of `luma`: every pixel, exact. One need per Export (its own name). -/
def needOf (name : String) : Need Px Nat :=
  { name, req := ⟨fun _ => true, [], true⟩, accept := fun p v => v == luma p, status := .proven }

theorem total_compat (n : String) (r : Realization Px Nat Unit) (hd : r.decl = decl)
    (hs : r.claim.status = .proven) : Compatible (needOf n) r where
  covers _ _ := by rw [hd]; rfl
  failures _ _ _ h := by rw [hd] at h; simp [decl, firstCase] at h
  accuracy _ _ _ _ h := by rw [hd] at h; exact h
  status := by rw [hs]; exact (by decide : Status.proven ≤ Status.proven)

end F3.CaseD
