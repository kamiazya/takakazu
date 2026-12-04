import LogDomain.Table
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

namespace LogDomain

open Evidentc Evidentc.Ir

def Val.toWord : Val → BitVec 32
  | .zero => 0
  | .nz s e => BitVec.ofNat 32 ((if s then 65536 else 0) + (e + 32768).toNat)

def Res.toWord : Res → BitVec 32
  | .ok v => v.toWord
  | .overflow => 0x80000000
  | .underflow => 0x80000001
  | .divByZero => 0x80000002

def Res.Valid : Res → Prop
  | .ok v => v.Valid
  | _ => True

def expOf (x : Expr) : Expr := .and x (.lit 0xFFFF)

def signXor : Expr := .xor (.shr (.var "a") 16) (.shr (.var "b") 16)

def guarded (r : Expr) : Expr :=
  .select .lt (.lit 0x7FFFFFFF) (.var "a") (.var "a")
    (.select .lt (.lit 0x7FFFFFFF) (.var "b") (.var "b") r)

def lnsMul : Program where
  params := ["a", "b"]
  body := [
    .decl "t" (.add (expOf (.var "a")) (expOf (.var "b"))),
    .decl "s" (.shl signXor 16)]
  result := guarded
    (.select .eq (.var "a") (.lit 0) (.lit 0)
      (.select .eq (.var "b") (.lit 0) (.lit 0)
        (.select .lt (.var "t") (.lit 32769) (.lit 0x80000001)
          (.select .lt (.lit 98303) (.var "t") (.lit 0x80000000)
            (.add (.add (.var "t") (.lit 0xFFFF8000)) (.var "s"))))))

theorem lnsMul_checked : lnsMul.checked = true := by decide

def mulWord (a b : BitVec 32) : BitVec 32 :=
  let t := (a &&& 0xFFFF) + (b &&& 0xFFFF)
  let s := ((a >>> 16) ^^^ (b >>> 16)) <<< 16
  if (0x7FFFFFFF : BitVec 32).ult a then a
  else if (0x7FFFFFFF : BitVec 32).ult b then b
  else if a == 0 then 0
  else if b == 0 then 0
  else if t.ult 32769 then 0x80000001
  else if (98303 : BitVec 32).ult t then 0x80000000
  else t + 0xFFFF8000 + s

theorem lnsMul_eval (a b : BitVec 32) : lnsMul.eval [a, b] = some (mulWord a b) := by
  simp [Program.eval, lnsMul, guarded, expOf, signXor, execStmts, Stmt.exec, Expr.eval, paramEnv,
    Env.lookup, mulWord, CmpOp.apply]

theorem and_ffff (w : BitVec 32) : (w &&& 0xFFFF#32).toNat = w.toNat % 65536 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod w.toNat 16

theorem shr16 (w : BitVec 32) : (w >>> 16).toNat = w.toNat / 65536 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem toWord_nz {s : Bool} {e : Int} (h : (Val.nz s e).Valid) :
    (Val.nz s e).toWord.toNat = (if s then 65536 else 0) + (e + 32768).toNat := by
  simp only [Val.Valid, eMax] at h
  rw [Val.toWord, BitVec.toNat_ofNat]
  split <;> omega

theorem mulWord_spec (x y : Res) (hx : x.Valid) (hy : y.Valid) :
    mulWord x.toWord y.toWord = (Res.bind₂ mul x y).toWord := by
  sorry

end LogDomain
