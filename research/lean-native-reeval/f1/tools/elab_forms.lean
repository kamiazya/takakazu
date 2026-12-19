import Lean
/-! F1: how Lean v4.36.0 elaborates the forms used by corpus items A-04, A-12 and A-14.
Prints, for each definition, whether its value contains `mdata`, a `let`, and its head. -/
open Lean Meta
partial def hasMData : Expr → Bool
  | .mdata _ _ => true
  | .app f a => hasMData f || hasMData a
  | .lam _ t b _ | .forallE _ t b _ => hasMData t || hasMData b
  | .letE _ t v b _ => hasMData t || hasMData v || hasMData b
  | _ => false
def chk (n : Name) : MetaM Unit := do
  let some v := (← getConstInfo n).value? | logInfo m!"{n}: no value"
  lambdaTelescope v fun _ b => do
    let isLet := b.isLet
    let letTy ← if let .letE _ t _ _ _ := b then pure m!"{t}" else pure m!"-"
    logInfo m!"{n}: mdata={hasMData v} topLet={isLet} letType={letTy} instConsts={b.getUsedConstants.filter (Meta.isInstanceCore (← getEnv) ·)}"
def noIndex (x y : BitVec 32) : BitVec 32 := no_index (x + y)
def ascription (x y : BitVec 32) : BitVec 32 := (x + y : BitVec 32)
def showFrom (x y : BitVec 32) : BitVec 32 := show BitVec 32 from x + y
def haveProof (x y : BitVec 32) : BitVec 32 := have _h : x + y = y + x := BitVec.add_comm x y; x + y
def letIStd (x y : BitVec 32) : BitVec 32 := letI : Add (BitVec 32) := BitVec.instAdd; x + y
def letINonStd (x y : BitVec 32) : BitVec 32 := letI : Add (BitVec 32) := ⟨BitVec.sub⟩; x + y
#eval chk ``noIndex
#eval chk ``ascription
#eval chk ``showFrom
#eval chk ``haveProof
#eval chk ``letIStd
#eval chk ``letINonStd
