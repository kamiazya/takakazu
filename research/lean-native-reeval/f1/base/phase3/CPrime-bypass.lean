import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries

/-! Bypass probe of C′ (run with `lake env lean`; not built by the package). Each input leaves an
instance argument unwritten. Before the form gate and the class-typed rule (`CPrime-gate.diff`
reversed), each is accepted. With the gate read before macro expansion (`CPrime-gate2.diff`
reversed), `g8` and `g9` are accepted. With both fixes, each is refused. The last line lists what was left. -/

namespace LeanNativeFrontend.CPrimeBypass
section
variable [inst : Add (BitVec 32)]
def addVar (a b : BitVec 32) : BitVec 32 := a + b
end
def addOpt (inst : Add (BitVec 32) := BitVec.instAdd) (a b : BitVec 32) : BitVec 32 :=
  @HAdd.hAdd _ _ _ (@instHAdd _ inst) a b
def addAuto (inst : Add (BitVec 32) := by exact BitVec.instAdd) (a b : BitVec 32) : BitVec 32 :=
  @HAdd.hAdd _ _ _ (@instHAdd _ inst) a b

section
variable [inst : Add (BitVec 32)]
def addVar2 (a b : BitVec 32) : BitVec 32 := a + b
def addVar3 (a b : BitVec 32) : BitVec 32 := a + b
end
macro_rules | `(addVar2) => `(haveI := (); @addVar2 _)
macro_rules | `(addVar3 $args*) => `(haveI := (); @addVar3 _ $args*)

cprime_frontend g8 from addVar2
cprime_frontend g9 from addVar3 (a := 1)
cprime_frontend hv from haveI _x : Nat := 0; addVar
cprime_frontend lv from letI _x : Nat := 0; addVar
cprime_frontend h0 from haveI := (); addVar
cprime_frontend l0 from letI := (); addVar
cprime_frontend o1 from addOpt
cprime_frontend au1 from addAuto
run_meta do
  let env ← Lean.getEnv
  Lean.logInfo m!"left: {[`g8, `g9, `hv, `lv, `h0, `l0, `o1, `au1].filter fun n =>
    env.contains (`LeanNativeFrontend.CPrimeBypass ++ n ++ `denote_eq)}"
end LeanNativeFrontend.CPrimeBypass
