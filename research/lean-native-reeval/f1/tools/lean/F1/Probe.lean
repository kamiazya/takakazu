import Lean

/-!
# F1 probe: what a frontend left at its boundary

`#f1_report M` is run after a frontend command `… M from spec`. It prints one line starting
with `F1RESULT`:

* `absent M` if the frontend added no declaration `M` (a refusal, or an error);
* otherwise `accepted M`, and for the two declarations the frontend added (the data value `M`,
  and its theorem `M.denote_eq` or `M.eval_eq`):
  - `dataInst` / `certInst`: the instance constants (`Lean.Meta.isInstanceCore`) used by the data
    value, and by the theorem's proof together with the statements of the constants that proof
    uses (one level), excluding the specification constant itself and its auxiliary
    declarations;
  - `dataOps` / `certOps`: the same for the heads of the standard operations (`HAdd.hAdd` …),
    whose applications carry the type and instance arguments;
  - `dataConsts`: every constant of the data value (to read tags such as `Inst.std`);
  - `axioms`: `Lean.collectAxioms` of the theorem.

This is measurement code for the F1 report only: it reads the environment and adds nothing.
-/

namespace F1

open Lean Meta Elab Command

def opHeads : List Name :=
  [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HXor.hXor, ``HAnd.hAnd,
   ``HOr.hOr, ``Complement.complement, ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight,
   ``BitVec.rotateLeft, ``ite, ``dite]

def showNames (xs : Array Name) : String :=
  "[" ++ ",".intercalate (xs.toList.map toString) ++ "]"

syntax (name := f1Report) "#f1_report " ident : command

@[command_elab f1Report]
def elabReport : CommandElab := fun stx => liftTermElabM do
  let n := (← getCurrNamespace) ++ stx[1].getId
  let env ← getEnv
  unless env.contains n do
    logInfo m!"F1RESULT absent {n}"
    return
  let thm := if env.contains (n ++ `denote_eq) then n ++ `denote_eq else n ++ `eval_eq
  let some dv := (← getConstInfo n).value? | logInfo m!"F1RESULT novalue {n}"
  let tci ← getConstInfo thm
  let some pv := (match tci with | .thmInfo t => some t.value | c => c.value?)
    | logInfo m!"F1RESULT noproof {n}"
  -- The specification constant: the head of the right side of the statement.
  let spec ← forallTelescope tci.type fun _ concl => do
    let some (_, _, rhs) := concl.eq? | return Name.anonymous
    let rhs := if rhs.isAppOfArity ``Option.some 2 then rhs.appArg! else rhs
    let rhs := if rhs.isAppOfArity ``UInt32.toBitVec 1 then rhs.appArg! else rhs
    -- Review fix: an `Int32` template wraps the right side in `Int32.toBitVec` (H1.3 type edits).
    let rhs := if rhs.isAppOfArity ``Int32.toBitVec 1 then rhs.appArg! else rhs
    return rhs.getAppFn.constName?.getD .anonymous
  let isSpec (c : Name) := spec != .anonymous && (c == spec || spec.isPrefixOf c)
  let pcs := pv.getUsedConstants.filter (!isSpec ·)
  let mut certCs : Array Name := pcs
  for c in pcs do
    if let some ci := env.find? c then
      certCs := certCs ++ (ci.type.getUsedConstants.filter (!isSpec ·))
  let dedup (xs : Array Name) : Array Name := xs.foldl (fun a x => if a.contains x then a else a.push x) #[]
  certCs := dedup certCs
  let dcs := dedup dv.getUsedConstants
  let inst (xs : Array Name) := xs.filter (Meta.isInstanceCore env ·)
  let ops (xs : Array Name) := xs.filter (opHeads.contains ·)
  let axs ← collectAxioms thm
  logInfo m!"F1RESULT accepted {n} spec={spec} dataInst={showNames (inst dcs)} certInst={showNames (inst certCs)} \
    dataOps={showNames (ops dcs)} certOps={showNames (ops certCs)} dataConsts={showNames dcs} axioms={showNames axs}"

end F1
