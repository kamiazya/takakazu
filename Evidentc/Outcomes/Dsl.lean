import Evidentc.Outcomes

/-!
# A notation for declarations of outcomes

`declare_outcomes` is a macro: it writes an ordinary `def` of a `Decl` structure, with one
`FailureCase` per `fail` line, in the order written (the order of precedence). The predicates,
payloads, witnesses and the success relation are ordinary Lean terms, written in parentheses;
the macro does not interpret them. A declaration that the notation cannot express (no success
witness, a computed list of failures) is written as a plain `Decl` value, which is the escape
hatch: the check and its theorems take any `Decl`, however written.

```
declare_outcomes name : Decl α β ε where
  space (fun x => ...)
  fail zeroDivisor mathematical when (fun x => ...) payload (fun x => ...) witness (...)
  success (fun x v => ...) witness (x, v)
```

That the notation means what it should is shown per declaration, by `rfl` against the
hand-written object (`FailureOutcomes/DslExamples.lean` in `experiments/failure-outcomes`); the
macro has no proof of its own.
-/

namespace Evidentc.Outcomes

/-- The kind of a failure in the notation: `mathematical`, `realization` or `resource`. -/
def kindOfName : String → Option FailureKind
  | "mathematical" => some .mathematical
  | "realization" => some .realization
  | "resource" => some .resource
  | _ => none

/-- The error for a kind that `kindOfName` does not know. -/
def unknownKind (k : String) : String :=
  s!"unknown failure kind {k}: expected mathematical, realization or resource"

open Lean in
/-- The words of the notation are not reserved (`&"..."`), so that `space`, `success` and the
others stay usable as field and variable names. -/
syntax (name := declareOutcomes) "declare_outcomes " ident " : " term " where"
  ppIndent(ppLine &"space " term:max)
  (ppIndent(ppLine &"fail " ident ident &" when " term:max &" payload " term:max
    &" witness " term:max))*
  ppIndent(ppLine &"success " term:max &" witness " term:max) : command

open Lean in
macro_rules
  | `(declare_outcomes $n : $t where space $sp
        $[fail $names $kinds when $ps payload $pls witness $ws]*
        success $s witness $sw) => do
    let mut cases : Array (TSyntax `term) := #[]
    for i in [0:names.size] do
      let k := kinds[i]!
      let kind ← match kindOfName k.getId.toString with
        | some .mathematical => `(FailureKind.mathematical)
        | some .realization => `(FailureKind.realization)
        | some .resource => `(FailureKind.resource)
        | none => Macro.throwErrorAt k (unknownKind k.getId.toString)
      let name := Syntax.mkStrLit names[i]!.getId.toString
      cases := cases.push (← `(FailureCase.mk $name $kind $(ps[i]!) $(pls[i]!) $(ws[i]!)))
    `(def $n : $t := Decl.mk $sp [$cases,*] $s (some $sw))

end Evidentc.Outcomes
