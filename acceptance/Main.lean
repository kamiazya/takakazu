import Acceptance
import Lean.Data.Json

/-!
# The decision command

`lake exe accept FILE` reads one facts document (JSON, schema `takakazu.acceptance.facts/1`;
`-` for standard input), evaluates it with `Acceptance.evaluate` under the policy version and
digest compiled into this command, and writes the decision as JSON (schema
`takakazu.acceptance.decision/1`) on standard output. It reads nothing else, runs nothing and
writes no file.

The document is read strictly: text that is not JSON, an object with a repeated key (at any
depth, compared after unescaping), an unknown or missing field, or a value of the wrong JSON
type, is not decided. Then the command still writes a decision, not eligible, with the problem as a
structural problem, and exits with status 2. Values of the right type but the wrong content
(an unknown status, requirement, signal or class, a malformed commit name, another digest) are
cases of the model and are decided by it (`Acceptance.Properties`).

The member `context` is copied to the output and never read: it carries what the collector
wants recorded (the classifier's rules, the evidence it read) and decides nothing.

Exit status: 0 eligible; 1 not eligible; 2 input not read (not eligible). What the decision
means is proven in `Acceptance.Properties`; this file only reads and writes JSON.
-/

open Lean (Json)
open Acceptance

namespace Accept

abbrev Parse := Except String

section Strict
open Std.Internal.Parsec Std.Internal.Parsec.String Lean.Json.Parser

/-! The JSON reader of Lean core (`Lean.Json.Parser.anyCore`), with one difference: an object
that repeats a key fails instead of keeping the last value, so that a document never says two
things of which the reader picks one. Strings and numbers are read by core's `str` and `num`. -/

mutual
  partial def strictArray (acc : Array Json) : Parser (Array Json) := do
    let acc := acc.push (← strictAny)
    let c ← Std.Internal.Parsec.any
    if c == ']' then ws; return acc
    else if c == ',' then ws; strictArray acc
    else fail "unexpected character in array"

  partial def strictObject (kvs : Lean.RBNode String (fun _ => Json)) :
      Parser (Lean.RBNode String (fun _ => Json)) := do
    lookahead (fun c => c == '"') "\""; skip
    let k ← str; ws
    if (kvs.find compare k).isSome then fail s!"repeated key `{k}`"
    lookahead (fun c => c == ':') ":"; skip; ws
    let kvs := kvs.insert compare k (← strictAny)
    let c ← Std.Internal.Parsec.any
    if c == '}' then ws; return kvs
    else if c == ',' then ws; strictObject kvs
    else fail "unexpected character in object"

  partial def strictAny : Parser Json := do
    let c ← peek!
    if c == '[' then
      skip; ws
      if (← peek!) == ']' then skip; ws; return Json.arr #[]
      else return Json.arr (← strictArray #[])
    else if c == '{' then
      skip; ws
      if (← peek!) == '}' then skip; ws; return Json.obj .leaf
      else return Json.obj (← strictObject .leaf)
    else if c == '"' then skip; let s ← str; ws; return Json.str s
    else if c == 'f' then skipString "false"; ws; return Json.bool false
    else if c == 't' then skipString "true"; ws; return Json.bool true
    else if c == 'n' then skipString "null"; ws; return Json.null
    else if c == '-' || ('0' <= c && c <= '9') then let n ← num; ws; return Json.num n
    else fail "unexpected input"
end

/-- `Lean.Json.parse`, except that a repeated key in an object is an error. -/
def parseStrict (text : String) : Except String Json :=
  Parser.run (do ws; let j ← strictAny; eof; return j) text

end Strict

def decisionSchema := "takakazu.acceptance.decision/1"

def keys (what : String) (j : Json) : Parse (List String) := do
  match j with
  | .obj kvs => pure (kvs.fold (fun acc k _ => k :: acc) []).reverse
  | _ => throw s!"{what}: expected an object"

def onlyKeys (what : String) (j : Json) (allowed : List String) : Parse Unit := do
  for k in ← keys what j do
    unless allowed.contains k do throw s!"{what}: unknown field `{k}`"

def field (what : String) (j : Json) (k : String) : Parse Json :=
  match j.getObjVal? k with
  | .ok v => pure v
  | .error _ => throw s!"{what}: missing field `{k}`"

def str (what : String) : Json → Parse String
  | .str s => pure s
  | _ => throw s!"{what}: expected a string"

/-- A string, or `null` read as the empty string (a base without a policy has no digest). -/
def strOrNull (what : String) : Json → Parse String
  | .str s => pure s
  | .null => pure ""
  | _ => throw s!"{what}: expected a string or null"

def arr (what : String) : Json → Parse (List Json)
  | .arr a => pure a.toList
  | _ => throw s!"{what}: expected an array"

def strField (what : String) (j : Json) (k : String) : Parse String := do
  str s!"{what}.{k}" (← field what j k)

def rawFact (j : Json) : Parse RawFact := do
  onlyKeys "fact" j ["requirement", "status", "reason"]
  pure ⟨← strField "fact" j "requirement", ← strField "fact" j "status",
    ← strField "fact" j "reason"⟩

def rawSignal (j : Json) : Parse RawSignal := do
  onlyKeys "signal" j ["signal", "value", "reason"]
  pure ⟨← strField "signal" j "signal", ← strField "signal" j "value",
    ← strField "signal" j "reason"⟩

def input (j : Json) : Parse Input := do
  let w := "facts document"
  onlyKeys w j ["schema", "policy_version", "policy_digest", "base", "head", "class",
    "signals", "facts", "context"]
  pure {
    schema := ← strField w j "schema"
    policyVersion := ← strField w j "policy_version"
    policyDigest := ← strOrNull s!"{w}.policy_digest" (← field w j "policy_digest")
    base := ← strOrNull s!"{w}.base" (← field w j "base")
    head := ← strOrNull s!"{w}.head" (← field w j "head")
    cls := ← strField w j "class"
    signals := ← (← arr s!"{w}.signals" (← field w j "signals")).mapM rawSignal
    facts := ← (← arr s!"{w}.facts" (← field w j "facts")).mapM rawFact
  }

def outcomeJson (r : Req) : Outcome → Json
  | .met => Json.mkObj [("requirement", r.id), ("outcome", "met")]
  | .unmet w => Json.mkObj [("requirement", r.id), ("outcome", "unmet"), ("reason", w)]
  | .unknown w => Json.mkObj [("requirement", r.id), ("outcome", "unknown"), ("reason", w)]
  | .notApplicable => Json.mkObj [("requirement", r.id), ("outcome", "not-applicable")]

def decisionJson (d : Decision) (context : Json) : Json :=
  Json.mkObj [
    ("schema", decisionSchema),
    ("evaluator_policy_version", Acceptance.policyVersion),
    ("evaluator_policy_digest", Acceptance.policyDigest),
    ("policy_version", d.policyVersion),
    ("policy_digest", d.policyDigest),
    ("base", d.base),
    ("head", d.head),
    ("class", d.cls.id),
    ("eligible", d.eligible),
    ("structural", Json.arr (d.structural.map Json.str).toArray),
    ("requirements", Json.arr (d.results.map fun (r, o) => outcomeJson r o).toArray),
    ("not_met", Json.arr ((d.results.filter (!·.2.ok)).map fun (r, _) => Json.str r.id).toArray),
    ("context", context)]

def unread (problem : String) : Json :=
  Json.mkObj [
    ("schema", decisionSchema),
    ("evaluator_policy_version", Acceptance.policyVersion),
    ("evaluator_policy_digest", Acceptance.policyDigest),
    ("eligible", false),
    ("structural", Json.arr #[Json.str s!"input not read: {problem}"])]

def run (text : String) : Json × UInt32 :=
  match parseStrict text with
  | .error e => (unread s!"not JSON: {e}", 2)
  | .ok j =>
    match input j with
    | .error e => (unread e, 2)
    | .ok i =>
      let d := evaluate i
      let context := (j.getObjVal? "context").toOption.getD Json.null
      (decisionJson d context, if d.eligible then 0 else 1)

end Accept

partial def readStdin (stdin : IO.FS.Stream) (acc : String) : IO String := do
  let line ← stdin.getLine
  if line.isEmpty then pure acc else readStdin stdin (acc ++ line)

def readInput (path : String) : IO (Except String String) := do
  try
    let text ← if path == "-" then readStdin (← IO.getStdin) "" else IO.FS.readFile path
    pure (.ok text)
  catch e => pure (.error s!"cannot read {path}: {e}")

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    match ← readInput path with
    | .error e =>
      IO.println (Accept.unread e).pretty
      pure 2
    | .ok text =>
      let (out, code) := Accept.run text
      IO.println out.pretty
      pure code
  | _ =>
    IO.eprintln "usage: accept FILE"
    pure 2
