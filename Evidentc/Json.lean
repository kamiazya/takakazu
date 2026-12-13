import Evidentc.StringEq

/-!
# A small JSON writer for manifests

Manifests are written as text, with a fixed layout: a multi-line object or array puts one
member per line, indented by two spaces per nesting level, and an inline object puts all
members on one line. Values are passed already rendered, so a caller can nest these
functions or pass a string from `str`.

Only strings are escaped, and only `\` and `"`: manifest texts are written by the
generator, not taken from user input, and contain no control characters. `str` does not
check this.
-/

namespace Evidentc.Json

/-- A JSON string literal. Escapes `\` and `"` only; see the module doc. -/
def str (s : String) : String := "\"" ++ (s.replace "\\" "\\\\" |>.replace "\"" "\\\"") ++ "\""

/-- Two spaces per nesting level. -/
def indent (depth : Nat) : String := "".pushn ' ' (2 * depth)

/-- A multi-line object at nesting depth `depth`: one `"key": value` member per line. -/
def objectLines (depth : Nat) (members : List (String × String)) : String :=
  "{\n" ++ ",\n".intercalate (members.map fun (k, v) => indent (depth + 1) ++ str k ++ ": " ++ v) ++
    "\n" ++ indent depth ++ "}"

/-- A multi-line array at nesting depth `depth`: one item per line. -/
def arrayLines (depth : Nat) (items : List String) : String :=
  "[\n" ++ ",\n".intercalate (items.map (indent (depth + 1) ++ ·)) ++ "\n" ++ indent depth ++ "]"

/-- An object on one line, as in `{"a": 1, "b": 2}`. -/
def inlineObject (members : List (String × String)) : String :=
  "{" ++ ", ".intercalate (members.map fun (k, v) => str k ++ ": " ++ v) ++ "}"

end Evidentc.Json

#guard Evidentc.Json.str "a\"b\\c" = "\"a\\\"b\\\\c\""
#guard Evidentc.Json.inlineObject [("a", "1"), ("b", Evidentc.Json.str "x")] = "{\"a\": 1, \"b\": \"x\"}"
#guard Evidentc.Json.objectLines 0 [("a", Evidentc.Json.arrayLines 1 ["1", "2"])] =
  "{\n  \"a\": [\n    1,\n    2\n  ]\n}"
