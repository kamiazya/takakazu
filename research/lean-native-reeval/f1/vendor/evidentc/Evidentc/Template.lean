import Evidentc.StringEq

/-!
# Text templates with `$name` placeholders

The printers of the typed targets (`Evidentc.Target.Rust`, `Evidentc.Target.Wgsl`) and
the generators build text from templates. A template is a string with placeholders
`$name`, where `name` is a nonempty run of lowercase ASCII letters and `_`.

This module depends on Lean core only.
-/

namespace Evidentc.Template

/-- Replace each `$name` placeholder (lowercase letters and `_`) found in `subst` in one
left-to-right pass. Substituted text is not scanned again; an unknown placeholder is
kept. -/
partial def fill (tpl : String) (subst : List (String × String)) : String :=
  let isName (c : Char) : Bool := c.isLower || c == '_'
  let rec go : List Char → String → String
    | [], acc => acc
    | '$' :: rest, acc =>
      let name := String.mk (rest.takeWhile isName)
      match subst.lookup name with
      | some v => go (rest.dropWhile isName) (acc ++ v)
      | none => go rest (acc.push '$')
    | c :: rest, acc => go rest (acc.push c)
  go tpl.toList ""

#guard fill "$a-$ab-$b" [("a", "$b"), ("ab", "X")] = "$b-X-$b"
#guard fill "$digits$suffix" [("digits", "13"), ("suffix", "u")] = "13u"

end Evidentc.Template
