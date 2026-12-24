import Evidentc.Target.WgslPredeclared

/-!
# The names that the printers may emit as identifiers

Every name of an IR program (a parameter, a declaration, a loop counter, an array) is printed
verbatim as an identifier of a Rust function and of a WGSL function. `validName` is the rule
that every check of the IR applies to these names (`Ir.Program.checked`,
`Ir.F32Program.checked`, `Ir.ArrayProgram.checked` and `inPlaceChecked`,
`Ir.IndexedProgram.checked` and `stateChecked`, `Ir.F32IndexedProgram.checked`): a name is
accepted only if

* it is a lower snake case ASCII name (`isLowerSnake`): it is not empty, its characters are
  `a` to `z`, `0` to `9` and `_`, it does not start with a digit, it is not `_`, and it does
  not contain two consecutive underscores;
* it is not a keyword or reserved word of WGSL (`wgslKeywords`, `wgslReserved`) or of Rust
  (`rustKeywords`, `rustWeakKeywords`);
* it is not a predeclared identifier of WGSL (`Wgsl.predeclared`, see
  `Evidentc.Target.WgslPredeclared`).

The name of the lowered function is printed verbatim too. Each checked lowering that takes it
(`toRust?`, `toWgsl?` and their in-place forms, `Assumed.AProgram.toRust?` and `toWgsl?`,
`Ir.U64Native.toNative?`) refuses one that is not `validName`, through `checkName`, with the
diagnostic `invalidNameMessage`, and what it emits has a `validName` name (`checkName_validName`
and the corollary `..._validName` of each entry point); the storage kernels require it of the
entry point (`Ir.Storage.entryNameOk`). The per-target lowerings of `Evidentc.Backend`
(`ArrayProgram.rustLower?` and `wgslLower?`, `Adapter.emit`, `OpenAdapter.emit` and `emitFor`)
refuse a name with an issue for their target (`Backend.nameIssuesFor`), reported together with
the program's issues; what they emit has a lower snake case name.

The unchecked lowerings and printers stay public and print the name they are given verbatim,
whatever it is: `toRust`, `toWgsl` and their in-place forms on every IR family,
`Assumed.AProgram.toRust` and `toWgsl`, `Ir.U64Native.liftProgram`, the passes
`Transform.rustLower`, `wgslLower`, `rustChain` and `wgslChain`, and a target AST whose `name`
field is set directly before `print`. A caller of one of them must pass a `validName` name, or
use a checked entry point above.

## Sources

WGSL: the W3C Candidate Recommendation Draft of 28 November 2026
(<https://www.w3.org/TR/2026/CRD-WGSL-20261128/>, read on 2026-12-01). § 3.7 Identifiers gives
the grammar `ident_pattern_token`, `/([_\p{XID_Start}][\p{XID_Continue}]+)|([\p{XID_Start}])/u`,
on Unicode 14.0.0, and three exceptions: an identifier must not have the spelling of a keyword
or a reserved word, must not be `_`, and must not start with `__`. § 3.6 Keywords refers to
§ 16.1 Keyword Summary for the keywords; § 16.2 Reserved Words lists the reserved words ("A
WGSL module must not contain a reserved word").

Rust: the Rust Reference (<https://doc.rust-lang.org/reference/>, chapters Identifiers and
Keywords, read on 2026-12-01). Identifiers are `IDENTIFIER_OR_KEYWORD`,
`( XID_Start | _ ) XID_Continue*` on Unicode 17.0 with NFC normalization, except a strict or
reserved keyword (`NON_KEYWORD_IDENTIFIER`); a raw identifier `r#...` may be a keyword, but the
printers do not emit raw identifiers. The generated crates use the 2021 edition (`edition` in
their `Cargo.toml`, and `rustc --edition=2021` in the checks). The lists below are those of the
Reference, which cover every edition: they include the 2018 keywords `async`, `await`, `dyn` and
`try` and the 2024 reserved keyword `gen`, and `_`, which the Reference lists as a strict
keyword. Rejecting a word that a 2021 compiler would accept is only stricter. The weak keywords
(`macro_rules`, `raw`, `safe`, `union`; `'static` is not an identifier) are identifiers in the
positions of the printed names, and are rejected too, for the same reason.

## Why lower snake case ASCII

The rule is narrower than either language, on purpose:

* ASCII only. The two languages use different versions of Unicode (14.0.0 for WGSL, 17.0 for
  Rust), and Rust compares identifiers after NFC normalization while WGSL compares code points
  (§ 3.7.1 Identifier Comparison), so two names that are distinct in WGSL may be one name in
  Rust. rustc also lints some non-ASCII names: with `-Dwarnings`, rustc 1.97.1 rejects a
  parameter `δ` (`mixed_script_confusables`). Restricting to ASCII avoids these differences.
* No uppercase letter. rustc's `non_snake_case` lint reports a variable or parameter with an
  uppercase letter, which the checks of the printed Rust (`rustc -Dwarnings`) make an error.
  The prelude names a Rust binding cannot take (the variants `None`, `Some`, `Ok`, `Err`:
  "function parameters cannot shadow tuple variants", and `None` as a pattern) are uppercase,
  so the rule also rejects them. The same lint reports two consecutive underscores inside a
  name; WGSL forbids them at the start; the rule forbids them anywhere.
* `_` is neither a WGSL identifier (§ 3.7) nor a Rust one (a strict keyword).

Every name that the rule accepts is therefore an ASCII `ident_pattern_token` of WGSL that is
not a keyword, a reserved word, `_` or `__`-prefixed, and an `IDENTIFIER` of Rust that is not
a keyword. This is read off the two grammars above, not proven in Lean: neither grammar is
formalized here. `scripts/identifier-check.py` tests the lists against naga 30.0.2 and
rustc 1.97.1 (result in `scripts/identifier-check.txt`): naga rejected every WGSL keyword and
reserved word as the name of a parameter and of a `var`; rustc (`-Dwarnings`, editions 2021
and 2024) rejected every Rust strict and reserved keyword as the name of a parameter, except
`gen` under the 2021 edition; and both accepted the 18 names of the last `#guard` below. This
is a test of two implementations on finitely many names and two or one forms, not a proof.

A name that a later version of either language makes a keyword is not in the lists; one that
it removes is still rejected, which is only stricter.

This module depends on Lean core only.
-/

namespace Evidentc.Target

/-- The keywords of WGSL (§ 16.1 Keyword Summary). -/
def wgslKeywords : List String := [
    "alias", "break", "case", "const", "const_assert", "continue", "continuing", "default",
    "diagnostic", "discard", "else", "enable", "false", "fn", "for", "if", "let", "loop",
    "override", "requires", "return", "struct", "switch", "true", "var", "while"
  ]

/-- The reserved words of WGSL (§ 16.2 Reserved Words). -/
def wgslReserved : List String := [
    "NULL", "Self", "abstract", "active", "alignas", "alignof", "as", "asm", "asm_fragment",
    "async", "attribute", "auto", "await", "become", "cast", "catch", "class", "co_await",
    "co_return", "co_yield", "coherent", "column_major", "common", "compile",
    "compile_fragment", "concept", "const_cast", "consteval", "constexpr", "constinit",
    "crate", "debugger", "decltype", "delete", "demote", "demote_to_helper", "do",
    "dynamic_cast", "enum", "explicit", "export", "extends", "extern", "external",
    "fallthrough", "filter", "final", "finally", "friend", "from", "fxgroup", "get", "goto",
    "groupshared", "highp", "impl", "implements", "import", "inline", "instanceof",
    "interface", "layout", "lowp", "macro", "macro_rules", "match", "mediump", "meta", "mod",
    "module", "move", "mut", "mutable", "namespace", "new", "nil", "noexcept", "noinline",
    "nointerpolation", "non_coherent", "noncoherent", "noperspective", "null", "nullptr", "of",
    "operator", "package", "packoffset", "partition", "pass", "patch", "pixelfragment",
    "precise", "precision", "premerge", "priv", "protected", "pub", "public", "readonly",
    "ref", "regardless", "register", "reinterpret_cast", "require", "resource", "restrict",
    "self", "set", "shared", "sizeof", "smooth", "snorm", "static", "static_assert",
    "static_cast", "std", "subroutine", "super", "target", "template", "this", "thread_local",
    "throw", "trait", "try", "type", "typedef", "typeid", "typename", "typeof", "union",
    "unless", "unorm", "unsafe", "unsized", "use", "using", "varying", "virtual", "volatile",
    "wgsl", "where", "with", "writeonly", "yield"
  ]

/-- The strict and reserved keywords of Rust, of every edition (Rust Reference, Keywords). -/
def rustKeywords : List String := [
    -- Strict keywords
    "_", "as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum",
    "extern", "false", "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod", "move",
    "mut", "pub", "ref", "return", "self", "Self", "static", "struct", "super", "trait", "true",
    "type", "unsafe", "use", "where", "while",
    -- Reserved keywords
    "abstract", "become", "box", "do", "final", "gen", "macro", "override", "priv", "try",
    "typeof", "unsized", "virtual", "yield"
  ]

/-- The weak keywords of Rust that are spelled as identifiers (Rust Reference, Keywords). -/
def rustWeakKeywords : List String := ["macro_rules", "raw", "safe", "union"]

/-- `n` is not empty, consists of `a` to `z`, `0` to `9` and `_`, does not start with a digit,
is not `_`, and has no two consecutive underscores. -/
def isLowerSnake (n : String) : Bool :=
  match n.toList with
  | [] => false
  | c :: cs =>
    (c.isLower || c == '_') && cs.all (fun c => c.isLower || c.isDigit || c == '_') &&
      n != "_" && !((c :: cs).zip cs).contains ('_', '_')

/-- `n` is a lower snake case ASCII name that is not a keyword or reserved word of WGSL or
Rust. -/
def isIdentifier (n : String) : Bool :=
  isLowerSnake n && !wgslKeywords.contains n && !wgslReserved.contains n &&
    !rustKeywords.contains n && !rustWeakKeywords.contains n

/-- The string as a natural number: the characters, each as `c.toNat + 1`, are its digits in
base `2^32 + 1`, the first character the least significant. Distinct strings have distinct
codes (`nameCode_inj`).

The checks of the IR compare names through their codes, where the kernel compares two
numbers in one step (`Nat.beq` on literals), instead of with `String` equality, which the
kernel evaluates character by character through the instances of `String`, `List`, `Char`
and `UInt32`. A check decided by `decide +kernel` compares every name with every reserved
word and every declaration name with every other, and with `String` equality its memory grew
with the number of comparisons. -/
def nameCode (s : String) : Nat :=
  s.toList.foldr (fun c k => c.toNat + 1 + 0x100000001 * k) 0

private theorem foldr_code_inj : ∀ {a b : List Char},
    a.foldr (fun c k => c.toNat + 1 + 0x100000001 * k) 0 =
      b.foldr (fun c k => c.toNat + 1 + 0x100000001 * k) 0 → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp only [List.foldr] at h; omega
  | _ :: _, [], h => by simp only [List.foldr] at h; omega
  | c :: cs, d :: ds, h => by
    simp only [List.foldr] at h
    have hc : c.toNat < 0x100000000 := c.val.toNat_lt
    have hd : d.toNat < 0x100000000 := d.val.toNat_lt
    have hcd : c = d := by
      rw [← Char.ofNat_toNat c, show c.toNat = d.toNat by omega, Char.ofNat_toNat]
    subst hcd
    exact congrArg (c :: ·) (foldr_code_inj (by omega))

theorem nameCode_inj {s t : String} (h : nameCode s = nameCode t) : s = t := by
  exact String.ext (foldr_code_inj h)

/-- `k` is in `ks`, compared with `Nat.beq`. Written with the recursor `List.rec` rather than by
structural recursion, for two reasons, both observed with Lean v4.19.0:

* The elaborator's reduction (`decide`, and `rfl` on a function that checks its program, such
  as `F32Program.toRust?`) nests one level of its recursion depth (`maxRecDepth`, 512 by
  default) per unfolding of a definition, and none per step of `List.rec` or of a `match`
  (inferred from the depths below, not read from Lean's source). By structural recursion
  over the 268 codes of `Wgsl.predeclared`, `decide` of `validName "a" = true` needed a depth
  of 431 to 435 (`String` equality, before the codes: 300), and the `rfl` of `sky_ast_exact`
  in `experiments/derive-rayleigh` exceeded 512; with `List.rec`, 225 to 226.
* The kernel evaluates `List.rec` directly, where a definition by structural recursion goes
  through `List.brecOn`: a `decide +kernel` proof of `F32Program.checked` on a program of 100
  declarations peaked at 0.80 GiB instead of 1.11 GiB.

The code generator does not compile `List.rec`; compiled code runs `codeMemImpl`, which
`codeMem_eq_impl` proves equal. -/
noncomputable def codeMem (k : Nat) (ks : List Nat) : Bool :=
  ks.rec false fun c _ r => match Nat.beq k c with
    | true => true
    | false => r

/-- `codeMem` by structural recursion, for compiled code. -/
def codeMemImpl (k : Nat) : List Nat → Bool
  | [] => false
  | c :: cs => match Nat.beq k c with
    | true => true
    | false => codeMemImpl k cs

@[csimp] theorem codeMem_eq_impl : @codeMem = @codeMemImpl := by
  funext k ks
  induction ks with
  | nil => rfl
  | cons c cs ih => simp only [codeMem, codeMemImpl] at *; rw [← ih]

/-- Membership through the codes is membership of the strings. -/
theorem codeMem_nameCode (ws : List String) (n : String) :
    codeMem (nameCode n) (ws.map nameCode) = ws.contains n := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, codeMem, List.contains_cons, ← ih]
    cases hb : Nat.beq (nameCode n) (nameCode w)
    · have : n ≠ w := fun h => by subst h; simp [Nat.beq_refl] at hb
      simp [this]
    · simp [nameCode_inj (Nat.eq_of_beq_eq_true hb)]

/-- Distinct codes are distinct strings. -/
theorem nodup_map_nameCode (ws : List String) : (ws.map nameCode).Nodup ↔ ws.Nodup :=
  ⟨List.Pairwise.of_map nameCode (fun _ _ hne e => hne (congrArg nameCode e)),
    fun h => List.Pairwise.map nameCode (fun _ _ hab e => hab (nameCode_inj e)) h⟩

/-- `n` is one of the words `ws`, compared through the codes (`codeMem_nameCode`). Inlined, so
that where `ws` is a fixed list (as in `validName`) compiled code computes its codes once, as a
closed term, rather than on every call. -/
@[inline] def wordIn (ws : List String) (n : String) : Bool :=
  codeMem (nameCode n) (ws.map nameCode)

/-- The rule on every name that the IR checks print: an identifier (`isIdentifier`) that is not
a predeclared identifier of WGSL (`Wgsl.predeclared`); `validName_eq` states it in these terms.
The words are compared through their codes (`wordIn`), which `decide +kernel` compares more
cheaply than strings. -/
def validName (n : String) : Bool :=
  isLowerSnake n && !wordIn wgslKeywords n && !wordIn wgslReserved n &&
    !wordIn rustKeywords n && !wordIn rustWeakKeywords n && !wordIn Wgsl.predeclared n

theorem validName_eq (n : String) :
    validName n = (isIdentifier n && !Wgsl.predeclared.contains n) := by
  simp only [validName, wordIn, codeMem_nameCode, isIdentifier]

/-! ## The name of a lowered function -/

universe u

/-- The diagnostic of a checked lowering whose function name is not `validName`. -/
def invalidNameMessage : String :=
  "the function name is not a lower snake case ASCII name, or is a keyword or reserved word " ++
    "of Rust or WGSL, or a predeclared identifier of WGSL (Evidentc.Target.validName)"

/-- `r` when `name` is `validName`, and otherwise the diagnostic `invalidNameMessage`. The
checked lowerings print the name of the function verbatim, so each of them refuses a name
through `checkName` before it checks the program. -/
def checkName {α : Type u} (name : String) (r : Except String α) : Except String α :=
  if validName name then r else .error invalidNameMessage

theorem checkName_eq_ok {α : Type u} {name : String} {r : Except String α} {a : α} :
    checkName name r = .ok a ↔ validName name = true ∧ r = .ok a := by
  unfold checkName
  cases validName name with
  | false => exact ⟨(nomatch ·), fun h => nomatch h.1⟩
  | true => exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

/-- What `checkName` passes has a `validName` name. -/
theorem checkName_validName {α : Type u} {name : String} {r : Except String α} {a : α}
    (h : checkName name r = .ok a) : validName name = true :=
  (checkName_eq_ok.1 h).1

theorem exists_checkName_ok {α : Type u} {name : String} {r : Except String α} :
    (∃ a, checkName name r = .ok a) ↔ validName name = true ∧ ∃ a, r = .ok a := by
  simp only [checkName_eq_ok, exists_and_left]

theorem checkName_of_valid {α : Type u} {name : String} (r : Except String α)
    (h : validName name = true) : checkName name r = r := by
  unfold checkName
  rw [h]
  rfl

theorem checkName_of_invalid {α : Type u} {name : String} (r : Except String α)
    (h : validName name = false) : checkName name r = .error invalidNameMessage := by
  unfold checkName
  rw [h]
  rfl

#guard wgslKeywords.length = 26 && wgslKeywords.Nodup
#guard wgslReserved.length = 146 && wgslReserved.Nodup
#guard rustKeywords.length = 53 && rustKeywords.Nodup
#guard rustWeakKeywords.Nodup
-- Keywords and reserved words are not predeclared names (§ 16, § 6.10).
#guard (wgslKeywords ++ wgslReserved).all (!Wgsl.predeclared.contains ·)
-- Every listed word is rejected.
#guard (wgslKeywords ++ wgslReserved ++ rustKeywords ++ rustWeakKeywords).all (!validName ·)
#guard ["let", "fn", "loop", "struct", "type", "var", "in", "gen", "try", "dyn", "box", "union",
  "match", "self", "mod"].all (!validName ·)
-- Not identifiers, or not lower snake case ASCII.
#guard ["", "_", "__x", "__", "a__b", "x__", "a b", "a-b", "a.b", "1a", "0", "A", "Foo", "aB",
  "None", "Some", "Ok", "Err", "δ", "é", "a\n"].all (!validName ·)
-- Predeclared names.
#guard ["u32", "f32", "array", "select", "min", "ptr", "function"].all (!validName ·)
-- Ordinary names.
#guard ["a", "x", "s0", "s1", "i", "j", "state", "seed", "_a", "a_", "_0", "a_b", "x_1_y",
  "wavelength_nm", "centre", "prev", "next", "old"].all validName

/-! ## A name checked against an explicit rule

`CheckedName rule` is a string together with a proof that `rule` accepts it. The rule is a parameter
of the type, not a fixed choice: `CheckedName validName` is a name that every IR check accepts and
that is printed verbatim to Rust and to WGSL, and a name that only one target prints can be
typed by that target's rule (for example `isLowerSnake n && Backend.rustNameFree n`, of
`Evidentc.Backend.Split`), without restricting it to what every target accepts. The rule is
written in the type by the caller; no instance chooses it.

A value is made from a string only by `CheckedName.ofString?`, which checks the rule, or by the
literal `ident!"..."`, which proves it at elaboration time with `decide +kernel` and fails to
elaborate otherwise (an accepted name can also fail on a resource limit such as
`maxRecDepth` or heartbeats). `ident!` takes the rule from the expected type, which must
therefore be known (`(ident!"x" : CheckedName validName)`). There is no coercion from `String`;
the string is the field `name`. The notation `ident!` and the field names `name` and `valid`
are kept as they are for now.

`ident!` with the rule `validName` costs the kernel roughly 7 s for a name that is accepted
(an approximate figure from local runs with Lean v4.36.0 and one thread, on `"a"`,
`"wavelength_nm"`, `"rayleigh"` and `"state"`; not a recorded benchmark): `validName` computes
`nameCode` of each of its 497 words, and the kernel decodes each string literal. A name that
fails on a word of an earlier list (a keyword) or on `isLowerSnake` is refused faster. -/

/-- A string that `rule` accepts. -/
structure CheckedName (rule : String → Bool) where
  /-- The string, printed verbatim. -/
  name : String
  valid : rule name = true
  deriving DecidableEq, Repr

/-- The string `s` as a `CheckedName rule`, if `rule` accepts it. -/
def CheckedName.ofString? (rule : String → Bool) (s : String) : Option (CheckedName rule) :=
  if h : rule s = true then some ⟨s, h⟩ else none

theorem CheckedName.ofString?_some_iff {rule : String → Bool} {s : String} :
    (∃ i, CheckedName.ofString? rule s = some i) ↔ rule s = true := by
  unfold CheckedName.ofString?
  by_cases h : rule s = true <;> simp [h]

/-- What `CheckedName.ofString?` returns is the string it was given. -/
theorem CheckedName.ofString?_name {rule : String → Bool} {s : String} {i : CheckedName rule}
    (h : CheckedName.ofString? rule s = some i) : i.name = s := by
  unfold CheckedName.ofString? at h
  split at h
  · cases h; rfl
  · cases h

/-- `CheckedName.ofString?` accepts the name of every `CheckedName rule`, and returns it. -/
theorem CheckedName.ofString?_self {rule : String → Bool} (i : CheckedName rule) :
    CheckedName.ofString? rule i.name = some i := by
  simp [CheckedName.ofString?, i.valid]

/-- `ident!"s"` is the `CheckedName rule` of the string literal `s`, where `rule` is taken from the
expected type; `decide +kernel` proves `rule "s" = true`, and an `s` that `rule` refuses is an
elaboration error. -/
syntax:max "ident!" str : term

macro_rules
  | `(ident!$s:str) =>
    `((Evidentc.Target.CheckedName.mk $s (by decide +kernel) : Evidentc.Target.CheckedName _))

-- Each accepted literal of `validName` costs about 7 s of kernel time (see above).
example : CheckedName validName := ident!"a"
example : (ident!"wavelength_nm" : CheckedName validName).name = "wavelength_nm" := rfl
-- The rule is the type's: `fn` is lower snake case, and a keyword of both targets.
example : CheckedName isLowerSnake := ident!"fn"

/--
error: Tactic `decide` proved that the proposition
  validName "" = true
is false
-/
#guard_msgs in example : CheckedName validName := ident!""

/--
error: Tactic `decide` proved that the proposition
  validName "fn" = true
is false
-/
#guard_msgs in example : CheckedName validName := ident!"fn"

/--
error: Tactic `decide` proved that the proposition
  validName "loop" = true
is false
-/
#guard_msgs in example : CheckedName validName := ident!"loop"

/--
error: Tactic `decide` proved that the proposition
  validName "CamelCase" = true
is false
-/
#guard_msgs in example : CheckedName validName := ident!"CamelCase"

/--
error: Tactic `decide` proved that the proposition
  validName "a b" = true
is false
-/
#guard_msgs in example : CheckedName validName := ident!"a b"

/--
error: Tactic `decide` proved that the proposition
  validName "f()\npub fn g" = true
is false
-/
#guard_msgs in example : CheckedName validName := ident!"f()\npub fn g"

/--
error: Expected type must not contain metavariables
  ?m.5 "x" = true
-/
#guard_msgs in example := ident!"x"

-- `CheckedName.ofString?` agrees with the rule, and keeps the string: compiled evaluation on these
-- nine inputs (tested, not proven; the theorems above are the proof).
#guard ["", "fn", "loop", "CamelCase", "a b", "f()\npub fn g", "u32", "a", "wavelength_nm"].all
  fun s => (CheckedName.ofString? validName s).isSome == validName s &&
    ((CheckedName.ofString? validName s).map (·.name)).all (· == s)
#guard (CheckedName.ofString? isLowerSnake "fn").map (·.name) == some "fn"

end Evidentc.Target
