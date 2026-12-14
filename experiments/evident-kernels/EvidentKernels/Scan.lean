import Evidentc.Wesl.Package

/-!
# Reading a WESL package into the package model

`scanModule` reads the text of one WESL module into an `Evidentc.Wesl.Module`, so that the
layout rule (`Evidentc.Wesl.checkLayout`) can be applied to files on disk. It is a scanner
for a subset of WESL, not a parser: it recognises the module-scope items and skips over
their bodies by matching brackets.

* Comments (`//` to the end of the line, nested `/* */`) are skipped.
* `import package::<domain>::<model>::<name>;` is an item import and
  `import package::<domain>::<model>::*;` a wildcard import. Any other import (an external
  package, `super::`, `self::`, a collection `{...}`, `as`) is refused with an error.
* A declaration starts with optional attributes and an optional visibility (`public` or
  `private`), then `fn`, `struct`, `const`, `alias`, `var` or `override` and its name.
  A `fn` with `@compute`, `@vertex` or `@fragment` is an entry point. The attributes
  `@if`, `@elif` and `@else` (conditional translation) are refused with an error, and so
  is any other module-scope item (directives such as `enable`, `const_assert`).
* The exported names are the names of the declarations marked `public`: WESL lets another
  package import only a `public` declaration. This is stricter than WESL for imports
  inside the package, which may also name declarations without `public`.
* The references of a declaration are approximated: they are the identifiers in its
  text (from its name to its end) that are the name of a declaration of the module or a
  name bound by an import of the module. An identifier that names neither is not a
  reference here, so the rule that every reference is declared or imported holds by
  construction; an unresolved name is left to the WESL and WGSL tools. A qualified name
  (`a::b`) inside a declaration is refused with an error.

`scanPackage` builds a package from the modules found at the relative paths
`<domain>/<model>.wesl`, ordered so that a module comes before the modules it imports
(when the import graph has no cycle); `Evidentc.Wesl.checkLayout` then decides the rule.

Nothing here is proven: that the scanner reads what a WESL implementation reads is an
assumption, tested by the `#guard` fixtures below and by linking the package with the
`wesl` compiler in `check.sh`.
-/

namespace EvidentKernels.Scan

open Evidentc.Wesl

inductive Tok where
  | ident (s : String)
  | punct (s : String)
  /-- A number literal; it is never a name. -/
  | num
  deriving Repr, BEq, Inhabited

def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- Skip a block comment whose opening `/*` has been read; `depth` comments are open. -/
def skipBlock : List Char → Nat → Except String (List Char)
  | [], _ => .error "unterminated block comment"
  | '*' :: '/' :: rest, depth => if depth ≤ 1 then .ok rest else skipBlock rest (depth - 1)
  | '/' :: '*' :: rest, depth => skipBlock rest (depth + 1)
  | _ :: rest, depth => skipBlock rest depth

partial def tokenize (cs : List Char) (acc : Array Tok := #[]) : Except String (Array Tok) :=
  match cs with
  | [] => .ok acc
  | '/' :: '/' :: rest => tokenize (rest.dropWhile (· != '\n')) acc
  | '/' :: '*' :: rest => do tokenize (← skipBlock rest 1) acc
  | ':' :: ':' :: rest => tokenize rest (acc.push (.punct "::"))
  | c :: rest =>
    if c.isWhitespace then tokenize rest acc
    else if isIdStart c then
      let id := (c :: rest).takeWhile isIdChar
      tokenize ((c :: rest).drop id.length) (acc.push (.ident (String.mk id)))
    else if c.isDigit then
      let n := (c :: rest).takeWhile fun d => isIdChar d || d == '.'
      tokenize ((c :: rest).drop n.length) (acc.push .num)
    else tokenize rest (acc.push (.punct (String.singleton c)))

/-- The tokens up to the bracket that closes an already opened one, and the rest after it. -/
partial def balanced (op cl : String) (ts : List Tok) (depth : Nat := 1) (acc : Array Tok := #[]) :
    Except String (Array Tok × List Tok) :=
  match ts with
  | [] => .error s!"unbalanced '{op}'"
  | t :: rest =>
    if t == .punct cl then
      if depth ≤ 1 then .ok (acc, rest) else balanced op cl rest (depth - 1) (acc.push t)
    else if t == .punct op then balanced op cl rest (depth + 1) (acc.push t)
    else balanced op cl rest depth (acc.push t)

/-- The tokens up to the next `;` at bracket depth 0, and the rest after it. -/
partial def untilSemi (ts : List Tok) (depth : Nat := 0) (acc : Array Tok := #[]) :
    Except String (Array Tok × List Tok) :=
  match ts with
  | [] => .error "missing ';'"
  | t :: rest =>
    if t == .punct ";" && depth == 0 then .ok (acc, rest)
    else if t == .punct "(" || t == .punct "{" || t == .punct "[" then
      untilSemi rest (depth + 1) (acc.push t)
    else if t == .punct ")" || t == .punct "}" || t == .punct "]" then
      untilSemi rest (depth - 1) (acc.push t)
    else untilSemi rest depth (acc.push t)

/-- An import path, as the tokens between `import` and `;`. -/
def parseImport (ts : List Tok) : Except String Import :=
  match ts with
  | [.ident "package", .punct "::", .ident d, .punct "::", .ident m, .punct "::", .ident n] =>
    .ok (.item ⟨⟨d, m⟩, n⟩)
  | [.ident "package", .punct "::", .ident d, .punct "::", .ident m, .punct "::", .punct "*"] =>
    .ok (.wildcard ⟨d, m⟩)
  | _ => .error s!"unsupported import form: {repr ts}"

/-- A module-scope declaration as scanned: its kind, its name, whether it is `public`, and
its tokens from its name to its end. -/
structure Item where
  kind : DeclKind
  name : String
  isPublic : Bool
  toks : Array Tok

def entryAttrs : List String := ["compute", "vertex", "fragment"]
def condAttrs : List String := ["if", "elif", "else"]

/-- Scan the module-scope items. `attrs` are the attributes read before the current item. -/
partial def items (ts : List Tok) (attrs : List String := []) (vis : Option Bool := none)
    (imps : Array Import := #[]) (ds : Array Item := #[]) : Except String (Array Import × Array Item) := do
  let decl (kind : DeclKind) (name : String) (toks : Array Tok) (rest : List Tok) := do
    if attrs.any (condAttrs.contains ·) then
      throw s!"conditional translation is not supported (declaration {name})"
    if toks.any (· == .punct "::") then
      throw s!"qualified name inside declaration {name} is not supported"
    items rest [] none imps (ds.push ⟨kind, name, vis == some true, toks⟩)
  match ts with
  | [] =>
    if attrs.isEmpty && vis.isNone then pure (imps, ds) else throw "attribute or visibility without a declaration"
  | .punct ";" :: rest => items rest attrs vis imps ds
  | .punct "@" :: .ident a :: .punct "(" :: rest =>
    let (_, rest) ← balanced "(" ")" rest
    items rest (a :: attrs) vis imps ds
  | .punct "@" :: .ident a :: rest => items rest (a :: attrs) vis imps ds
  | .ident "public" :: rest => items rest attrs (some true) imps ds
  | .ident "private" :: rest => items rest attrs (some false) imps ds
  | .ident "import" :: rest =>
    unless attrs.isEmpty && vis.isNone do throw "attribute or visibility on an import"
    let (path, rest) ← untilSemi rest
    items rest [] none (imps.push (← parseImport path.toList)) ds
  | .ident "fn" :: .ident name :: rest =>
    let (hdr, rest) := rest.span (· != .punct "{")
    match rest with
    | .punct "{" :: rest =>
      let (body, rest) ← balanced "{" "}" rest
      let kind := if attrs.any (entryAttrs.contains ·) then DeclKind.entryPoint else .fn
      decl kind name (#[.ident name] ++ hdr.toArray ++ body) rest
    | _ => throw s!"function {name} has no body"
  | .ident "struct" :: .ident name :: .punct "{" :: rest =>
    let (body, rest) ← balanced "{" "}" rest
    decl .struct name (#[.ident name] ++ body) rest
  | .ident "const" :: .ident name :: rest =>
    let (body, rest) ← untilSemi rest
    decl .const name (#[.ident name] ++ body) rest
  | .ident "alias" :: .ident name :: rest =>
    let (body, rest) ← untilSemi rest
    decl .alias name (#[.ident name] ++ body) rest
  | .ident "override" :: .ident name :: rest =>
    let (body, rest) ← untilSemi rest
    decl .override name (#[.ident name] ++ body) rest
  | .ident "var" :: rest =>
    let rest ← match rest with
      | .punct "<" :: rest => do pure (← balanced "<" ">" rest).2
      | _ => pure rest
    match rest with
    | .ident name :: rest =>
      let (body, rest) ← untilSemi rest
      decl .varBinding name (#[.ident name] ++ body) rest
    | _ => throw "module-scope var without a name"
  | t :: _ => throw s!"unsupported module-scope item at {repr t}"

/-- Read the text of the module at `path` into the package model. -/
def scanModule (path : ModPath) (text : String) : Except String Module := do
  let toks ← tokenize text.toList
  let (imps, ds) ← items toks.toList
  let names := ds.toList.map (·.name)
  let bound := names ++ (imps.toList.filterMap Import.target?).map (·.name)
  let decls := ds.toList.map fun d =>
    let ids := d.toks.toList.drop 1 |>.filterMap fun | .ident s => some s | _ => none
    { kind := d.kind, name := d.name, refs := (ids.filter (bound.contains ·)).eraseDups : Decl }
  pure { path, decls, imports := imps.toList,
         exports := (ds.toList.filter (·.isPublic)).map (·.name) }

/-- Order modules so that each comes before the modules it imports: repeatedly take a
module that no remaining module imports. When the imports have a cycle, the modules on it
are appended in their given order, and the layout rule then fails. -/
partial def importersFirst (ms : List Module) (acc : Array Module := #[]) : List Module :=
  match ms.find? (fun m => !ms.any fun m' => m'.importTargets.any (·.mod == m.path)) with
  | some m => importersFirst (ms.filter (·.path != m.path)) (acc.push m)
  | none => acc.toList ++ ms

/-- The module path of a file of the package, from its path relative to the package root. -/
def modPathOf (rel : List String) : Except String ModPath :=
  match rel with
  | [d, f] =>
    if f.endsWith ".wesl" && f.length > 5 then .ok ⟨d, (f.dropEnd 5).copy⟩
    else .error s!"not a .wesl module file: {d}/{f}"
  | _ => .error s!"not at <domain>/<model>.wesl: {"/".intercalate rel}"

/-- The package of the given files (relative path components and text). -/
def scanPackage (files : List (List String × String)) : Except String Package := do
  let ms ← files.mapM fun (rel, text) => do
    let p ← modPathOf rel
    match scanModule p text with
    | .ok m => pure m
    | .error e => throw s!"{"/".intercalate rel}: {e}"
  pure ⟨importersFirst ms⟩

/-! ## Tests -/

private def modA : String :=
  "// a\nimport package::d::b::g;\n/* block /* nested */ */\npublic fn f(x: u32) -> u32 { return g(x); }\n"

private def modB : String :=
  "public fn g(x: u32) -> u32 { var y = x; y = y ^ (y << 3u); return y; }\nconst unused = 1u;\n"

private def pkgOf (fs : List (List String × String)) : Option Package := (scanPackage fs).toOption

private def layoutOk (fs : List (List String × String)) : Bool :=
  match scanPackage fs with
  | .ok pkg => checkLayout pkg
  | .error _ => false

-- The scanned modules, whatever the order of the files.
#guard (pkgOf [(["d", "b.wesl"], modB), (["d", "a.wesl"], modA)]).map (·.modules) = some [
  { path := ⟨"d", "a"⟩, decls := [{ kind := .fn, name := "f", refs := ["g"] }],
    imports := [.item ⟨⟨"d", "b"⟩, "g"⟩], exports := ["f"] },
  { path := ⟨"d", "b"⟩,
    decls := [{ kind := .fn, name := "g", refs := [] }, { kind := .const, name := "unused", refs := [] }],
    imports := [], exports := ["g"] }]
#guard layoutOk [(["d", "b.wesl"], modB), (["d", "a.wesl"], modA)]
-- Teeth: each of these breaks the layout rule or is refused by the scanner.
-- A wildcard import.
#guard !layoutOk [(["d", "a.wesl"], modA.replace "package::d::b::g" "package::d::b::*"), (["d", "b.wesl"], modB)]
-- An import of a declaration that is not public.
#guard !layoutOk [(["d", "a.wesl"], modA), (["d", "b.wesl"], modB.replace "public fn g" "fn g")]
-- An entry point, a module-scope var binding, an override.
#guard !layoutOk [(["d", "b.wesl"], "@compute @workgroup_size(1)\nfn main() {}\n")]
#guard !layoutOk [(["d", "b.wesl"], "@group(0) @binding(0) var<storage, read_write> io: array<u32>;\n")]
#guard !layoutOk [(["d", "b.wesl"], "@id(0) override k: u32;\n")]
-- An import cycle.
#guard !layoutOk [(["d", "a.wesl"], modA), (["d", "b.wesl"], "import package::d::a::f;\n" ++ modB)]
-- A name both declared and imported.
#guard !layoutOk [(["d", "a.wesl"], modA ++ "fn g() {}\n"), (["d", "b.wesl"], modB)]
-- Files outside <domain>/<model>.wesl, an external import, a qualified reference,
-- conditional translation.
#guard !layoutOk [(["b.wesl"], modB)]
#guard !layoutOk [(["d", "e", "b.wesl"], modB)]
#guard !layoutOk [(["d", "b.wgsl"], modB)]
#guard !layoutOk [(["d", "a.wesl"], "import other::d::b::g;\n")]
#guard !layoutOk [(["d", "a.wesl"], "public fn f() -> u32 { return package::d::b::g(1u); }\n"),
  (["d", "b.wesl"], modB)]
#guard !layoutOk [(["d", "b.wesl"], "@if(feature) " ++ modB)]

end EvidentKernels.Scan
