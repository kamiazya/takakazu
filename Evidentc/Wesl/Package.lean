import Evidentc.Target.Wgsl

/-!
# A model of a WESL package, its layout rule and linking

Generated GPU code is meant to be shipped as a WESL package from which a consumer imports
single items, as in `import evident_kernels::random::xorshift32::xorshift32_step;`. This
module states the layout rule such a package follows, gives a checker for it, and models
how a linker joins an entry with what it imports. It works on an abstract representation:
it does not parse or print WESL text.

## The package model

* A module is identified by its path `<domain>/<model>` (`ModPath`), the file
  `<domain>/<model>.wesl` of the package.
* A module has declarations (`Decl`): a kind (`DeclKind`), a name, the names its body
  refers to, and, for a function of the WGSL AST, its AST (`FnBody`): a function in the
  `u32` subset (`Evidentc.Wgsl.U32FnDef`), a function that returns an array of `u32` words
  (`Evidentc.Wgsl.ArrayFnDef`), or one that updates an array through a pointer
  (`Evidentc.Wgsl.InPlaceFnDef`).
* A module has imports (`Import`): an item import of a fully qualified name (module path
  and declaration name), which binds the declaration name in the module, or a wildcard
  import of a module.
* A module has an export list, the names the manifest lists for it.

## The layout rule

`Layout pkg` holds when:

* one model per module: no two modules have the same path;
* every declaration has an allowed kind: `fn`, `struct`, `const` or `alias`. Module-scope
  variable bindings (resources), entry points and overrides are not allowed; they belong
  to applications;
* no import is a wildcard;
* the names declared in a module and the names it imports are all distinct;
* every exported name is declared in the module;
* every import names an exported declaration of another module of the package;
* every name a declaration refers to is declared in its module or imported;
* the import graph is acyclic, in the form that the module list is in dependency order:
  a module imports only from modules listed after it (`ImportsLater`).
  `Layout.acyclic` proves that then no module reaches itself through imports. The
  converse, that every acyclic package can be listed in such an order, is not proven
  here; a generator lists its modules in such an order.

`checkLayout` is a computable checker; `checkLayout_iff` proves
`checkLayout pkg = true ↔ Layout pkg`.

## Linking

`Package.link pkg entry` links an entry that imports the qualified names `entry`:

* resolution: a name in a declaration resolves to the local declaration of that name, or
  else to the item import that binds it (`Module.resolve`);
* stripping: the kept declarations are those reachable from the entry through resolved
  references (`Package.keep`, a worklist closure); `link_mem_iff` proves that a
  declaration is in the result exactly when it is reachable (`Package.Reachable`);
* renaming: every kept declaration, and every reference to it, gets the linked name
  `QName.mangle`, built from the module path and the declaration name.
  `QName.mangle_inj` proves the renaming injective on all qualified names;
* linking fails (`none`) when an entry name is not declared or a kept declaration has a
  reference that does not resolve to a declaration.

Theorems:

* `link_standalone`: for a package with `Layout pkg`, every module, and every list of its
  exported names as the entry, linking succeeds, every exported name of the entry is in
  the result, every declaration in the result has an allowed kind, and every reference in
  the result is the name of a declaration in the result;
* `link_closed` and `link_names_nodup`: whenever linking succeeds, every reference in the
  result resolves to a declaration in the result, and the names in the result are
  distinct;
* `link_eval` and `strip_eval`: whenever linking succeeds, a kept function evaluated by
  its linked name in the stripped result (`evalFn`) returns what its AST returns
  (`FnBody.eval`: `Evidentc.Wgsl.U32FnDef.eval` as a one-word list,
  `Evidentc.Wgsl.ArrayFnDef.eval`, or the words `Evidentc.Wgsl.InPlaceFnDef.run` leaves in
  the array), and what it returns in the unstripped linked package (`Package.linkAll`).

## The packages Evident emits

`Package.ofKernels` turns a list of modules, each a path and a list of functions without
references (`KernelFn`: a name, and its AST), into a package; `ofKernels_layout` proves it satisfies the rule when the paths are distinct and
the function names in each module are distinct.
`emittedPackage` is the package of the kernels the generators emit: the xorshift32 step in
`random/xorshift32`, the chip word and the state after 32 steps in `random/chip_word`,
the xoshiro128++ and xoshiro128** output functions in `random/xoshiro128_output`, the
xoshiro128 state update in `random/xoshiro128_state` (two functions with several result
words: one returns an array, one updates an array in place), one try of a uniform integer
below a bound in `random/bounded_u32` (a function with two result words, which returns an
array), an 8×8 bit pattern tiled over the bytes of an image word, the same restricted to the
channels a mask selects, and the same applied to the selected bytes of one pixel in
`image/tile_pattern`, and the CRC-16 in
`checksum/crc16_ccitt_false`. `emittedPackage_layout` proves that it
satisfies the rule for every function body. The generators print each kernel as WESL
text from the same ASTs; that the printed files are the modules of this package (paths,
names, no imports) is not proven here.

## Limitations and assumptions

* The real `wesl` linker is assumed to link like this model: resolve item imports,
  keep what is reachable, and rename without collisions. This is an assumption, not
  proven; it is to be tested by differential tests between the `wesl` toolchain and this
  model. `QName.mangle` is not the mangling scheme of the WESL specification: the model
  only needs some injective renaming.
* The WGSL AST semantics has no calls between functions, and a function body reads only
  its parameters and local variables (a module-scope `const` it names has no value). So
  the value theorems cover call-free functions: there, a function's value does not depend
  on other declarations, and the theorems show that linking finds the same function under
  its linked name. When the AST gains calls,
  `strip_eval` has to be restated over an environment of functions.
* Left out compared with the WESL specification: `package::`, `super::` and external
  package roots in import paths, `as` aliases, import collections (`import a::{b, c}`),
  importing a module rather than an item, qualified references in bodies such as
  `a::b::f()`, conditional translation (`@if`), visibility annotations, nested module
  paths of more than two segments, and identifier rules (such as reserved words and
  names that start with `__`). WESL allows cyclic imports; this layout rule does not.
  Whether a linked name is a valid WGSL identifier is not checked.
* The rule does not relate a declaration's kind to its AST, nor the name inside its AST
  to its declared name; linking replaces the name inside the AST by the linked name.
* The headers of the files (SPDX, source model, fingerprint) are text around the
  declarations and are not modelled.

This module depends on Lean core and on `Evidentc.Target.Wgsl` only.
-/

namespace Evidentc.Wesl

open Evidentc.Wgsl (U32FnDef FnDef ArrayFnDef InPlaceFnDef)

/-! ## The package model -/

/-- The path of a module, the file `<domain>/<model>.wesl`. -/
structure ModPath where
  domain : String
  model : String
  deriving Repr, DecidableEq

/-- A fully qualified name: a module path and a declaration name. -/
structure QName where
  mod : ModPath
  name : String
  deriving Repr, DecidableEq

inductive DeclKind where
  | fn
  | struct
  | const
  | alias
  /-- A module-scope `var` (a resource binding or private variable): not allowed. -/
  | varBinding
  /-- An entry point (`@compute`, `@vertex`, `@fragment`): not allowed. -/
  | entryPoint
  /-- A pipeline-overridable constant: not allowed. -/
  | override
  deriving Repr, DecidableEq

def DeclKind.allowed : DeclKind → Bool
  | .fn | .struct | .const | .alias => true
  | .varBinding | .entryPoint | .override => false

/-- The AST of a function: in the `u32` subset, or with several result words, returned as an
array or stored back into an array through a pointer. -/
inductive FnBody where
  | u32 (f : U32FnDef)
  | array (f : ArrayFnDef)
  | inPlace (f : InPlaceFnDef)
  deriving Repr, DecidableEq

/-- The name inside the AST. -/
def FnBody.name : FnBody → String
  | .u32 f | .array f | .inPlace f => f.name

/-- The AST with the name `n`. -/
def FnBody.withName (n : String) : FnBody → FnBody
  | .u32 f => .u32 { f with name := n }
  | .array f => .array { f with name := n }
  | .inPlace f => .inPlace { f with name := n }

/-- The words a function returns on `args`: the value of a `u32` function as one word, the
words of a returned array, or, for an update in place, the words it leaves in an array that
holds `args`. -/
def FnBody.eval : FnBody → List (BitVec 32) → Option (List (BitVec 32))
  | .u32 f, args => (f.eval args).map ([·])
  | .array f, args => f.eval args
  | .inPlace f, s => f.run s

/-- The name inside the AST does not change its value. -/
theorem FnBody.eval_withName (n : String) (b : FnBody) (args : List (BitVec 32)) :
    (b.withName n).eval args = b.eval args := by
  cases b <;> rfl

/-- A declaration: its kind, its name, the names its body refers to (unqualified, resolved
in its module), and its AST if it is a function. -/
structure Decl where
  kind : DeclKind
  name : String
  refs : List String
  body : Option FnBody := none
  deriving Repr, DecidableEq

inductive Import where
  /-- `import domain::model::name;`, which binds `name`. -/
  | item (target : QName)
  /-- `import domain::model::*;`: not allowed. -/
  | wildcard (mod : ModPath)
  deriving Repr, DecidableEq

def Import.target? : Import → Option QName
  | .item q => some q
  | .wildcard _ => none

def Import.isWildcard : Import → Bool
  | .item _ => false
  | .wildcard _ => true

structure Module where
  path : ModPath
  decls : List Decl
  imports : List Import
  /-- The exported names, as listed in the manifest. -/
  exports : List String
  deriving Repr, DecidableEq

structure Package where
  modules : List Module
  deriving Repr, DecidableEq

def Module.names (m : Module) : List String := m.decls.map (·.name)

def Module.importTargets (m : Module) : List QName := m.imports.filterMap Import.target?

def Module.importNames (m : Module) : List String := m.importTargets.map (·.name)

/-! ## The layout rule and its checker -/

/-- The rule for one module of `pkg`. -/
def ModuleOk (pkg : Package) (m : Module) : Prop :=
  (∀ d ∈ m.decls, d.kind.allowed = true) ∧
  (∀ i ∈ m.imports, i.isWildcard = false) ∧
  (m.names ++ m.importNames).Nodup ∧
  (∀ e ∈ m.exports, e ∈ m.names) ∧
  (∀ q ∈ m.importTargets,
    q.mod ≠ m.path ∧ ∃ m' ∈ pkg.modules, m'.path = q.mod ∧ q.name ∈ m'.exports) ∧
  (∀ d ∈ m.decls, ∀ r ∈ d.refs, r ∈ m.names ∨ r ∈ m.importNames)

/-- Every module imports only from modules listed after it. -/
def ImportsLater : List Module → Prop
  | [] => True
  | m :: rest => (∀ q ∈ m.importTargets, q.mod ∈ rest.map (·.path)) ∧ ImportsLater rest

def Layout (pkg : Package) : Prop :=
  (pkg.modules.map (·.path)).Nodup ∧ (∀ m ∈ pkg.modules, ModuleOk pkg m) ∧
  ImportsLater pkg.modules

def Module.check (pkg : Package) (m : Module) : Bool :=
  m.decls.all (·.kind.allowed) &&
  m.imports.all (fun i => !i.isWildcard) &&
  decide (m.names ++ m.importNames).Nodup &&
  m.exports.all (fun e => decide (e ∈ m.names)) &&
  m.importTargets.all (fun q => decide (q.mod ≠ m.path) &&
    pkg.modules.any (fun m' => decide (m'.path = q.mod) && decide (q.name ∈ m'.exports))) &&
  m.decls.all (fun d => d.refs.all (fun r => decide (r ∈ m.names) || decide (r ∈ m.importNames)))

def importsLater : List Module → Bool
  | [] => true
  | m :: rest => m.importTargets.all (fun q => decide (q.mod ∈ rest.map (·.path))) &&
    importsLater rest

def checkLayout (pkg : Package) : Bool :=
  decide (pkg.modules.map (·.path)).Nodup && pkg.modules.all (Module.check pkg) &&
  importsLater pkg.modules

/-! The lemmas on `&&`, `||`, `!`, `List.all` and `List.any` that the proofs below rewrite with
are proved here by cases and by evaluation, not taken from Lean's `simp` set, so that the
layout theorems need no axiom beyond `propext` and `Quot.sound`. -/

private theorem band_true : ∀ (a b : Bool), (a && b) = true ↔ a = true ∧ b = true
  | true, true => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | true, false => ⟨fun h => absurd h (by decide), fun h => absurd h.2 (by decide)⟩
  | false, true => ⟨fun h => absurd h (by decide), fun h => absurd h.1 (by decide)⟩
  | false, false => ⟨fun h => absurd h (by decide), fun h => absurd h.1 (by decide)⟩

private theorem bor_true : ∀ (a b : Bool), (a || b) = true ↔ a = true ∨ b = true
  | true, _ => ⟨fun _ => .inl rfl, fun _ => rfl⟩
  | false, true => ⟨fun _ => .inr rfl, fun _ => rfl⟩
  | false, false => ⟨fun h => absurd h (by decide),
      fun h => h.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))⟩

private theorem bnot_true : ∀ (b : Bool), (!b) = true ↔ b = false
  | true => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | false => ⟨fun _ => rfl, fun _ => rfl⟩

private theorem all_true {α : Type} (p : α → Bool) :
    ∀ l : List α, l.all p = true ↔ ∀ x ∈ l, p x = true
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | a :: l => by
    show (p a && l.all p) = true ↔ _
    rw [band_true, all_true p l]
    exact ⟨fun ⟨ha, hl⟩ x hx => match x, hx with
        | _, .head _ => ha
        | x, .tail _ h => hl x h,
      fun h => ⟨h a (.head _), fun x hx => h x (.tail _ hx)⟩⟩

private theorem any_true {α : Type} (p : α → Bool) :
    ∀ l : List α, l.any p = true ↔ ∃ x ∈ l, p x = true
  | [] => ⟨fun h => Bool.false_ne_true ((rfl : ([] : List α).any p = false).symm.trans h),
      fun ⟨_, h, _⟩ => (nomatch h)⟩
  | a :: l => by
    show (p a || l.any p) = true ↔ _
    rw [bor_true, any_true p l]
    exact ⟨fun h => h.elim (fun ha => ⟨a, .head _, ha⟩) (fun ⟨x, hx, h⟩ => ⟨x, .tail _ hx, h⟩),
      fun ⟨x, hx, h⟩ => match x, hx, h with
        | _, .head _, h => .inl h
        | x, .tail _ hx, h => .inr ⟨x, hx, h⟩⟩

theorem Module.check_iff (pkg : Package) (m : Module) : m.check pkg = true ↔ ModuleOk pkg m := by
  simp only [Module.check, ModuleOk, band_true, bor_true, bnot_true, all_true, any_true,
    decide_eq_true_eq, and_assoc]

theorem importsLater_iff : ∀ ms : List Module, importsLater ms = true ↔ ImportsLater ms
  | [] => ⟨fun _ => trivial, fun _ => rfl⟩
  | m :: rest => by
    simp only [importsLater, ImportsLater, band_true, all_true, decide_eq_true_eq,
      importsLater_iff rest]

/-- The checker is sound and complete for the layout rule. -/
theorem checkLayout_iff (pkg : Package) : checkLayout pkg = true ↔ Layout pkg := by
  simp only [checkLayout, Layout, band_true, decide_eq_true_eq, all_true,
    Module.check_iff, importsLater_iff, and_assoc]

instance (pkg : Package) : Decidable (Layout pkg) :=
  decidable_of_iff _ (checkLayout_iff pkg)

/-! ## Acyclic imports -/

/-- A module with path `a` in `ms` imports from the module path `b`. -/
def ImportEdge (ms : List Module) (a b : ModPath) : Prop :=
  ∃ m ∈ ms, m.path = a ∧ ∃ q ∈ m.importTargets, q.mod = b

/-- A nonempty chain of imports from `a` to `c`. -/
inductive ImportPath (ms : List Module) : ModPath → ModPath → Prop
  | edge {a b} : ImportEdge ms a b → ImportPath ms a b
  | cons {a b c} : ImportEdge ms a b → ImportPath ms b c → ImportPath ms a c

def Package.Acyclic (pkg : Package) : Prop := ∀ a, ¬ ImportPath pkg.modules a a

theorem importEdge_target {ms : List Module} (h : ImportsLater ms) {a b : ModPath}
    (e : ImportEdge ms a b) : b ∈ ms.map (·.path) := by
  induction ms with
  | nil => obtain ⟨m, hm, _⟩ := e; cases hm
  | cons m rest ih =>
    obtain ⟨m', hm', hpa, q, hq, rfl⟩ := e
    simp only [List.mem_cons] at hm'
    rcases hm' with rfl | hm'
    · exact List.mem_cons_of_mem _ (h.1 q hq)
    · exact List.mem_cons_of_mem _ (ih h.2 ⟨m', hm', hpa, q, hq, rfl⟩)

/-- An edge from a module path that is not that of a module of `rest` leaves from `m`, so
it ends at a module of `rest`. -/
theorem importEdge_head {m : Module} {rest : List Module} (h : ImportsLater (m :: rest))
    {a b : ModPath} (ha : a ∉ rest.map (·.path)) (e : ImportEdge (m :: rest) a b) :
    b ∈ rest.map (·.path) := by
  obtain ⟨m', hm', rfl, q, hq, rfl⟩ := e
  simp only [List.mem_cons] at hm'
  rcases hm' with rfl | hm'
  · exact h.1 q hq
  · exact absurd (List.mem_map_of_mem hm') ha

theorem importPath_tail {m : Module} {rest : List Module} (h : ImportsLater (m :: rest))
    (hm : m.path ∉ rest.map (·.path)) {a c : ModPath} (p : ImportPath (m :: rest) a c)
    (ha : a ∈ rest.map (·.path)) : ImportPath rest a c ∧ c ∈ rest.map (·.path) := by
  have edge : ∀ {a b}, ImportEdge (m :: rest) a b → a ∈ rest.map (·.path) →
      ImportEdge rest a b := by
    intro a b e ha
    obtain ⟨m', hm', rfl, q, hq, rfl⟩ := e
    simp only [List.mem_cons] at hm'
    rcases hm' with rfl | hm'
    · exact absurd ha hm
    · exact ⟨m', hm', rfl, q, hq, rfl⟩
  induction p with
  | edge e =>
    have e' := edge e ha
    exact ⟨.edge e', importEdge_target h.2 e'⟩
  | cons e _ ih =>
    have e' := edge e ha
    obtain ⟨p', hc⟩ := ih (importEdge_target h.2 e')
    exact ⟨.cons e' p', hc⟩

theorem acyclic_of_importsLater : ∀ {ms : List Module}, (ms.map (·.path)).Nodup →
    ImportsLater ms → ∀ a, ¬ ImportPath ms a a
  | [], _, _, a, p => by
    cases p with
    | edge e => obtain ⟨m, hm, _⟩ := e; cases hm
    | cons e _ => obtain ⟨m, hm, _⟩ := e; cases hm
  | m :: rest, hn, h, a, p => by
    simp only [List.map_cons, List.nodup_cons] at hn
    by_cases ha : a ∈ rest.map (·.path)
    · exact acyclic_of_importsLater hn.2 h.2 a (importPath_tail h hn.1 p ha).1
    · cases p with
      | edge e => exact ha (importEdge_head h ha e)
      | cons e p => exact ha (importPath_tail h hn.1 p (importEdge_head h ha e)).2

/-- The layout rule makes the import graph acyclic. -/
theorem Layout.acyclic {pkg : Package} (h : Layout pkg) : pkg.Acyclic :=
  acyclic_of_importsLater h.1 h.2.2

/-! ## Renaming -/

/-- Escapes `_` as `_1` and ends with `_0`, so that no escaped string is a proper prefix of
another. -/
def escape : List Char → List Char
  | [] => ['_', '0']
  | c :: cs => if c = '_' then '_' :: '1' :: escape cs else c :: escape cs

theorem escape_append_inj : ∀ (a b r s : List Char), escape a ++ r = escape b ++ s →
    a = b ∧ r = s
  | [], [], r, s, h => by simpa [escape] using h
  | [], c :: cs, r, s, h => by
    simp only [escape] at h
    split at h
    · simp at h
    · rename_i hc; simp at h; exact absurd h.1.symm hc
  | c :: cs, [], r, s, h => by
    simp only [escape] at h
    split at h
    · simp at h
    · rename_i hc; simp at h; exact absurd h.1 hc
  | c :: cs, d :: ds, r, s, h => by
    by_cases hc : c = '_' <;> by_cases hd : d = '_'
    · subst hc hd
      simp [escape] at h
      obtain ⟨h1, h2⟩ := escape_append_inj cs ds r s h
      exact ⟨by rw [h1], h2⟩
    · subst hc; simp [escape, hd] at h <;> exact absurd h.1.symm hd
    · subst hd; simp [escape, hc] at h <;> exact absurd h.1 hc
    · simp [escape, hc, hd] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨h1, h2⟩ := escape_append_inj cs ds r s h
      exact ⟨by rw [h1], h2⟩

/-- The linked name: escaped domain, escaped model, then the declaration name. For example
`random/xorshift32` and `xorshift32_step` give `random_0xorshift32_0xorshift32_step`. -/
def QName.mangle (q : QName) : String :=
  String.ofList (escape q.mod.domain.toList ++ escape q.mod.model.toList ++ q.name.toList)

/-- No two qualified names get the same linked name. -/
theorem QName.mangle_inj {q₁ q₂ : QName} (h : q₁.mangle = q₂.mangle) : q₁ = q₂ := by
  obtain ⟨⟨d₁, m₁⟩, n₁⟩ := q₁
  obtain ⟨⟨d₂, m₂⟩, n₂⟩ := q₂
  simp only [QName.mangle, String.ofList_inj, List.append_assoc] at h
  obtain ⟨hd, h⟩ := escape_append_inj _ _ _ _ h
  obtain ⟨hm, hn⟩ := escape_append_inj _ _ _ _ h
  have : d₁ = d₂ := String.ext hd
  have : m₁ = m₂ := String.ext hm
  have : n₁ = n₂ := String.ext hn
  subst_vars; rfl

#guard (QName.mk ⟨"random", "xorshift32"⟩ "xorshift32_step").mangle =
  "random_0xorshift32_0xorshift32_step"

/-! ## Resolution -/

def Package.module? (pkg : Package) (p : ModPath) : Option Module :=
  pkg.modules.find? (fun m => decide (m.path = p))

/-- The module and the declaration a qualified name denotes. -/
def Package.decl? (pkg : Package) (q : QName) : Option (Module × Decl) :=
  (pkg.module? q.mod).bind fun m => (m.decls.find? (fun d => decide (d.name = q.name))).map (m, ·)

def Package.declared (pkg : Package) (q : QName) : Bool := (pkg.decl? q).isSome

/-- A name used in module `m`: the local declaration of that name, or else the item import
that binds it. -/
def Module.resolve (m : Module) (r : String) : Option QName :=
  if r ∈ m.names then some ⟨m.path, r⟩ else m.importTargets.find? (fun q => decide (q.name = r))

/-- The qualified names the declaration `q` refers to. -/
def Package.succ (pkg : Package) (q : QName) : List QName :=
  match pkg.decl? q with
  | some (m, d) => d.refs.filterMap m.resolve
  | none => []

/-- The qualified names of all declarations. -/
def Package.qnames (pkg : Package) : List QName :=
  pkg.modules.flatMap fun m => m.names.map (QName.mk m.path)

theorem Package.decl?_spec {pkg : Package} {q : QName} {m : Module} {d : Decl}
    (h : pkg.decl? q = some (m, d)) :
    m ∈ pkg.modules ∧ m.path = q.mod ∧ d ∈ m.decls ∧ d.name = q.name := by
  simp only [Package.decl?, Package.module?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨m', hm, d', hd, he⟩ := h
  cases he
  exact ⟨List.mem_of_find?_eq_some hm, by simpa using List.find?_some hm,
    List.mem_of_find?_eq_some hd, by simpa using List.find?_some hd⟩

theorem Package.mem_qnames {pkg : Package} {q : QName} :
    q ∈ pkg.qnames ↔ ∃ m ∈ pkg.modules, m.path = q.mod ∧ q.name ∈ m.names := by
  simp only [Package.qnames, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨m, hm, n, hn, rfl⟩; exact ⟨m, hm, rfl, hn⟩
  · rintro ⟨m, hm, hp, hn⟩; exact ⟨m, hm, q.name, hn, by rw [hp]⟩

theorem Package.declared_mem {pkg : Package} {q : QName} (h : pkg.declared q = true) :
    q ∈ pkg.qnames := by
  simp only [Package.declared, Option.isSome_iff_exists] at h
  obtain ⟨⟨m, d⟩, h⟩ := h
  obtain ⟨hm, hp, hd, hn⟩ := Package.decl?_spec h
  exact Package.mem_qnames.2 ⟨m, hm, hp, hn ▸ List.mem_map_of_mem hd⟩

theorem find?_path {ms : List Module} (hn : (ms.map (·.path)).Nodup) {m : Module}
    (hm : m ∈ ms) : ms.find? (fun m' => decide (m'.path = m.path)) = some m := by
  induction ms with
  | nil => cases hm
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [List.find?_cons]
    by_cases hx : x.path = m.path
    · simp only [hx, decide_true]
      rcases List.mem_cons.1 hm with rfl | hm
      · rfl
      · exact absurd (hx ▸ List.mem_map_of_mem hm) hn.1
    · simp only [hx, decide_false]
      rcases List.mem_cons.1 hm with rfl | hm
      · exact absurd rfl hx
      · exact ih hn.2 hm

/-- With distinct module paths, every declared qualified name denotes a declaration. -/
theorem Package.declared_of_mem {pkg : Package} (hn : (pkg.modules.map (·.path)).Nodup)
    {q : QName} (h : q ∈ pkg.qnames) : pkg.declared q = true := by
  obtain ⟨m, hm, hp, hq⟩ := Package.mem_qnames.1 h
  simp only [Package.declared, Package.decl?, Package.module?, ← hp, find?_path hn hm]
  simp only [Module.names, List.mem_map] at hq
  obtain ⟨d, hd, hdn⟩ := hq
  have hf : (m.decls.find? fun d => decide (d.name = q.name)).isSome :=
    List.find?_isSome.2 ⟨d, hd, by simpa using hdn⟩
  revert hf
  cases m.decls.find? (fun d => decide (d.name = q.name)) <;> simp <;> exact ⟨d, hd, hdn⟩

/-! ## Reachability and the closure -/

section Closure

variable {α : Type} [DecidableEq α]

/-- `y` is reachable from `S` through `succ`. -/
inductive Reach (succ : α → List α) (S : List α) : α → Prop
  | base {x} : x ∈ S → Reach succ S x
  | step {x y} : Reach succ S x → y ∈ succ x → Reach succ S y

/-- The number of elements of `u` not in `v`. -/
def unvisited : List α → List α → Nat
  | [], _ => 0
  | x :: u, v => (if x ∈ v then 0 else 1) + unvisited u v

theorem unvisited_le (u v : List α) (q : α) : unvisited u (q :: v) ≤ unvisited u v := by
  induction u with
  | nil => simp [unvisited]
  | cons x u ih =>
    simp only [unvisited]
    have : (if x ∈ q :: v then 0 else 1) ≤ (if x ∈ v then 0 else 1) := by
      by_cases h : x ∈ v
      · simp [h]
      · split <;> simp [h]
    omega

theorem unvisited_lt {u v : List α} {q : α} (hu : q ∈ u) (hv : q ∉ v) :
    unvisited u (q :: v) < unvisited u v := by
  induction u with
  | nil => cases hu
  | cons x u ih =>
    have hle := unvisited_le u v q
    simp only [unvisited]
    by_cases h2 : x = q
    · subst h2; simp [hv]; omega
    · have hu' : q ∈ u := by
        rcases List.mem_cons.1 hu with h | h
        · exact absurd h.symm h2
        · exact h
      have := ih hu'
      have e : (if x ∈ q :: v then 0 else 1) = (if x ∈ v then 0 else 1) := by
        simp [h2]
      omega

/-- The worklist closure: `close succ u v w` adds to the visited list `v` every element of
`u` reachable from the worklist `w` through `succ`, staying inside `u`. -/
def close (succ : α → List α) (u : List α) : List α → List α → List α
  | v, [] => v
  | v, q :: w =>
    if _h : q ∈ u ∧ q ∉ v then close succ u (q :: v) (succ q ++ w) else close succ u v w
termination_by v w => (unvisited u v, w.length)
decreasing_by
  · exact Prod.Lex.left _ _ (unvisited_lt _h.1 _h.2)
  · exact Prod.Lex.right _ (by simp)

variable (succ : α → List α) (u : List α)

theorem close_visited (v w : List α) : ∀ x ∈ v, x ∈ close succ u v w := by
  induction v, w using close.induct succ u with
  | case1 v => intro x hx; rw [close]; exact hx
  | case2 v q w h ih =>
    intro x hx; rw [close, dif_pos h]; exact ih x (List.mem_cons_of_mem _ hx)
  | case3 v q w h ih => intro x hx; rw [close, dif_neg h]; exact ih x hx

theorem close_work (v w : List α) : ∀ x ∈ w, x ∈ u → x ∈ close succ u v w := by
  induction v, w using close.induct succ u with
  | case1 v => intro x hx; cases hx
  | case2 v q w h ih =>
    intro x hx hu
    rw [close, dif_pos h]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact close_visited succ u _ _ x (List.mem_cons_self)
    · exact ih x (List.mem_append_right _ hx) hu
  | case3 v q w h ih =>
    intro x hx hu
    rw [close, dif_neg h]
    rcases List.mem_cons.1 hx with rfl | hx
    · have : x ∈ v := by
        exact Decidable.byContradiction fun hv => h ⟨hu, hv⟩
      exact close_visited succ u _ _ x this
    · exact ih x hx hu

/-- The invariant of the closure: every successor in `u` of a visited element is visited or
in the worklist. -/
def CloseInv (v w : List α) : Prop := ∀ x ∈ v, ∀ y ∈ succ x, y ∈ u → y ∈ v ∨ y ∈ w

theorem close_closed (v w : List α) : CloseInv succ u v w →
    ∀ x ∈ close succ u v w, ∀ y ∈ succ x, y ∈ u → y ∈ close succ u v w := by
  induction v, w using close.induct succ u with
  | case1 v =>
    intro hi
    rw [close]
    intro x hx y hy hu
    rcases hi x hx y hy hu with h | h
    · exact h
    · cases h
  | case2 v q w h ih =>
    intro hi
    rw [close, dif_pos h]
    apply ih
    intro x hx y hy hu
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inr (List.mem_append_left _ hy)
    · rcases hi x hx y hy hu with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inl (List.mem_cons_self)
        · exact Or.inr (List.mem_append_right _ h)
  | case3 v q w h ih =>
    intro hi
    rw [close, dif_neg h]
    apply ih
    intro x hx y hy hu
    rcases hi x hx y hy hu with h' | h'
    · exact Or.inl h'
    · rcases List.mem_cons.1 h' with rfl | h'
      · left; exact Decidable.byContradiction fun hv => h ⟨hu, hv⟩
      · exact Or.inr h'

omit [DecidableEq α] in
theorem reach_cons {q : α} {w : List α} {y : α} (h : Reach succ (succ q ++ w) y) :
    Reach succ (q :: w) y := by
  induction h with
  | base hx =>
    rcases List.mem_append.1 hx with hx | hx
    · exact .step (.base (List.mem_cons_self)) hx
    · exact .base (List.mem_cons_of_mem _ hx)
  | step _ hy ih => exact .step ih hy

omit [DecidableEq α] in
theorem reach_mono {q : α} {w : List α} {y : α} (h : Reach succ w y) :
    Reach succ (q :: w) y := by
  induction h with
  | base hx => exact .base (List.mem_cons_of_mem _ hx)
  | step _ hy ih => exact .step ih hy

theorem close_sound (v w : List α) : ∀ x ∈ close succ u v w,
    x ∈ v ∨ (x ∈ u ∧ Reach succ w x) := by
  induction v, w using close.induct succ u with
  | case1 v => intro x hx; rw [close] at hx; exact Or.inl hx
  | case2 v q w h ih =>
    intro x hx
    rw [close, dif_pos h] at hx
    rcases ih x hx with hx | ⟨hu, hr⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inr ⟨h.1, .base (List.mem_cons_self)⟩
      · exact Or.inl hx
    · exact Or.inr ⟨hu, reach_cons succ hr⟩
  | case3 v q w h ih =>
    intro x hx
    rw [close, dif_neg h] at hx
    rcases ih x hx with hx | ⟨hu, hr⟩
    · exact Or.inl hx
    · exact Or.inr ⟨hu, reach_mono succ hr⟩

theorem close_nodup (v w : List α) : v.Nodup → (close succ u v w).Nodup := by
  induction v, w using close.induct succ u with
  | case1 v => intro hv; rw [close]; exact hv
  | case2 v q w h ih =>
    intro hv; rw [close, dif_pos h]; exact ih (List.nodup_cons.2 ⟨h.2, hv⟩)
  | case3 v q w h ih => intro hv; rw [close, dif_neg h]; exact ih hv

end Closure

/-! ## Linking -/

/-- The declaration `q` is reachable from the entry. -/
def Package.Reachable (pkg : Package) (entry : List QName) (q : QName) : Prop :=
  Reach pkg.succ entry q

/-- The kept declarations: those reachable from the entry. -/
def Package.keep (pkg : Package) (entry : List QName) : List QName :=
  close pkg.succ pkg.qnames [] entry

/-- Every reference of the declaration `q` resolves to a declaration. -/
def Package.refsOk (pkg : Package) (q : QName) : Bool :=
  match pkg.decl? q with
  | some (m, d) => d.refs.all fun r =>
    match m.resolve r with
    | some q' => pkg.declared q'
    | none => false
  | none => false

/-- The declaration `q`, renamed: its name and every reference get their linked names. -/
def Package.linkDecl (pkg : Package) (q : QName) : Option Decl :=
  (pkg.decl? q).map fun p =>
    { kind := p.2.kind, name := q.mangle,
      refs := p.2.refs.filterMap fun r => (p.1.resolve r).map QName.mangle,
      body := p.2.body.map (·.withName q.mangle) }

/-- Link the entry that imports `entry`: the kept declarations, renamed. -/
def Package.link (pkg : Package) (entry : List QName) : Option (List Decl) :=
  if entry.all pkg.declared && (pkg.keep entry).all pkg.refsOk then
    some ((pkg.keep entry).filterMap pkg.linkDecl)
  else none

/-- Every declaration of the package, renamed, without stripping. -/
def Package.linkAll (pkg : Package) : List Decl := pkg.qnames.filterMap pkg.linkDecl

/-- The words of the function named `name` in a linked declaration list (`FnBody.eval`). -/
def evalFn (ds : List Decl) (name : String) (args : List (BitVec 32)) :
    Option (List (BitVec 32)) :=
  (ds.find? fun d => decide (d.name = name)).bind fun d => d.body.bind (·.eval args)

theorem Package.linkDecl_spec {pkg : Package} {q : QName} {D : Decl}
    (h : pkg.linkDecl q = some D) : ∃ m d, pkg.decl? q = some (m, d) ∧
      D = { kind := d.kind, name := q.mangle,
            refs := d.refs.filterMap fun r => (m.resolve r).map QName.mangle,
            body := d.body.map (·.withName q.mangle) } := by
  simp only [Package.linkDecl, Option.map_eq_some_iff] at h
  obtain ⟨⟨m, d⟩, h1, rfl⟩ := h
  exact ⟨m, d, h1, rfl⟩

theorem Package.linkDecl_isSome {pkg : Package} {q : QName} (h : pkg.declared q = true) :
    ∃ D, pkg.linkDecl q = some D := by
  simp only [Package.declared, Option.isSome_iff_exists] at h
  obtain ⟨p, hp⟩ := h
  simp [Package.linkDecl, hp]

theorem Package.refsOk_declared {pkg : Package} {q : QName} (h : pkg.refsOk q = true) :
    pkg.declared q = true := by
  simp only [Package.refsOk] at h
  simp only [Package.declared]
  split at h
  · rename_i h'; simp [h']
  · cases h

theorem Package.refsOk_succ {pkg : Package} {q q' : QName} (h : pkg.refsOk q = true)
    (hq : q' ∈ pkg.succ q) : pkg.declared q' = true := by
  simp only [Package.refsOk] at h
  simp only [Package.succ] at hq
  split at h
  · rename_i m d h'
    simp only [h', List.mem_filterMap] at hq
    obtain ⟨r, hr, hres⟩ := hq
    have := List.all_eq_true.1 h r hr
    simp only [hres] at this
    exact this
  · cases h

/-- Find the linked declaration `q` in a filtered list, by its linked name. -/
theorem find?_linkDecl (pkg : Package) {q : QName} {D : Decl} (hD : pkg.linkDecl q = some D) :
    ∀ L : List QName, q ∈ L →
      (L.filterMap pkg.linkDecl).find? (fun d => decide (d.name = q.mangle)) = some D
  | [], hq => by cases hq
  | q₀ :: L, hq => by
    rw [List.filterMap_cons]
    split
    · rename_i h0
      have : q ∈ L := by
        rcases List.mem_cons.1 hq with rfl | hq
        · rw [hD] at h0; cases h0
        · exact hq
      exact find?_linkDecl pkg hD L this
    · rename_i D₀ h0
      obtain ⟨m, d, _, rfl⟩ := Package.linkDecl_spec h0
      rw [List.find?_cons]
      by_cases he : q₀.mangle = q.mangle
      · have := QName.mangle_inj he
        subst this
        rw [hD] at h0; cases h0
        simp
      · simp only [he, decide_false]
        have : q ∈ L := by
          rcases List.mem_cons.1 hq with rfl | hq
          · exact absurd rfl he
          · exact hq
        exact find?_linkDecl pkg hD L this

theorem Package.link_some {pkg : Package} {entry : List QName} {ds : List Decl}
    (h : pkg.link entry = some ds) :
    (∀ q ∈ entry, pkg.declared q = true) ∧ (∀ q ∈ pkg.keep entry, pkg.refsOk q = true) ∧
      ds = (pkg.keep entry).filterMap pkg.linkDecl := by
  simp only [Package.link] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    cases h
    exact ⟨hc.1, hc.2, rfl⟩
  · cases h

/-- After a successful link, a declaration is kept exactly when it is reachable from the
entry. -/
theorem Package.mem_keep_iff {pkg : Package} {entry : List QName} {ds : List Decl}
    (h : pkg.link entry = some ds) (q : QName) : q ∈ pkg.keep entry ↔ pkg.Reachable entry q := by
  obtain ⟨he, hk, _⟩ := Package.link_some h
  constructor
  · intro hq
    rcases close_sound pkg.succ pkg.qnames [] entry q hq with hq | ⟨_, hr⟩
    · cases hq
    · exact hr
  · intro hr
    induction hr with
    | base hx =>
      exact close_work pkg.succ pkg.qnames [] entry _ hx (Package.declared_mem (he _ hx))
    | step _ hy ih =>
      exact close_closed pkg.succ pkg.qnames [] entry (by intro x hx; cases hx) _ ih _ hy
        (Package.declared_mem (Package.refsOk_succ (hk _ ih) hy))

/-- After a successful link, the result has a declaration with the linked name of `q`
exactly when `q` is reachable from the entry: stripping keeps every reachable declaration
and only those. -/
theorem link_mem_iff {pkg : Package} {entry : List QName} {ds : List Decl}
    (h : pkg.link entry = some ds) (q : QName) :
    (∃ d ∈ ds, d.name = q.mangle) ↔ pkg.Reachable entry q := by
  obtain ⟨_, hk, rfl⟩ := Package.link_some h
  rw [← Package.mem_keep_iff h]
  constructor
  · rintro ⟨d, hd, hn⟩
    obtain ⟨q₀, hq₀, h0⟩ := List.mem_filterMap.1 hd
    obtain ⟨m, d', _, rfl⟩ := Package.linkDecl_spec h0
    exact QName.mangle_inj hn ▸ hq₀
  · intro hq
    obtain ⟨D, hD⟩ := Package.linkDecl_isSome (Package.refsOk_declared (hk q hq))
    refine ⟨D, List.mem_filterMap.2 ⟨q, hq, hD⟩, ?_⟩
    obtain ⟨m, d', _, rfl⟩ := Package.linkDecl_spec hD
    rfl

/-- After a successful link, every reference in the result is the linked name of a
declaration in the result. -/
theorem link_closed {pkg : Package} {entry : List QName} {ds : List Decl}
    (h : pkg.link entry = some ds) : ∀ d ∈ ds, ∀ r ∈ d.refs, ∃ d' ∈ ds, d'.name = r := by
  have hmem := link_mem_iff h
  obtain ⟨_, hk, rfl⟩ := Package.link_some h
  intro d hd r hr
  obtain ⟨q, hq, h0⟩ := List.mem_filterMap.1 hd
  obtain ⟨m, d₀, hdecl, rfl⟩ := Package.linkDecl_spec h0
  simp only [List.mem_filterMap, Option.map_eq_some_iff] at hr
  obtain ⟨r₀, hr₀, q', hres, rfl⟩ := hr
  have hsucc : q' ∈ pkg.succ q := by
    simp only [Package.succ, hdecl, List.mem_filterMap]; exact ⟨r₀, hr₀, hres⟩
  have hreach : pkg.Reachable entry q' :=
    .step ((Package.mem_keep_iff h q).1 hq) hsucc
  exact (hmem q').2 hreach

/-- After a successful link, the names in the result are distinct. -/
theorem link_names_nodup {pkg : Package} {entry : List QName} {ds : List Decl}
    (h : pkg.link entry = some ds) : (ds.map (·.name)).Nodup := by
  obtain ⟨_, _, rfl⟩ := Package.link_some h
  have hn : (pkg.keep entry).Nodup := close_nodup pkg.succ pkg.qnames [] entry List.nodup_nil
  clear h
  generalize pkg.keep entry = L at hn ⊢
  induction L with
  | nil => simp
  | cons q L ih =>
    rw [List.nodup_cons] at hn
    rw [List.filterMap_cons]
    split
    · exact ih hn.2
    · rename_i D hD
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hn.2⟩
      obtain ⟨m, d, _, rfl⟩ := Package.linkDecl_spec hD
      intro hm
      simp only [List.mem_map, List.mem_filterMap] at hm
      obtain ⟨D', ⟨q', hq', hD'⟩, hname⟩ := hm
      obtain ⟨m', d', _, rfl⟩ := Package.linkDecl_spec hD'
      exact hn.1 (QName.mangle_inj hname ▸ hq')

theorem evalFn_linkDecl (pkg : Package) {q : QName} {m : Module} {d : Decl}
    (hd : pkg.decl? q = some (m, d)) (L : List QName) (hq : q ∈ L) (args : List (BitVec 32)) :
    evalFn (L.filterMap pkg.linkDecl) q.mangle args = d.body.bind (·.eval args) := by
  obtain ⟨D, hD⟩ := Package.linkDecl_isSome (pkg := pkg) (q := q) (by simp [Package.declared, hd])
  have e := find?_linkDecl pkg hD L hq
  obtain ⟨m', d', hd', rfl⟩ := Package.linkDecl_spec hD
  rw [hd] at hd'
  cases hd'
  unfold evalFn
  rw [e, Option.bind_some]
  cases d.body with
  | none => rfl
  | some b => exact b.eval_withName q.mangle args

/-- Stripping and renaming do not change the value of a kept function: evaluated by its
linked name in the result of a successful link, a reachable function returns what its AST
returns (`FnBody.eval`). -/
theorem link_eval {pkg : Package} {entry : List QName} {ds : List Decl}
    (h : pkg.link entry = some ds) {q : QName} (hr : pkg.Reachable entry q) {m : Module}
    {d : Decl} (hd : pkg.decl? q = some (m, d)) (args : List (BitVec 32)) :
    evalFn ds q.mangle args = d.body.bind (·.eval args) := by
  have hq := (Package.mem_keep_iff h q).2 hr
  obtain ⟨_, _, rfl⟩ := Package.link_some h
  exact evalFn_linkDecl pkg hd _ hq args

/-- A function evaluated by its linked name returns the same value in the stripped result
of a successful link as in the unstripped linked package. -/
theorem strip_eval {pkg : Package} {entry : List QName} {ds : List Decl}
    (h : pkg.link entry = some ds) {q : QName} (hr : pkg.Reachable entry q)
    (args : List (BitVec 32)) : evalFn ds q.mangle args = evalFn pkg.linkAll q.mangle args := by
  have hq := (Package.mem_keep_iff h q).2 hr
  obtain ⟨_, hk, _⟩ := Package.link_some h
  have hdecl := Package.refsOk_declared (hk q hq)
  simp only [Package.declared, Option.isSome_iff_exists] at hdecl
  obtain ⟨⟨m, d⟩, hd⟩ := hdecl
  rw [link_eval h hr hd, Package.linkAll,
    evalFn_linkDecl pkg hd _ (Package.declared_mem (by simp [Package.declared, hd]))]

/-! ## Standalone linking under the layout rule -/

theorem Package.refsOk_of_layout {pkg : Package} (hl : Layout pkg) {q : QName}
    (hq : q ∈ pkg.qnames) : pkg.refsOk q = true := by
  have hdecl := Package.declared_of_mem hl.1 hq
  simp only [Package.declared, Option.isSome_iff_exists] at hdecl
  obtain ⟨⟨m, d⟩, hd⟩ := hdecl
  obtain ⟨hm, _, hdm, _⟩ := Package.decl?_spec hd
  obtain ⟨_, _, hnd, hex, himp, hrefs⟩ := hl.2.1 m hm
  simp only [Package.refsOk, hd, List.all_eq_true]
  intro r hr
  rcases hrefs d hdm r hr with hloc | himpn
  · simp only [Module.resolve, hloc, if_true]
    exact Package.declared_of_mem hl.1 (Package.mem_qnames.2 ⟨m, hm, rfl, hloc⟩)
  · have hnot : r ∉ m.names := fun hloc =>
      (List.pairwise_append.1 (show List.Pairwise (· ≠ ·) _ from hnd)).2.2 r hloc r himpn rfl
    simp only [Module.importNames, List.mem_map] at himpn
    obtain ⟨q₀, hq₀, rfl⟩ := himpn
    simp only [Module.resolve, hnot, if_false]
    split
    · rename_i q' hf
      have hq' := List.mem_of_find?_eq_some hf
      obtain ⟨_, m', hm', hp, he⟩ := himp q' hq'
      obtain ⟨_, _, _, hex', _, _⟩ := hl.2.1 m' hm'
      exact Package.declared_of_mem hl.1 (Package.mem_qnames.2 ⟨m', hm', hp, hex' _ he⟩)
    · rename_i hf
      have := List.find?_eq_none.1 hf q₀ hq₀
      simp at this

/-- Standalone linking: under the layout rule, an entry that imports any exported names of
any one module links. The result contains those names, every declaration in it has an
allowed kind, and every reference in it is the name of a declaration in it. -/
theorem link_standalone {pkg : Package} (hl : Layout pkg) {m : Module} (hm : m ∈ pkg.modules)
    {names : List String} (hn : ∀ n ∈ names, n ∈ m.exports) :
    ∃ ds, pkg.link (names.map (QName.mk m.path)) = some ds ∧
      (∀ n ∈ names, ∃ d ∈ ds, d.name = (QName.mk m.path n).mangle) ∧
      (∀ d ∈ ds, d.kind.allowed = true) ∧
      (∀ d ∈ ds, ∀ r ∈ d.refs, ∃ d' ∈ ds, d'.name = r) := by
  have hentry : ∀ q ∈ names.map (QName.mk m.path), q ∈ pkg.qnames := by
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨n, hn', rfl⟩ := hq
    exact Package.mem_qnames.2 ⟨m, hm, rfl, (hl.2.1 m hm).2.2.2.1 n (hn n hn')⟩
  have hlink : pkg.link (names.map (QName.mk m.path)) =
      some ((pkg.keep (names.map (QName.mk m.path))).filterMap pkg.linkDecl) := by
    simp only [Package.link, Bool.and_eq_true, List.all_eq_true]
    rw [if_pos]
    refine ⟨fun q hq => Package.declared_of_mem hl.1 (hentry q hq), fun q hq => ?_⟩
    rcases close_sound pkg.succ pkg.qnames [] _ q hq with hq | ⟨hu, _⟩
    · cases hq
    · exact Package.refsOk_of_layout hl hu
  refine ⟨_, hlink, ?_, ?_, link_closed hlink⟩
  · intro n hn'
    refine (link_mem_iff hlink _).2 (.base ?_)
    exact List.mem_map_of_mem hn'
  · intro d hd
    obtain ⟨q, _, h0⟩ := List.mem_filterMap.1 hd
    obtain ⟨m', d', hdecl, rfl⟩ := Package.linkDecl_spec h0
    obtain ⟨hm', _, hd', _⟩ := Package.decl?_spec hdecl
    exact (hl.2.1 m' hm').1 d' hd'

/-! ## The packages Evident emits -/

/-- A function of a kernel module: its name, and its AST. A function without an AST is a
declaration that the value theorems of linking (`link_eval`, `strip_eval`) say nothing
about; the layout rule and the other linking theorems hold for it as for any declaration. -/
structure KernelFn where
  name : String
  body : Option FnBody := none
  deriving Repr, DecidableEq

/-- A function in the `u32` subset, with its AST. -/
def KernelFn.ofU32 (f : U32FnDef) : KernelFn := ⟨f.name, some (.u32 f)⟩

/-- A function that returns an array, with its AST. -/
def KernelFn.ofArray (f : ArrayFnDef) : KernelFn := ⟨f.name, some (.array f)⟩

/-- A function that updates an array through a pointer, with its AST. -/
def KernelFn.ofInPlace (f : InPlaceFnDef) : KernelFn := ⟨f.name, some (.inPlace f)⟩

/-- A function without references to other declarations. -/
def fnDecl (f : KernelFn) : Decl := { kind := .fn, name := f.name, refs := [], body := f.body }

/-- A module of functions, all exported, without imports. -/
def kernelModule (p : ModPath) (fs : List KernelFn) : Module :=
  { path := p, decls := fs.map fnDecl, imports := [], exports := fs.map (·.name) }

def Package.ofKernels (ks : List (ModPath × List KernelFn)) : Package :=
  ⟨ks.map fun k => kernelModule k.1 k.2⟩

/-- A package of kernel modules satisfies the layout rule when the module paths are
distinct and the function names in each module are distinct. -/
theorem ofKernels_layout {ks : List (ModPath × List KernelFn)} (hp : (ks.map (·.1)).Nodup)
    (hn : ∀ k ∈ ks, (k.2.map (·.name)).Nodup) : Layout (Package.ofKernels ks) := by
  have hl : ∀ ms : List Module, (∀ m ∈ ms, m.imports = []) → ImportsLater ms := by
    intro ms h
    induction ms with
    | nil => trivial
    | cons m ms ih =>
      refine ⟨?_, ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')⟩
      intro q hq
      simp [Module.importTargets, h m (List.mem_cons_self)] at hq
  refine ⟨?_, ?_, hl _ ?_⟩
  · simpa [Package.ofKernels, kernelModule, List.map_map, Function.comp_def] using hp
  · intro m hm
    simp only [Package.ofKernels, List.mem_map] at hm
    obtain ⟨k, hk, rfl⟩ := hm
    have hnames : (kernelModule k.1 k.2).names = k.2.map (·.name) := by
      simp [Module.names, kernelModule, fnDecl, List.map_map, Function.comp_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd
      simp only [kernelModule, List.mem_map] at hd
      obtain ⟨f, _, rfl⟩ := hd
      rfl
    · intro i hi; simp [kernelModule] at hi
    · show ((kernelModule k.1 k.2).names ++ (kernelModule k.1 k.2).importNames).Nodup
      rw [hnames]
      simpa [Module.importNames, Module.importTargets, kernelModule] using hn k hk
    · intro e he; rw [hnames]; simpa [kernelModule] using he
    · intro q hq; simp [Module.importTargets, kernelModule] at hq
    · intro d hd r hr
      simp only [kernelModule, List.mem_map] at hd
      obtain ⟨f, _, rfl⟩ := hd
      cases hr
  · intro m hm
    simp only [Package.ofKernels, List.mem_map] at hm
    obtain ⟨k, _, rfl⟩ := hm
    rfl

/-- A one-parameter function as a `u32` function with one parameter. -/
def fnDefToU32 (f : FnDef) : U32FnDef := ⟨f.name, [f.param], f.body, f.result⟩

theorem fnDefToU32_eval (f : FnDef) (a : BitVec 32) : (fnDefToU32 f).eval [a] = f.eval a := by
  simp [fnDefToU32, U32FnDef.eval, FnDef.eval, Wgsl.paramEnv]

/-- The package of the kernels the generators emit, from their WGSL ASTs: the xorshift32
step (`random/xorshift32`), the xorshift32 chip word and the state after 32 steps
(`random/chip_word`), the xoshiro128++ and xoshiro128** output functions
(`random/xoshiro128_output`), the xoshiro128 state update as a function that returns the
next state and as an update in place (`random/xoshiro128_state`), one try of a uniform integer
below a bound (`random/bounded_u32`), an 8×8 bit pattern tiled over the bytes of an image
word, on all channels and on the channels a mask selects, and on the selected bytes of one
pixel (`image/tile_pattern`), and
CRC-16/CCITT-FALSE over a magic and an id
(`checksum/crc16_ccitt_false`). Each declaration gets the name its
generator prints; the generators' ASTs already carry these names (`xorshift32_step`,
`xorshift32_chip_word`, `xorshift32_state32`, `xoshiro128pp_output`, `xoshiro128ss_output`,
`xoshiro128_next`, `xoshiro128_advance`, `bounded_u32_try`, `tile_pattern_word`,
`tile_pattern_masked_word`, `tile_pattern_masked_pixel`, `crc16_ccitt_false_magic_id`), which this library
does not check. The two functions of
`random/xoshiro128_state` (`xoshiro128_next`, `xoshiro128_advance`) return an array and
update an array through a pointer, and the function of `random/bounded_u32`
(`bounded_u32_try`) returns an array. -/
def emittedPackage (step : FnDef) (chipWord state32 plusPlus starStar : U32FnDef)
    (next : ArrayFnDef) (advance : InPlaceFnDef) (tryFn : ArrayFnDef)
    (tile tileMasked tilePixel : U32FnDef) (crc : U32FnDef) : Package :=
  .ofKernels [
    (⟨"random", "xorshift32"⟩, [.ofU32 { (fnDefToU32 step) with name := "xorshift32_step" }]),
    (⟨"random", "chip_word"⟩, [.ofU32 { chipWord with name := "xorshift32_chip_word" },
      .ofU32 { state32 with name := "xorshift32_state32" }]),
    (⟨"random", "xoshiro128_output"⟩, [.ofU32 { plusPlus with name := "xoshiro128pp_output" },
      .ofU32 { starStar with name := "xoshiro128ss_output" }]),
    (⟨"random", "xoshiro128_state"⟩, [.ofArray { next with name := "xoshiro128_next" },
      .ofInPlace { advance with name := "xoshiro128_advance" }]),
    (⟨"random", "bounded_u32"⟩, [.ofArray { tryFn with name := "bounded_u32_try" }]),
    (⟨"image", "tile_pattern"⟩, [.ofU32 { tile with name := "tile_pattern_word" },
      .ofU32 { tileMasked with name := "tile_pattern_masked_word" },
      .ofU32 { tilePixel with name := "tile_pattern_masked_pixel" }]),
    (⟨"checksum", "crc16_ccitt_false"⟩,
      [.ofU32 { crc with name := "crc16_ccitt_false_magic_id" }])]

/-- The emitted package satisfies the layout rule, whatever the function bodies. -/
theorem emittedPackage_layout (step : FnDef) (chipWord state32 plusPlus starStar : U32FnDef)
    (next : ArrayFnDef) (advance : InPlaceFnDef) (tryFn : ArrayFnDef)
    (tile tileMasked tilePixel : U32FnDef) (crc : U32FnDef) :
    Layout (emittedPackage step chipWord state32 plusPlus starStar next advance tryFn tile tileMasked
      tilePixel crc) := by
  apply ofKernels_layout
  · simp only [List.map_cons, List.map_nil]
    decide
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.map_cons, List.map_nil, KernelFn.ofU32, KernelFn.ofArray,
        KernelFn.ofInPlace] <;> decide

/-! ## Tests -/

private def testFn : U32FnDef := ⟨"f", ["a"], [], .var "a"⟩

private def modA : Module :=
  { path := ⟨"d", "a"⟩, decls := [{ kind := .fn, name := "f", refs := ["g"] }],
    imports := [.item ⟨⟨"d", "b"⟩, "g"⟩], exports := ["f"] }

private def modB : Module :=
  { path := ⟨"d", "b"⟩,
    decls := [{ kind := .fn, name := "g", refs := [], body := some (.u32 testFn) },
      { kind := .const, name := "unused", refs := [] }],
    imports := [], exports := ["g"] }

#guard checkLayout ⟨[modA, modB]⟩
-- Dependency order is part of the rule.
#guard !checkLayout ⟨[modB, modA]⟩
-- A wildcard import, an entry point, or an import of an unexported name breaks the rule.
#guard !checkLayout ⟨[{ modA with imports := [.wildcard ⟨"d", "b"⟩] }, modB]⟩
#guard !checkLayout ⟨[{ modA with decls := [{ kind := .entryPoint, name := "f", refs := ["g"] }] },
  modB]⟩
#guard !checkLayout ⟨[modA, { modB with exports := [] }]⟩
-- Linking `d/a::f` keeps `f` and `g`, strips `unused`, and renames the reference.
#guard (Package.link ⟨[modA, modB]⟩ [⟨⟨"d", "a"⟩, "f"⟩]).map (·.map fun d => (d.name, d.refs)) =
  some [("d_0b_0g", []), ("d_0a_0f", ["d_0b_0g"])]
#guard evalFn ((Package.link ⟨[modA, modB]⟩ [⟨⟨"d", "b"⟩, "g"⟩]).getD []) "d_0b_0g" [7] = some [7]
-- A function with several result words keeps its value under its linked name.
private def swapFn : InPlaceFnDef := ⟨"g", "s", ["a", "b"], [], [.var "b", .var "a"]⟩

private def modC : Module :=
  { path := ⟨"d", "c"⟩,
    decls := [{ kind := .fn, name := "g", refs := [], body := some (.inPlace swapFn) }],
    imports := [], exports := ["g"] }

#guard evalFn ((Package.link ⟨[modC]⟩ [⟨⟨"d", "c"⟩, "g"⟩]).getD []) "d_0c_0g" [1, 2] = some [2, 1]

end Evidentc.Wesl
