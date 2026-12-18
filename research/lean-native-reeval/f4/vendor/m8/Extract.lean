import Lean
/-!
# Declaration dependency graph (research prototype; M1 extractor, M8 whole-environment run)

Reads the `Environment` after importing a module and writes, for every constant defined in that
module, its kind, tags and outgoing edges. Two views:

* `kernel`: from `ConstantInfo.type` and `ConstantInfo.value?`. Each constant occurrence is
  classified by its position with `Meta.isProof` / `Meta.isType` (runtime, type or proof), and
  by its target (instance, external, compiletime).
* `lcnf`: from the compiler's LCNF declarations (`Lean.Compiler.LCNF.getDeclAt?`, base and mono
  phases), which Lean stores in the `.olean`. Types and proofs are already erased there.

Nothing is dropped silently: constants whose role is not recognised get role `UNKNOWN`, and a
position that cannot be classified (an exception from `isProof`/`isType`) is recorded as a note
and kept as `runtime` (the conservative choice for reachability).
-/

namespace M8
open Lean Meta

/-- Head constant of the conclusion of a type, after all binders. -/
partial def conclHead (t : Expr) : Expr :=
  match t with
  | .forallE _ _ b _ => conclHead b
  | .mdata _ b => conclHead b
  | e => e.getAppFn

def compileTimeTypes : List Name :=
  [``Lean.ParserDescr, ``Lean.TrailingParserDescr, ``Lean.Macro, ``Lean.Elab.Term.TermElab,
   ``Lean.Elab.Command.CommandElab, ``Lean.Elab.Tactic.Tactic, ``Lean.PrettyPrinter.Delaborator.Delab,
   ``Lean.PrettyPrinter.Unexpander, ``Lean.Parser.Parser, ``Lean.Parser.TrailingParser]

def isCompileTime (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some ci => match conclHead ci.type with
    | .const h _ => compileTimeTypes.contains h
    | _ => false
  | none => false

/-- Target-based classes of an edge. -/
def targetClasses (env : Environment) (n : Name) : List String := Id.run do
  let mut cs : List String := []
  if isInstanceCore env n || isClass env n then cs := cs ++ ["instance"]
  let ext := isExtern env n || (Compiler.getImplementedBy? env n).isSome || isNoncomputable env n ||
    (match env.find? n with | some (.axiomInfo _) => true | _ => false)
  if ext then cs := cs ++ ["external"]
  if isCompileTime env n then cs := cs ++ ["compiletime"]
  return cs

abbrev UseM := StateRefT (Array (Name × String) × Array String) MetaM

def recordUse (n : Name) (pos : String) : UseM Unit :=
  modify fun (us, ns) => (us.push (n, pos), ns)

def note (s : String) : UseM Unit := modify fun (us, ns) => (us, ns.push s)

/-- Classify a subterm's position. Only `runtime` positions are refined. -/
def refine (e : Expr) (pos : String) : UseM String := do
  if pos != "runtime" then return pos
  try
    if (← isProof e) then return "proof"
    if (← isType e) then return "type"
    return "runtime"
  catch ex =>
    note s!"position of {e} not classified ({← ex.toMessageData.toString}); kept as runtime"
    return "runtime"

def binderPos (pos : String) : String := if pos == "proof" then "proof" else "type"

/-- M8: inside a `type` or `proof` position, `visit` never refines again and `binderPos` keeps
the position, so every constant and `proj` structure of the subterm gets that position. This
fold records the same uses without instantiating binders or calling `Meta`. -/
def foldUniform (e : Expr) (pos : String) : UseM Unit :=
  e.forEach fun s => match s with
    | .const n _ => recordUse n pos
    | .proj sn _ _ => recordUse sn pos
    | _ => pure ()

partial def visit (e : Expr) (pos : String) : UseM Unit := do
  let pos ← refine e pos
  if pos == "type" || pos == "proof" then foldUniform e pos else
  match e with
  | .const n _ => recordUse n pos
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    visit f pos
    for a in args do visit a pos
  | .lam n t b bi =>
    visit t (binderPos pos)
    withLocalDecl n bi t fun x => visit (b.instantiate1 x) pos
  | .forallE n t b bi =>
    visit t (binderPos pos)
    withLocalDecl n bi t fun x => visit (b.instantiate1 x) pos
  | .letE n t v b _ =>
    visit t (binderPos pos)
    visit v pos
    withLetDecl n t v fun x => visit (b.instantiate1 x) pos
  | .mdata _ b => visit b pos
  | .proj s _ b =>
    recordUse s pos
    visit b pos
  | .bvar .. | .fvar .. | .mvar .. | .sort .. | .lit .. => pure ()

/-! ## LCNF view -/

/-- Constants used by an LCNF body, and a note for every shape the reader does not interpret
(none is expected in the pure phase; any would be listed, not dropped). -/
abbrev LAcc := NameSet × Array String

open Compiler.LCNF in
partial def lcnfCode (c : Code .pure) (acc : LAcc) : LAcc :=
  match c with
  | .let d k =>
    let acc := match d.value with
      | .const n _ _ _ => (acc.1.insert n, acc.2)
      | .proj s _ _ _ => (acc.1.insert s, acc.2)
      | .lit _ | .erased | .fvar .. => acc
      | _ => (acc.1, acc.2.push "UNKNOWN LCNF let value")
    lcnfCode k acc
  | .fun d k _ => match d with
    | .mk _ _ _ _ v => lcnfCode k (lcnfCode v acc)
  | .jp d k => match d with
    | .mk _ _ _ _ v => lcnfCode k (lcnfCode v acc)
  | .jmp .. | .return .. | .unreach .. => acc
  | .cases cs => match cs with
    | .mk tn _ _ alts => alts.foldl (init := (acc.1.insert tn, acc.2)) fun acc alt => match alt with
      | .alt ctor _ k _ => lcnfCode k (acc.1.insert ctor, acc.2)
      | .default k => lcnfCode k acc
      | .ctorAlt _ k _ => lcnfCode k (acc.1, acc.2.push "UNKNOWN LCNF ctorAlt in pure phase")
  | _ => (acc.1, acc.2.push "UNKNOWN LCNF code shape")

open Compiler.LCNF in
def lcnfUses (n : Name) (phase : Phase) : CoreM (Option (Except String LAcc)) := do
  match phase with
  | .base => match (← getDeclAt? n .base) with
    | none => return none
    | some d => match d.value with
      | .code c => return some (.ok (lcnfCode c ({}, #[])))
      | .extern _ => return some (.error "extern")
  | .mono => match (← getDeclAt? n .mono) with
    | none => return none
    | some d => match d.value with
      | .code c => return some (.ok (lcnfCode c ({}, #[])))
      | .extern _ => return some (.error "extern")
  | .impure => return none

open Compiler.LCNF in
/-- The pretty-printed base-phase LCNF declaration (for checking what was inlined). -/
def lcnfDump (n : Name) : CoreM String := do
  match (← getDeclAt? n .base) with
  | none => return s!"{n}: no base LCNF declaration"
  | some d => return toString (← ppDecl' d .base)

/-! ## Nodes -/

def kindOf : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor"
  | .recInfo _ => "recursor" | .quotInfo _ => "quot"

def auxSuffixes : List String :=
  ["inj", "injEq", "sizeOf_spec", "ctorIdx", "eq_def", "_sunfold", "_unary", "_binary",
   "_mutual", "_unsafe_rec", "below", "brecOn", "binductionOn", "ibelow", "recOn", "casesOn",
   "noConfusionType", "noConfusion", "_sizeOf_1", "_sizeOf_inst", "induct", "mutual_induct", "toCtorIdx", "ofNat", "toNat", "noConfusion_eq"]

def isNumbered (s pfx : String) : Bool :=
  s.startsWith pfx && (s.drop pfx.length).all Char.isDigit && s.length > pfx.length

/-- Tags and role of a constant. Role: `user`, `aux:<why>`, `compiletime`, `init` or `UNKNOWN`. -/
def tagsOf (n : Name) (ci : ConstantInfo) : MetaM (List String × String) := do
  let env ← getEnv
  let mut tags : List String := []
  if isInstanceCore env n then tags := tags ++ ["instance"]
  if isClass env n then tags := tags ++ ["class"]
  if isStructure env n then tags := tags ++ ["structure"]
  if (env.getProjectionFnInfo? n).isSome then tags := tags ++ ["projection"]
  if isExtern env n then tags := tags ++ ["extern"]
  if let some impl := Compiler.getImplementedBy? env n then tags := tags ++ [s!"implemented_by={impl}"]
  if isNoncomputable env n then tags := tags ++ ["noncomputable"]
  if ci.isUnsafe then tags := tags ++ ["unsafe"]
  if ci.isPartial then tags := tags ++ ["partial"]
  if isMatcherCore env n then tags := tags ++ ["matcher"]
  if isAuxRecursor env n then tags := tags ++ ["auxrec"]
  if isNoConfusion env n then tags := tags ++ ["noconfusion"]
  if let some f := getInitFnNameFor? env n then tags := tags ++ [s!"init={f}"]
  if isCompileTime env n then tags := tags ++ ["compiletime"]
  let isPropFamily ← (do
    let t ← forallTelescopeReducing ci.type fun _ b => whnf b
    pure (t == .sort .zero)) <|> pure false
  if isPropFamily then tags := tags ++ ["prop"]
  let proofValued ← (isProp ci.type) <|> pure false
  if proofValued then tags := tags ++ ["proofvalued"]
  let last := match n with | .str _ s => s | _ => ""
  let role :=
    if isCompileTime env n then "compiletime"
    else if (getInitFnNameFor? env n).isSome then "init"
    else if isMatcherCore env n then "aux:matcher"
    else if isAuxRecursor env n || isNoConfusion env n then "aux:recursor"
    else if ci matches .recInfo _ then "aux:recursor"
    else if (env.getProjectionFnInfo? n).isSome then "aux:projection"
    else if ci matches .ctorInfo _ then "aux:constructor"
    else if auxSuffixes.contains last || isNumbered last "eq_" || isNumbered last "proof_" ||
        isNumbered last "match_" || isNumbered last "_sizeOf_" then s!"aux:{last}"
    else if n.isInternal then "UNKNOWN"
    else "user"
  return (tags, role)

/-! ## JSON -/

def esc (s : String) : String := Json.compress (toJson s)

def edgeJson (src dst : Name) (classes : List String) : String :=
  s!"\{\"src\":{esc src.toString},\"dst\":{esc dst.toString},\"classes\":{Json.compress (toJson classes)}}"

/-- Merge position classes and target classes for every target of `uses`. -/
def mergeUses (env : Environment) (uses : Array (Name × String)) : Std.HashMap Name (List String) :=
  uses.foldl (init := {}) fun m (t, pos) =>
    let old := m.getD t []
    let new := (if old.contains pos then old else old ++ [pos])
    let new := (targetClasses env t).foldl (fun acc c => if acc.contains c then acc else acc ++ [c]) new
    m.insert t new

/-- One line of JSON per node. -/
def extractModule (mod : Name) : MetaM (Array String) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? mod | throwError "module {mod} not loaded"
  let names := (env.header.moduleData[idx.toNat]!).constNames
  let mut out : Array String := #[]
  for n in names do
    let some ci := env.find? n | out := out.push s!"\{\"node\":{esc n.toString},\"kind\":\"UNKNOWN\",\"note\":\"not found\"}"; continue
    let (tags, role) ← tagsOf n ci
    -- kernel view
    let ((), (tyUses, tyNotes)) ← (visit ci.type "type").run (#[], #[])
    let thm := ci matches .thmInfo _
    let replaced := isExtern env n || (Compiler.getImplementedBy? env n).isSome
    let valPos := if thm then "proof" else if replaced then "reference" else "runtime"
    let (valUses, valNotes) ← match ci.value? (allowOpaque := true) with
      | some v => do let ((), r) ← (visit v valPos).run (#[], #[]); pure r
      | none => pure (#[], #[])
    let tyUses := if thm then tyUses.map (fun (t, _) => (t, "proof")) else tyUses
    let mut uses := tyUses ++ valUses
    if let some impl := Compiler.getImplementedBy? env n then uses := uses.push (impl, "runtime")
    if let some f := getInitFnNameFor? env n then uses := uses.push (f, "runtime")
    let merged := mergeUses env uses
    let kedges := merged.toList.map fun (t, cs) => edgeJson n t cs
    -- LCNF view
    let base ← lcnfUses n .base
    let mono ← lcnfUses n .mono
    let showL : Option (Except String LAcc) → String
      | none => "null"
      | some (.error e) => esc e
      | some (.ok s) => Json.compress (toJson (s.1.toList.map toString))
    let lnotes : Option (Except String LAcc) → Array String
      | some (.ok s) => s.2
      | _ => #[]
    let notes := tyNotes ++ valNotes ++ lnotes base ++ lnotes mono
    out := out.push (s!"\{\"node\":{esc n.toString},\"kind\":{esc (kindOf ci)},\"role\":{esc role}," ++
      s!"\"tags\":{Json.compress (toJson tags)},\"kernel\":[{",".intercalate kedges}]," ++
      s!"\"lcnf_base\":{showL base},\"lcnf_mono\":{showL mono},\"notes\":{Json.compress (toJson notes.toList)}}")
  return out

end M8
