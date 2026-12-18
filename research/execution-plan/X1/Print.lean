import M1.Extract
/-!
# Layout-free Rust and WGSL templates (X1, research only; adapted from M3)

X1 additions: (1) Rust: `Except e a` as `Result<a, e>`, `ite (a = b)` as `if`, `Except.ok/error` as
`Ok/Err`; (2) a WGSL printer for the same fragment restricted to `u32`, no `let`, no `ite`, no
structures (anything else is refused with the term); (3) a fixed-shape pipeline reader
(`Except.map g (Array.mapM v xs)` with `g ys = Array.map f_n (... (Array.map f_1 ys))`), whose stages are
returned as JSON. Original M3 header follows.

# Layout-free Rust templates (M3/M4, research only)

Adapted copy of `m1/M1/RustPrint.lean`. NOT the Evidentc compiler: nothing here is proven, and
none of Evidentc's lowering guarantees apply to its output.

Difference from M2: a template does not know where it will be placed. Its own name, its
visibility, field visibility and every reference to another declaration of the module are
placeholders, filled in by the layout step (`tools/m3gen.py`):

* `@@self@@` own Rust name, `@@vis@@` / `@@fvis@@` visibility of the item / of the fields,
* `@@fn:<Lean name>@@` a call, `@@ty:<Lean name>@@` a structure type or constructor.

Fragment (as M2): `BitVec 32` as `u32`, structures of the module whose fields are in the fragment,
`^^^ &&& ||| + - *`, shifts by closed literals, literals, `let`, calls, constructors, projections.
Everything else is refused with an error naming the term.

Graph (as M2): kernel view, local edges classified by `M1.visit`; in addition, init edges
(`getInitFnNameFor?`) are added, which `RustPrint.loadNodes` lacked (review finding 3).
-/

namespace X1
open Lean Meta M1

def bv32 : Expr := mkApp (mkConst ``BitVec) (mkNatLit 32)

structure Ctx where
  mod : Name
  wgsl : Bool := false
  structs : List Name
  vars : List (FVarId × String) := []

abbrev PM := ReaderT Ctx (StateRefT Nat MetaM)

def snake (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    if c.isUpper then
      if !out.isEmpty && !out.endsWith "_" then out := out.push '_'
      out := out.push c.toLower
    else if c.isAlphanum then out := out.push c
    else out := out.push '_'
  return out

def fresh (base : String) : PM String := do
  let k ← get; set (k + 1)
  let b := snake base
  let b := if b.isEmpty || !b.front.isAlpha then "v" else b
  return s!"{b}_{k}"

partial def rustType (t : Expr) : PM String := do
  let t ← whnfR t
  if (← withNewMCtxDepth (isDefEq t bv32)) then return "u32"
  if (← read).wgsl then throwError "type {t} is outside the WGSL fragment (u32 only)"
  if t.isAppOfArity ``Except 2 then
    return s!"Result<{← rustType (t.getArg! 1)}, {← rustType (t.getArg! 0)}>"
  match t.getAppFn with
  | .const n _ => if (← read).structs.contains n then return s!"@@ty:{n}@@"
                  else throwError "type {t} is outside the printed fragment"
  | _ => throwError "type {t} is outside the printed fragment"

/-- Drop one pair of parentheses around the whole string (rustc's `unused_parens` lint). -/
def unparen (s : String) : String := Id.run do
  if !(s.startsWith "(" && s.endsWith ")") then return s
  let cs := s.toList
  let mut depth : Int := 0
  let mut i := 0
  for c in cs do
    if c == '(' then depth := depth + 1
    if c == ')' then depth := depth - 1
    if depth == 0 && i < cs.length - 1 then return s
    i := i + 1
  return String.ofList ((cs.drop 1).take (cs.length - 2))

partial def natLit? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => if e.isAppOfArity ``OfNat.ofNat 3 then natLit? (e.getArg! 1) else none

def binOps : List (Name × String) :=
  [(``HXor.hXor, "^"), (``HAnd.hAnd, "&"), (``HOr.hOr, "|")]
def wrapOps : List (Name × String) :=
  [(``HAdd.hAdd, "wrapping_add"), (``HSub.hSub, "wrapping_sub"), (``HMul.hMul, "wrapping_mul")]

partial def expr (e : Expr) : PM String := do
  let ctx ← read
  let env ← getEnv
  match e with
  | .mdata _ b => expr b
  | .fvar id => match ctx.vars.lookup id with
    | some s => return s
    | none => throwError "unknown local {e}"
  | .letE n t v b _ =>
    if ctx.wgsl then throwError "let is outside the WGSL fragment: {e}"
    let ty ← rustType t
    let vs ← expr v
    let x ← fresh n.toString
    withLetDecl n t v fun fv => do
      let bs ← withReader (fun c => { c with vars := (fv.fvarId!, x) :: c.vars }) (expr (b.instantiate1 fv))
      return s!"\{ let {x}: {ty} = {unparen vs}; {unparen bs} }"
  | .proj s i b =>
    if ctx.wgsl then throwError "projection is outside the WGSL fragment: {e}"
    let some info := getStructureInfo? env s | throwError "projection of non-structure {s}"
    let f := info.fieldNames[i]!
    return s!"({← expr b}).{snake f.toString}"
  | _ =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let some n := f.constName? | throwError "unsupported term {e}"
    if let some op := binOps.lookup n then
      if args.size == 6 then return s!"({← expr args[4]!} {op} {← expr args[5]!})"
    if let some op := wrapOps.lookup n then
      if ctx.wgsl && args.size == 6 then
        -- WGSL u32 + - * wrap at run time (shader-creation error only for constant expressions)
        let sym := if n == ``HAdd.hAdd then "+" else if n == ``HSub.hSub then "-" else "*"
        return s!"({← expr args[4]!} {sym} {← expr args[5]!})"
      -- post-hoc fix (M4 run 2): no parentheses around the whole method argument (unused_parens)
      if args.size == 6 then return s!"({← expr args[4]!}).{op}({unparen (← expr args[5]!)})"
    if (n == ``HShiftLeft.hShiftLeft || n == ``HShiftRight.hShiftRight) && args.size == 6 then
      let some k := natLit? args[5]! | throwError "shift amount {args[5]!} is not a closed Nat literal"
      let op := if n == ``HShiftLeft.hShiftLeft then "<<" else ">>"
      let kt := if ctx.wgsl then s!"{k}u" else s!"{k}"
      if k < 32 then return s!"({← expr args[4]!} {op} {kt})" else return (if ctx.wgsl then "0u" else "0u32")
    if n == ``OfNat.ofNat && args.size == 3 then
      if (← withNewMCtxDepth (isDefEq args[0]! bv32)) then
        let some k := natLit? args[1]! | throwError "literal {e} is not closed"
        return if ctx.wgsl then s!"{k % 2^32}u" else s!"{k % 2^32}u32"
    if n == ``ite && args.size == 5 && !ctx.wgsl then
      let c := args[1]!
      if c.isAppOfArity ``Eq 3 then
        return s!"if {← expr (c.getArg! 1)} == {← expr (c.getArg! 2)} \{ {unparen (← expr args[3]!)} } else \{ {unparen (← expr args[4]!)} }"
      throwError "condition {c} is outside the printed fragment"
    if (n == ``Except.ok || n == ``Except.error) && args.size == 3 && !ctx.wgsl then
      return s!"{if n == ``Except.ok then "Ok" else "Err"}({unparen (← expr args[2]!)})"
    if ctx.wgsl then
      if env.getModuleIdxFor? n == env.getModuleIdx? ctx.mod then
        if let some (.defnInfo _) := env.find? n then
          let as ← args.toList.mapM expr
          return s!"@@fn:{n}@@({", ".intercalate (as.map unparen)})"
      throwError "constant {n} (in {e}) is outside the WGSL fragment"
    if let some pinfo := env.getProjectionFnInfo? n then
      if let some (.ctorInfo cv) := env.find? pinfo.ctorName then
        if ctx.structs.contains cv.induct && args.size == pinfo.numParams + 1 then
          let field := match n with | .str _ s => s | _ => n.toString
          return s!"({← expr args[pinfo.numParams]!}).{snake field}"
    if let some (.ctorInfo cv) := env.find? n then
      if ctx.structs.contains cv.induct then
        let some info := getStructureInfo? env cv.induct | throwError "not a structure {cv.induct}"
        let fs ← (info.fieldNames.toList.zip (args.toList.drop cv.numParams)).mapM fun (fld, a) => do
          return s!"{snake fld.toString}: {← expr a}"
        return s!"@@ty:{cv.induct}@@ \{ {", ".intercalate fs} }"
    if env.getModuleIdxFor? n == env.getModuleIdx? ctx.mod then
      if let some (.defnInfo _) := env.find? n then
        let as ← args.toList.mapM expr
        return s!"@@fn:{n}@@({", ".intercalate as})"
    throwError "constant {n} (in {e}) is outside the printed fragment"

def printDef (n : Name) (ci : ConstantInfo) : PM String := do
  let some v := ci.value? | throwError "{n} has no value"
  lambdaTelescope v fun xs body => do
    let mut ps : Array String := #[]
    let mut vars : List (FVarId × String) := []
    for x in xs do
      let d ← x.fvarId!.getDecl
      let nm ← fresh d.userName.toString
      ps := ps.push s!"{nm}: {← rustType d.type}"
      vars := (x.fvarId!, nm) :: vars
    let ret ← rustType (← inferType body)
    let b ← withReader (fun c => { c with vars := vars ++ c.vars }) (expr body)
    if (← read).wgsl then
      return s!"fn @@self@@({", ".intercalate ps.toList}) -> {ret} \{\n    return {unparen b};\n}\n"
    return s!"@@vis@@fn @@self@@({", ".intercalate ps.toList}) -> {ret} \{\n    {unparen b}\n}\n"

/-- Fixed-shape pipeline reader (see header). Stages: `[op, fn, [param indices of extra args]]`. -/
partial def readMaps (ps : Array Expr) (y : Expr) (e : Expr) : MetaM (List Json) := do
  if e == y then return []
  if e.isAppOfArity ``Array.map 4 then
    let inner ← readMaps ps y (e.getArg! 3)
    let f := e.getArg! 2
    let (fn, extra) ← stageFn ps f
    return inner ++ [Json.arr #[toJson "map", toJson fn.toString, toJson extra]]
  throwError "pipeline shape not recognised at {e}"
where
  stageFn (ps : Array Expr) (f : Expr) : MetaM (Name × List Nat) := do
    match f with
    | .const n _ => return (n, [])
    | .lam _ _ b _ =>
      let fn := b.getAppFn
      let args := b.getAppArgs
      let some n := fn.constName? | throwError "stage {f} is not a constant applied to arguments"
      unless args.size ≥ 1 && args[0]! == .bvar 0 do throwError "stage {f}: first argument is not the element"
      let mut idx : List Nat := []
      for a in args.toList.drop 1 do
        match ps.findIdx? (· == a) with
        | some i => idx := idx ++ [i]
        | none => throwError "stage {f}: extra argument {a} is not a pipeline parameter"
      return (n, idx)
    | _ => throwError "stage {f} is not a constant or a lambda"

def readPipeline (ci : ConstantInfo) : MetaM Json := do
  let some v := ci.value? | throwError "no value"
  lambdaTelescope v fun xs body => do
    unless body.isAppOfArity ``Except.map 5 do throwError "not Except.map"
    let src := body.getArg! 4
    unless src.isAppOfArity ``Array.mapM 6 do throwError "source is not Array.mapM"
    let some vn := (src.getArg! 4).constName? | throwError "mapM function is not a constant"
    unless xs.size ≥ 1 && src.getArg! 5 == xs[0]! do throwError "mapM is not over the first parameter"
    let g := body.getArg! 3
    let stages ← match g with
      | .lam n t b _ => withLocalDeclD n t fun y => readMaps xs y (b.instantiate1 y)
      | _ => throwError "Except.map function is not a lambda"
    let mut params : Array Json := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let ty ← whnfR d.type
      let tyS := if (← withNewMCtxDepth (isDefEq ty bv32)) then "u32" else
        if ty.isAppOfArity ``Array 1 then "array_u32" else "other"
      params := params.push (Json.arr #[toJson d.userName.toString, toJson tyS])
    let all := [Json.arr #[toJson "mapM", toJson vn.toString, toJson ([] : List Nat)]] ++ stages
    return Json.mkObj [("params", Json.arr params), ("stages", Json.arr all.toArray)]

def printStruct (n : Name) : PM String := do
  let env ← getEnv
  let some info := getStructureInfo? env n | throwError "{n} is not a structure"
  let some (.inductInfo iv) := env.find? n | throwError "{n} is not an inductive"
  let some ctor := iv.ctors.head? | throwError "{n} has no constructor"
  let some cci := env.find? ctor | throwError "missing {ctor}"
  forallTelescope cci.type fun xs _ => do
    let mut fs : Array String := #[]
    for (x, f) in xs.toList.drop iv.numParams |>.zip info.fieldNames.toList do
      fs := fs.push s!"    @@fvis@@{snake f.toString}: {← rustType (← inferType x)},"
    return s!"#[derive(Clone, Copy, Debug, PartialEq, Eq)]\n@@vis@@struct @@self@@ \{\n{"\n".intercalate fs.toList}\n}\n"

/-- Follow an edge for the closure? (unchanged from M2) -/
def follows (erasedTargets : Name → Bool) (dst : Name) (cs : List String) : Bool :=
  cs.contains "runtime" || (cs.contains "type" && !erasedTargets dst)

def isStruct (env : Environment) (n : Name) : Bool := isStructure env n && !isClass env n

/-- One JSON object per constant of `mod`. Templates are printed for structures and for
definitions whose role is `user` or `UNKNOWN` (private names), restricted to `only` if given. -/
def dump (mod : Name) (only : Option (List Name)) : MetaM (Array Json) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? mod | throwError "module {mod} not loaded"
  let names := (env.header.moduleData[idx.toNat]!).constNames
  let structs := names.toList.filter (isStruct env)
  -- first pass: tags (needed for `follows`)
  let mut tagMap : Std.HashMap Name (List String × String) := {}
  for n in names do
    if let some ci := env.find? n then tagMap := tagMap.insert n (← tagsOf n ci)
  let erased (d : Name) : Bool := match tagMap.get? d, env.find? d with
    | some (tags, _), some ci => tags.contains "prop" || tags.contains "proofvalued" || (ci matches .thmInfo _)
    | _, _ => true
  let mut out : Array Json := #[]
  for n in names do
    let some ci := env.find? n | out := out.push (Json.mkObj [("name", toJson n.toString), ("kind", "UNKNOWN")]); continue
    let (tags, role) := tagMap.getD n ([], "UNKNOWN")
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
    let locs := (merged.toList.filter fun (t, _) => names.contains t).toArray.qsort (fun a b => a.1.toString < b.1.toString)
    let edges := locs.map fun (t, cs) => Json.arr #[toJson t.toString, toJson cs, toJson (follows erased t cs)]
    let isS := isStruct env n
    let ctor : Option Name := match ci with
      | .inductInfo iv => if isS then iv.ctors.head? else none
      | _ => none
    let wanted := isS || ((ci matches .defnInfo _) && (role == "user" || role == "UNKNOWN") &&
      !tags.contains "prop" && !tags.contains "proofvalued" && !tags.contains "noncomputable")
    let selected := wanted && (only.map (·.contains n)).getD true
    let ctx : Ctx := { mod, structs }
    let (item, err) ← if !selected then pure (Json.null, Json.null) else
      try
        let t ← (if isS then printStruct n else printDef n ci).run ctx |>.run' 0
        pure (toJson t, Json.null)
      catch ex => pure (Json.null, toJson (← ex.toMessageData.toString))
    let (wg, wgErr) ← if !(selected && !isS) then pure (Json.null, Json.null) else
      try
        let t ← (printDef n ci).run { ctx with wgsl := true } |>.run' 0
        pure (toJson t, Json.null)
      catch ex => pure (Json.null, toJson (← ex.toMessageData.toString))
    let pipe ← if !(selected && !isS) then pure Json.null else
      try readPipeline ci catch _ => pure Json.null
    let user := (privateToUserName? n).getD n
    let valStr := match ci.value? (allowOpaque := true) with | some v => toJson (toString v) | none => Json.null
    out := out.push (Json.mkObj [
      ("name", toJson n.toString), ("user", toJson user.toString), ("private", toJson (isPrivateName n)),
      ("kind", toJson (kindOf ci)), ("role", toJson role), ("tags", toJson tags),
      ("struct", toJson isS), ("ctor", toJson (ctor.map toString)), ("template_candidate", toJson wanted),
      ("edges", Json.arr edges), ("fp_type", toJson (toString ci.type)), ("fp_value", valStr),
      ("item", item), ("item_error", err), ("wgsl", wg), ("wgsl_error", wgErr), ("pipeline", pipe), ("notes", toJson (tyNotes ++ valNotes).toList)])
  return out

end X1
