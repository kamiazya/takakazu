import Evidentc.Realization.Evidence.Axioms

/-!
# Evidence: the mark scan

`markScan roots` walks every constant reached from `roots` (`reached`) and lists the
substitution marks of those it scans (`scanned`: every constant outside the core library,
`coreModules`): `@[implemented_by]` other than a generated `ctorIdx` (`generatedCtorIdx`),
`@[extern]`, an `opaque` other than a trusted partial (`trustedPartial`), and a `@[csimp]`
replacement whose theorem depends on an axiom outside `standardAxioms`. What it accepts, and
what that rests on, is set out in `Evidentc.Realization.Evidence.Gate`, which runs it.
-/

namespace Evidentc.Realization.Evidence

open Lean Meta

/-- Every constant reached from `roots` through the types and values of constants. -/
def reached (env : Environment) (roots : List Name) : Option (Array Name) := Id.run do
  let csimp := Compiler.CSimp.ext.getState env
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  let mut out := #[]
  let mut fuel := 1000000
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => return some out
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      out := out.push n
      if let some info := env.find? n then
        let used := info.type.getUsedConstants ++ (info.value?.map (·.getUsedConstants)).getD #[]
        todo := used.toList ++ todo
      -- What compiled code runs in place of `n`: the constants of its csimp theorem's type,
      -- and its `@[implemented_by]` target (so a generated `ctorIdx._impl` is scanned too).
      if let some e := csimp.map.find? n then
        if let some thm := env.find? e.thmName then
          todo := thm.type.getUsedConstants.toList ++ todo
      if let some target := Compiler.implementedByAttr.getParam? env n then
        todo := target :: todo
  -- The limit was reached before the walk ended: no partial closure is returned.
  return none

/-- **The modules of the core library**, among the modules of `names`: a module under `Init`,
`Std` or `Lean` whose `.olean`, found on the search path as an import finds it, lies under the
toolchain's own library directory. A module whose file is not found there, or whose path
cannot be read, is not in the set, and is scanned. -/
def coreModules (env : Environment) (names : Array Name) : IO (Std.HashSet Nat) := do
  let lib ← IO.FS.realPath (← getLibDir (← getBuildDir))
  let sp ← searchPathRef.get
  let mut seen : Std.HashSet Nat := {}
  let mut core : Std.HashSet Nat := {}
  for n in names do
    let some idx := env.getModuleIdxFor? n | continue
    if seen.contains idx.toNat then continue
    seen := seen.insert idx.toNat
    let m := env.header.moduleNames[idx.toNat]!
    let root := m.getRoot
    unless root == `Init || root == `Std || root == `Lean do continue
    try
      let some p ← sp.findWithExt "olean" m | continue
      let rp ← IO.FS.realPath p
      if rp.toString.startsWith (lib.toString ++ "/") then core := core.insert idx.toNat
    catch _ => pure ()
  return core

/-- A constant whose substitution marks are scanned: every constant except those declared in a
module of `core`, whichever module declares it, with or without a declaration range. -/
def scanned (env : Environment) (core : Std.HashSet Nat) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some idx => !core.contains idx.toNat

/-- The type, the value and the `_impl` value Lean's `mkCtorIdx` builds for an inductive with
more than one constructor (`Lean/Meta/Constructions/CtorIdx.lean` of the toolchain, rebuilt
step by step without adding a declaration). -/
def expectedCtorIdx (indName : Name) : MetaM (Option (Expr × Expr × Expr)) := do
  let some (.inductInfo info) := (← getEnv).find? indName | return none
  unless info.numCtors > 1 do return none
  let casesOnName := mkCasesOnName indName
  let us := info.levelParams.map mkLevelParam
  forallBoundedTelescope info.type (info.numParams + info.numIndices) fun xs _ => do
  withImplicitBinderInfos xs do
    let params : Array Expr := xs[:info.numParams]
    let indices : Array Expr := xs[info.numParams:]
    let indType := mkAppN (Lean.mkConst indName us) xs
    let natType := Lean.mkConst ``Nat
    let declType ← mkForallFVars xs (← mkArrow indType natType)
    let declValue ← withLocalDeclD `x indType fun x => do
      let motive ← mkLambdaFVars (indices.push x) natType
      let mut value := Lean.mkConst casesOnName (Level.one :: us)
      value := mkAppN value params
      value := mkApp value motive
      value := mkAppN value indices
      value := mkApp value x
      for c in info.ctors do
        let cInfo ← getConstInfoCtor c
        let cType ← instantiateForall cInfo.type params
        let alt ← forallBoundedTelescope cType cInfo.numFields fun ys _ =>
          mkLambdaFVars ys <| mkRawNatLit cInfo.cidx
        value := mkApp value alt
      mkLambdaFVars (xs.push x) value
    let implValue ← forallTelescope declType fun args _ => do
      let discr := args[args.size - 1]!
      let ty ← inferType discr
      mkLambdaFVars args (mkApp2 (Lean.mkConst ``getObjTagNat [← getLevel ty]) ty discr)
    return some (declType, declValue, implValue)

/-- **The `ctorIdx` Lean generates for an inductive `T`**: `n` is `T.ctorIdx`, its type and
value are equal (`==` on `Expr`) to what `mkCtorIdx` builds for `T` (`expectedCtorIdx`), its
`@[implemented_by]` target is `n._impl`, and `n._impl` is an unsafe definition of the same type
whose value is equal to the one `mkCtorIdx` builds (`getObjTagNat` of the argument) and which
carries no `@[implemented_by]`, `@[extern]` or `@[csimp]`, as the environment holds them when the
command runs (so one attached later by `attribute [...]` counts). A definition with the same
terms written by hand under `set_option genCtorIdx false` is the same function, so it is
accepted alike. -/
def generatedCtorIdx (n : Name) : MetaM Bool := do
  let env ← getEnv
  let .str t "ctorIdx" := n | return false
  let some (.inductInfo ind) := env.find? t | return false
  let some (.defnInfo d) := env.find? n | return false
  unless d.levelParams == ind.levelParams do return false
  unless Compiler.implementedByAttr.getParam? env n == some (n ++ `_impl) do return false
  let some (.defnInfo im) := env.find? (n ++ `_impl) | return false
  unless im.safety == .unsafe && im.levelParams == ind.levelParams do return false
  -- `_impl` itself carries no substitution, whenever it was attached.
  if (Compiler.implementedByAttr.getParam? env (n ++ `_impl)).isSome ||
      isExtern env (n ++ `_impl) ||
      ((Compiler.CSimp.ext.getState env).map.find? (n ++ `_impl)).isSome then
    return false
  let some (ty, value, implValue) ← expectedCtorIdx t | return false
  return d.type == ty && d.value == value && im.type == ty && im.value == implValue

/-- **An opaque that `partial def` produced, in an imported module of the library**: the
opaque is safe, and Lean's `n._unsafe_rec` (a definition of safety `partial` in the same
module, the body that compiled code runs) exists beside it; and the module is imported (not
the one being elaborated) and under the root `Evidentc`. -/
def trustedPartial (env : Environment) (n : Name) : Bool :=
  let fromPartial := match env.find? n, env.find? (n ++ `_unsafe_rec) with
    | some (.opaqueInfo o), some (.defnInfo d) =>
      !o.isUnsafe && d.safety == .partial &&
        env.getModuleIdxFor? n == env.getModuleIdxFor? (n ++ `_unsafe_rec)
    | _, _ => false
  fromPartial && match env.getModuleIdxFor? n with
    | none => false
    | some idx => (env.header.moduleNames[idx.toNat]!).getRoot == `Evidentc

/-- The substitution marks of the constants scanned: `implemented_by`, `extern` and an `opaque`
other than a trusted partial (each a mark); the trusted partials; and the `csimp` replacements
with the theorems behind them, which `markScan` judges by their axioms. -/
def substitutionMarks (env : Environment) (core : Std.HashSet Nat) (generated : Std.HashSet Name)
    (names : Array Name) : List String × List String × List (Name × Name) := Id.run do
  let csimp := Compiler.CSimp.ext.getState env
  let mut bad := []
  let mut partials := []
  let mut csimps := []
  for n in names do
    unless scanned env core n do continue
    if (Compiler.implementedByAttr.getParam? env n).isSome && !generated.contains n then
      bad := s!"implemented_by {n}" :: bad
    if isExtern env n then bad := s!"extern {n}" :: bad
    if let some e := csimp.map.find? n then csimps := (n, e.thmName) :: csimps
    if let some (.opaqueInfo _) := env.find? n then
      if trustedPartial env n then partials := s!"trusted partial: {n}" :: partials
      else bad := s!"opaque {n}" :: bad
  return (bad.reverse, partials.reverse, csimps.reverse)

/-- **The mark scan** of the closure of `roots`: the marks found, and what was accepted (each
trusted partial, and each `csimp` replacement whose theorem passes the axiom allowlist), as
text; `none` when the walk reached its limit or the scan did not run. -/
def markScan (roots : List Name) : MetaM (Option (List String × List String)) := do
  try
    let env ← getEnv
    let some closure := reached env roots | throwError "the walk reached its limit"
    let core ← coreModules env closure
    let mut generated : Std.HashSet Name := {}
    for n in closure do
      if scanned env core n && (Compiler.implementedByAttr.getParam? env n).isSome then
        if ← generatedCtorIdx n then generated := generated.insert n
    let (bad, partials, csimps) := substitutionMarks env core generated closure
    let mut bad := bad
    let mut accepted := []
    for (f, thm) in csimps do
      match outsideStandard (← collectAxioms thm) with
      | [] => accepted := accepted ++ [s!"accepted csimp: {f} by {thm}"]
      | out => bad := bad ++ [s!"csimp {f} (its theorem {thm} depends on {out})"]
    pure (some (bad, partials ++ accepted))
  catch _ => pure none

end Evidentc.Realization.Evidence
