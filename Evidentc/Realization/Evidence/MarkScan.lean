import Evidentc.Realization.Evidence.Axioms

/-!
# Evidence: the mark scan

`Internal.markScan roots` walks every constant reached from `roots` (`reached`) and lists the
substitution marks of those it scans (`scanned`: every constant outside the core library,
`coreModules`): `@[implemented_by]` other than a generated `ctorIdx` (`generatedCtorIdx`),
`@[extern]`, `@[init]`, an `opaque` other than a trusted partial (`trustedPartial`, by name in
`trustedPartials`), an `n._unsafe_rec` (which the compiler runs in place of `n`, and which the
walk follows) not of the shape Lean generates for a recursive definition (`generatedUnsafeRec`),
and a `@[csimp]`
replacement whose theorem depends on an axiom outside `standardAxioms`. A possible `@[csimp]`
replacement is any constant whose type is `@f = @g`, with or without the attribute now
(`csimpTheorems`): it is reached from the function it replaces, core or not, and judged by its
own module, so one outside the core library is listed (and its axioms checked) also when it
replaces a core function. Apart from the walk, every constant of the environment outside the
core library whose name has a component the compiler gives the declarations it derives and
finds by name (`compilerName`: `_redArg`, `_boxed`, `_at_`, and the numbered `_closed_i`,
`_lam_i`, `_elam_i`, `_boxed_const_i`) is a mark, reached or not (`compilerNamed`): the
compiler may run a hand-written constant of such a name in place of the one it derives, and no
term names it. A name outside that list, read from this toolchain's compiler source, is not
seen. What it accepts, and what that rests on, is set out in
`Evidentc.Realization.Evidence.Gate`, which runs it.

The public part is the allowlist `trustedPartials` and the list of compiler names
(`compilerNameComponents`, `compilerNameBases`, `compilerName`), which say what the scan accepts
and what it marks by name. Every other name here is the scan's implementation (`Internal.markScan`, and the private `reached`, `coreModules`,
`generatedCtorIdx`, `trustedPartial`); no theorem is stated: what the scan finds is meta-level,
recorded in the report's `markList` and `trusted`.
-/

namespace Evidentc.Realization.Evidence

open Lean Meta

/-- **Every constant that could be a `@[csimp]` theorem**, by the function it would replace:
every constant of the environment, of any kind, whose type is `@f = @g` with constants `f` and
`g` on the two sides (as Lean requires of a `csimp`), whether or not it carries the attribute
now. Lean accepts `@[csimp]` only on such a constant, and the constant stays in the environment after the attribute is gone (a `local` one
whose section is closed, a scoped one not active), while code compiled under it keeps the
replacement; so the attribute is not read at all. An honest constant of that shape that was
never a `csimp` is judged alike: a false positive, listed, that refuses only if its axioms
do. -/
private def csimpTheorems (env : Environment) : Std.HashMap Name (List Name) :=
  env.constants.fold (init := {}) fun out t info =>
    match info.type.eq? with
    | some (_, .const f _, .const _ _) => out.insert f (t :: out.getD f [])
    | _ => out

/-- Every constant reached from `roots` through the types and values of constants, and from a
constant to each constant that could replace it as a `@[csimp]` (`csimp`, from
`csimpTheorems`), to its `@[implemented_by]` target, and to `n._unsafe_rec`, which the compiler
compiles in place of `n` when it exists (`Lean.Compiler.LCNF.getDeclInfo?`). The value of an
opaque is followed too, since the compiler compiles it when nothing replaces it. -/
private def reached (env : Environment) (csimp : Std.HashMap Name (List Name))
    (roots : List Name) : Option (Array Name) := Id.run do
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
        let used := info.type.getUsedConstants ++
          ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
        todo := used.toList ++ todo
      -- What compiled code may run in place of `n`, core or not: each csimp theorem for it
      -- (reached itself, so its replacement and its proof are walked and scanned), its
      -- `@[implemented_by]` target (so a generated `ctorIdx._impl` is scanned too), and its
      -- `_unsafe_rec`.
      todo := csimp.getD n [] ++ todo
      if let some target := Compiler.implementedByAttr.getParam? env n then
        todo := target :: todo
      if (env.find? (Compiler.mkUnsafeRecName n)).isSome then
        todo := Compiler.mkUnsafeRecName n :: todo
  -- The limit was reached before the walk ended: no partial closure is returned.
  return none

/-- **The modules of the core library**, among the modules of `names`: a module under `Init`,
`Std` or `Lean` whose `.olean`, found on the search path as an import finds it, lies under the
toolchain's own library directory. A module whose file is not found there, or whose path
cannot be read, is not in the set, and is scanned. -/
private def coreModules (env : Environment) (names : Array Name) : IO (Std.HashSet Nat) := do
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
private def scanned (env : Environment) (core : Std.HashSet Nat) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some idx => !core.contains idx.toNat

/-- The type, the value and the `_impl` value Lean's `mkCtorIdx` builds for an inductive with
more than one constructor (`Lean/Meta/Constructions/CtorIdx.lean` of the toolchain, rebuilt
step by step without adding a declaration). -/
private def expectedCtorIdx (indName : Name) : MetaM (Option (Expr × Expr × Expr)) := do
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
private def generatedCtorIdx (n : Name) : MetaM Bool := do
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

/-- **The partial functions accepted**, by name: the library's own, each reviewed. Every other
`partial def` is a mark. -/
def trustedPartials : List Name := [`Evidentc.Template.fill.go]

/-- **An opaque that `partial def` produced, named in `trustedPartials`, in an imported module
of the library**: `n` is in `trustedPartials`, the opaque is safe, and Lean's `n._unsafe_rec`
(a definition of safety `partial` in the same module, the body that compiled code runs, which
the scan reaches and scans too) exists beside it; and the module is imported (not the one being
elaborated) and under the root `Evidentc`. -/
private def trustedPartial (env : Environment) (n : Name) : Bool :=
  trustedPartials.contains n &&
  let fromPartial := match env.find? n, env.find? (n ++ `_unsafe_rec) with
    | some (.opaqueInfo o), some (.defnInfo d) =>
      !o.isUnsafe && d.safety == .partial &&
        env.getModuleIdxFor? n == env.getModuleIdxFor? (n ++ `_unsafe_rec)
    | _, _ => false
  fromPartial && match env.getModuleIdxFor? n with
    | none => false
    | some idx => (env.header.moduleNames[idx.toNat]!).getRoot == `Evidentc

/-- **An `n._unsafe_rec` of the shape Lean generates** (`addAndCompilePartialRec`, which
structural, well-founded and `partial_fixpoint` recursion run): a definition of safety `partial`
in the module of `n`, beside either a trusted partial or a safe definition `n` (whose kernel value
Lean built from the same pre-definition) whose block is Lean's (`lawfulBlock`) and whose body
calls a member of that block (`callsBlock`). Lean tags each member of such a block as recursive
(`Meta.recExt`); `partial` recursion does not, and is judged as a trusted partial instead. The
block, the tag and the call are all forgeable by a metaprogram; they stop one that adds a single
declaration, or one that also tags it and names a block holding other constants, not one that
tags it and writes a block of `_unsafe_rec`s of tagged safe definitions of the module that lists
it (another recursive definition of the module will do), with a body that names any member, not
necessarily itself: an honest member of a mutual block may call only another. Any other is a
mark: a `def n._unsafe_rec` written by hand is safe, and the compiler would run it in place of
`n`. -/
private def generatedUnsafeRec (env : Environment) (n : Name) : Bool :=
  let u := Compiler.mkUnsafeRecName n
  match env.find? n, env.find? u with
  | some info, some (.defnInfo d) =>
    d.safety == .partial && env.getModuleIdxFor? n == env.getModuleIdxFor? u &&
      (match info with
        | .defnInfo dn =>
          dn.safety == .safe && Meta.recExt.isTagged env n && lawfulBlock u d && callsBlock d
        | _ => false) || (d.safety == .partial && trustedPartial env n)
  | _, _ => false
where
  /-- The block names `u` itself, and each member is the `_unsafe_rec` of a safe definition of
  the same module that Lean tagged as recursive: the block Lean gives the members it compiles
  together, which a forger writes for itself and the kernel does not check. -/
  lawfulBlock (u : Name) (d : DefinitionVal) : Bool :=
    d.all.contains u && d.all.all fun m =>
      match m with
      | .str p "_unsafe_rec" =>
        env.getModuleIdxFor? p == env.getModuleIdxFor? u && Meta.recExt.isTagged env p &&
          match env.find? p with
          | some (.defnInfo dp) => dp.safety == .safe
          | _ => false
      | _ => false
  /-- The body calls a member of its own block: Lean builds it from a recursive pre-definition
  by replacing each recursive call with the member's `_unsafe_rec`, so a generated one always
  does (a member of a mutual block that calls no member would be split off as non-recursive). -/
  callsBlock (d : DefinitionVal) : Bool :=
    (d.value.find? fun e => e.isConst && d.all.contains e.constName!).isSome

/-- The substitution marks of the constants scanned: `implemented_by`, `extern`, `init`, an
`opaque` other than a trusted partial, and an `_unsafe_rec` (outside the core library) not of
the shape Lean generates (`generatedUnsafeRec`) (each a mark); the trusted partials; and the
possible `csimp` replacements (`csimp`, from `csimpTheorems`) with the constants behind them,
which `Internal.markScan` judges by their axioms. A replacement is judged by the module of its
constant, not of the function it replaces: one whose constant is outside the core library is
listed, also for a function of the core library. -/
private def substitutionMarks (env : Environment) (csimp : Std.HashMap Name (List Name))
    (core : Std.HashSet Nat) (generated : Std.HashSet Name) (names : Array Name) :
    List String × List String × List (Name × Name) := Id.run do
  let mut bad := []
  let mut partials := []
  let mut csimps := []
  for n in names do
    for thm in csimp.getD n [] do
      if scanned env core thm then csimps := (n, thm) :: csimps
    -- `n._unsafe_rec` outside the core library, judged by its own module like a csimp: the
    -- compiler runs it in place of `n`; it is accepted only in the shape Lean generates.
    let u := Compiler.mkUnsafeRecName n
    if (env.find? u).isSome && scanned env core u && !generatedUnsafeRec env n then
      bad := s!"unsafe_rec {n}" :: bad
    unless scanned env core n do continue
    if (Compiler.implementedByAttr.getParam? env n).isSome && !generated.contains n then
      bad := s!"implemented_by {n}" :: bad
    if isExtern env n then bad := s!"extern {n}" :: bad
    if hasInitAttr env n then bad := s!"init {n}" :: bad
    if let some (.opaqueInfo _) := env.find? n then
      if trustedPartial env n then partials := s!"trusted partial: {n}" :: partials
      else bad := s!"opaque {n}" :: bad
  return (bad.reverse, partials.reverse, csimps.reverse)

/-- **The name components the compiler gives the declarations it derives from a function `f`**,
by name and without a constant of the environment behind them, in this toolchain: `f._redArg`
(`LCNF/ReduceArity.lean`), `f._boxed` (`LCNF/Types.lean` `mkBoxedName`, looked up by name by
the interpreter in `IR/CompilerM.lean`), and `f._at_.g.spec_i` (`LCNF/Specialize.lean`
`mkSpecDecl`). A compiled declaration of such a name can replace the one the compiler derives
(for `_redArg`, one written after the function does), so a hand-written constant of that name
can be what compiled code runs. For the numbered names the compiler moves on to the next index
when the name is taken (`LCNF/LambdaLifting.lean` `mkAuxDeclName`); they are marked all the
same, which refuses more than is needed.
`_unsafe_rec` is not here: it is a kernel constant Lean generates, judged by
`generatedUnsafeRec`. -/
def compilerNameComponents : List String := ["_redArg", "_boxed", "_at_"]

/-- The numbered ones, matched as a prefix `b_` (`f._closed_0`): `_closed`
(`LCNF/ExtractClosed.lean`), `_lam` and `_elam` (`LCNF/LambdaLifting.lean`) and `_boxed_const`
(`LCNF/ExplicitBoxing.lean`). -/
def compilerNameBases : List String := ["_closed", "_lam", "_elam", "_boxed_const"]

/-- A name with a component of `compilerNameComponents`, or one that begins with a base of
`compilerNameBases` followed by `_`. -/
def compilerName : Name → Bool
  -- Every listed component begins with `_`: the first character is tested first, since the
  -- whole environment is searched.
  | .str p s => (s.front == '_' && (compilerNameComponents.contains s ||
      compilerNameBases.any (fun b => s.startsWith (b ++ "_")))) || compilerName p
  | .num p _ => compilerName p
  | .anonymous => false

/-- **Every constant of the environment with a compiler name** (`compilerName`), in the order of
their names: the compiler finds such a declaration by its name, not through a term, so the
whole environment is searched, not the closure. -/
private def compilerNamed (env : Environment) : Array Name :=
  (env.constants.fold (init := #[]) fun out n _ => if compilerName n then out.push n else out)
    |>.qsort Name.lt

/-- **The mark scan** of the closure of `roots`: the marks found, what was accepted (each
trusted partial, and each `csimp` replacement whose theorem passes the axiom allowlist), as
text, and the `csimp` theorems judged, which the command adds to the roots of its axiom check;
`none` when the walk reached its limit or the scan did not run. -/
def Internal.markScan (roots : List Name) :
    MetaM (Option (List String × List String × List Name)) := do
  try
    let env ← getEnv
    let csimp := csimpTheorems env
    let some closure := reached env csimp roots | throwError "the walk reached its limit"
    let named := compilerNamed env
    let core ← coreModules env (closure ++ named)
    let mut generated : Std.HashSet Name := {}
    for n in closure do
      if scanned env core n && (Compiler.implementedByAttr.getParam? env n).isSome then
        if ← generatedCtorIdx n then generated := generated.insert n
    let (bad, partials, csimps) := substitutionMarks env csimp core generated closure
    let mut bad := bad ++ ((named.filter (scanned env core)).toList.map (s!"compiler name {·}"))
    let mut accepted := []
    for (f, thm) in csimps do
      match Internal.outsideStandard (← collectAxioms thm) with
      | [] => accepted := accepted ++ [s!"accepted csimp: {f} by {thm}"]
      | out => bad := bad ++ [s!"csimp {f} (its theorem {thm} depends on {out})"]
    pure (some (bad, partials ++ accepted, (csimps.map (·.2)).eraseDups))
  catch _ => pure none

end Evidentc.Realization.Evidence
