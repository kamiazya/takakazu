import Lean
/-!
M9: dump the compiler's final IR (`Lean.IR.Decl`) of an imported environment as JSON lines,
and compute IR closures in Lean for a roots file (for the independent Python recomputation).

Usage: `lean --run tools/IRDump.lean <Mod,...> <roots-file> <closure-dir>`; JSON on stdout.

Per IR decl: name, module, kind (`fdecl`/`extern`), whether it is a kernel constant, extern entries,
`@[export]` name, and the references that Lean's own C emitter follows (`IR.collectUsedDecls`):
`fap`, `pap` (plus `c._boxed` if that IR decl exists, since a partial application uses the boxed
version), and the init function (`getInitFnNameFor?`). Constructor names in `ctor`/`reuse` and
`case` type names are recorded separately (they are data layout, not code).
IR source: per module, `getModuleIREntries` (the `.ir` file) first, then `getModuleEntries`
(the `.olean` entries) for names not found there; as `IR.findEnvDecl`.
-/
open Lean IR

def esc (s : String) : String := (Json.str s).compress
def arr (xs : Array Name) : String := "[" ++ ",".intercalate (xs.toList.map (esc ·.toString)) ++ "]"

structure Refs where
  fap : Array Name := #[]
  pap : Array Name := #[]
  ctor : Array Name := #[]
  cases : Array Name := #[]

partial def goBody (r : Refs) : FnBody → Refs
  | .vdecl _ _ v b =>
    let r := match v with
      | .fap f _ => { r with fap := r.fap.push f }
      | .pap f _ => { r with pap := r.pap.push f }
      | .ctor i _ => { r with ctor := r.ctor.push i.name }
      | .reuse _ i _ _ => { r with ctor := r.ctor.push i.name }
      | _ => r
    goBody r b
  | .jdecl _ _ v b => goBody (goBody r v) b
  | .case tid _ _ alts =>
    alts.foldl (fun r alt => goBody r alt.body) { r with cases := r.cases.push tid }
  | e => if e.isTerminal then r else goBody r e.body

def dedup (xs : Array Name) : Array Name :=
  (xs.foldl (fun (s : NameSet) n => s.insert n) {}).toList.toArray.qsort Name.quickLt

def externStr : ExternEntry → String
  | .adhoc b => s!"adhoc:{b}"
  | .inline b _ => s!"inline:{b}"
  | .standard b f => s!"standard:{b}:{f}"
  | .opaque => "opaque"

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let [mods, rootsFile, dir] := args | IO.eprintln "usage"; return 1
  let imports := ((mods.splitOn ",").map fun m => ({ module := m.toName } : Import)).toArray
  let t0 ← IO.monoNanosNow
  let env ← importModules imports {} (trustLevel := 1024) (loadExts := true)
  let t1 ← IO.monoNanosNow
  let out ← IO.getStdout
  -- collect decls: .ir entries first, then .olean entries
  let mut decls : Std.HashMap Name (Decl × Name × String) := {}
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    for d in declMapExt.getModuleIREntries env i do
      unless decls.contains d.name do decls := decls.insert d.name (d, m, "ir")
    for d in declMapExt.getModuleEntries env i do
      unless decls.contains d.name do decls := decls.insert d.name (d, m, "olean")
  for d in (declMapExt.getState env).toList.map (·.2) do
    unless decls.contains d.name do decls := decls.insert d.name (d, `_local, "state")
  let mut edges : Std.HashMap Name (Array Name) := {}
  let mut nF := 0
  let mut nE := 0
  let mut srcDiff := 0
  for (n, (d, m, src)) in decls do
    -- consistency with IR.findEnvDecl (the function M8 used for its `ir` tag)
    let same := match IR.findEnvDecl env n with
      | some d' => d'.isExtern == d.isExtern
      | none => false
    unless same do srcDiff := srcDiff + 1
    let r : Refs := match d with
      | .fdecl (body := b) .. => goBody {} b
      | .extern .. => {}
    let boxedPap := r.pap.filterMap fun c =>
      let b := Name.str c "_boxed"
      if decls.contains b then some b else none
    let init := (getInitFnNameFor? env n).toArray
    let follow := dedup (r.fap ++ r.pap ++ boxedPap ++ init)
    edges := edges.insert n follow
    let (kind, ext) := match d with
      | .fdecl .. => ("fdecl", "[]")
      | .extern (ext := e) .. => ("extern", "[" ++ ",".intercalate (e.entries.map (esc ∘ externStr)) ++ "]")
    if kind == "fdecl" then nF := nF + 1 else nE := nE + 1
    let exp := match getExportNameFor? env n with | some e => esc e.toString | none => "null"
    let impl := match Compiler.getImplementedBy? env n with | some e => esc e.toString | none => "null"
    out.putStrLn (s!"\{\"n\":{esc n.toString},\"m\":{esc m.toString},\"src\":\"{src}\",\"k\":\"{kind}\",\"kc\":{env.contains n}," ++
      s!"\"ext\":{ext},\"export\":{exp},\"impl\":{impl},\"fap\":{arr (dedup r.fap)},\"pap\":{arr (dedup r.pap)}," ++
      s!"\"papboxed\":{arr (dedup boxedPap)},\"init\":{arr init},\"ctor\":{arr (dedup r.ctor)},\"case\":{arr (dedup r.cases)}}")
  let t2 ← IO.monoNanosNow
  IO.eprintln s!"modules {env.header.moduleNames.size} ir_decls {decls.size} fdecl {nF} extern {nE} findEnvDecl_kind_mismatch_or_missing {srcDiff}"
  IO.eprintln s!"import_s {(t1 - t0).toFloat / 1e9} dump_s {(t2 - t1).toFloat / 1e9}"
  -- IR closures (follow edges; roots by IR name), written as sorted IR names
  for line in (← IO.FS.lines rootsFile) do
    match line.splitOn " " with
    | [set, rs] =>
      let roots := (rs.splitOn ",").map String.toName
      let mut seen : NameSet := {}
      let mut stack := roots.toArray
      let mut absent : Array Name := #[]
      while h : stack.size > 0 do
        let n := stack.back
        stack := stack.pop
        if seen.contains n then continue
        seen := seen.insert n
        match edges.get? n with
        | some es => for e in es do unless seen.contains e do stack := stack.push e
        | none => absent := absent.push n
      let names := (seen.toList.map toString).toArray.qsort (· < ·)
      IO.FS.writeFile s!"{dir}/{set}.ir.txt" ("\n".intercalate names.toList ++ "\n")
      IO.eprintln s!"closure {set} ir size {seen.size} no_ir_decl {absent.size} {absent.toList.take 10}"
    | _ => pure ()
  return 0
