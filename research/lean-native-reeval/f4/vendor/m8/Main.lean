import M8.Whole
open Lean

/-- `m8-extract graph <Mod,...> <roots-file> <closure-dir>`: node JSON lines on stdout, one file per
closure (`<set>.<view>.txt`, sorted names) in `<closure-dir>`, counts and timings on stderr.
`roots-file`: lines `<set> <Name>,<Name>,...`. -/
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  -- required by `importModules (loadExts := true)` (as in M1)
  enableInitializersExecution
  match args with
  | ["graph", mods, rootsFile, dir] =>
    let t0 ← IO.monoNanosNow
    let imports := ((mods.splitOn ",").map fun m => ({ module := m.toName } : Import)).toArray
    let env ← importModules imports {} (trustLevel := 1024) (loadExts := true)
    let t1 ← IO.monoNanosNow
    let ctx : Core.Context := { fileName := "<m8>", fileMap := default }
    let out ← IO.getStdout
    let mut g : Std.HashMap Name M8.Node := {}
    let mut failed := 0
    let mut count := 0
    for h : i in [0:env.header.moduleData.size] do
      let modName := env.header.moduleNames[i]!
      for n in env.header.moduleData[i]!.constNames do
        count := count + 1
        let some ci := env.find? n
          | out.putStrLn s!"\{\"node\":{M8.esc n.toString},\"mod\":{M8.esc modName.toString},\"kind\":\"UNKNOWN\",\"note\":\"not found\"}"
        let r ← ((M8.extractOne n ci).run' {} {} |>.toIO ctx { env }).toBaseIO
        let (tags, role, edges, notes) ← match r with
          | .ok ((t, ro, e, no), _) => pure (t, ro, e, no)
          | .error ex =>
            failed := failed + 1
            pure (["extract_failed"], "UNKNOWN", M8.fallback env ci, #[s!"extraction failed ({ex}); edges = all constants as runtime"])
        let erased := ci matches .thmInfo _ || tags.contains "prop" || tags.contains "proofvalued"
        g := g.insert n { edges := edges.toArray, erased }
        let kedges := edges.map fun (t, cs) => M8.edgeJson n t cs
        out.putStrLn (s!"\{\"node\":{M8.esc n.toString},\"mod\":{M8.esc modName.toString},\"kind\":{M8.esc (M8.kindOf ci)},\"role\":{M8.esc role}," ++
          s!"\"tags\":{Json.compress (toJson tags)},\"kernel\":[{",".intercalate kedges}],\"notes\":{Json.compress (toJson notes.toList)}}")
    let t2 ← IO.monoNanosNow
    IO.eprintln s!"modules {env.header.moduleNames.size} nodes_written {count} env_constants {env.constants.map₁.size + env.constants.map₂.toList.length} graph_entries {g.size} extract_failed {failed}"
    IO.eprintln s!"import_s {(t1 - t0).toFloat / 1e9} extract_s {(t2 - t1).toFloat / 1e9}"
    for line in (← IO.FS.lines rootsFile) do
      match line.splitOn " " with
      | [set, rs] =>
        let roots := (rs.splitOn ",").map String.toName
        for r in roots do
          unless g.contains r do IO.eprintln s!"root missing: {r}"
        for view in ["rt", "rtty"] do
          let c0 ← IO.monoNanosNow
          let c := M8.closure g view roots
          let c1 ← IO.monoNanosNow
          let names := (c.toList.map toString).toArray.qsort (· < ·)
          IO.FS.writeFile s!"{dir}/{set}.{view}.txt" ("\n".intercalate names.toList ++ "\n")
          IO.eprintln s!"closure {set} {view} size {c.size} time_ms {(c1 - c0).toFloat / 1e6}"
      | _ => pure ()
    return 0
  | _ =>
    IO.eprintln "usage: m8-extract graph <Mod,...> <roots-file> <closure-dir>"
    return 1
