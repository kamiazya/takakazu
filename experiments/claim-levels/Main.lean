import ClaimLevels

/-!
Prints the evaluation table of the requirements below over wave-grid's claims: for each
requirement, whether it is met, and the status and assumptions of every claim with its id at
its subject, at the subject or carried there. Run with `lake env lean --run Main.lean`.
-/

open ClaimLevels

def specs : List String := [
  "stability@exact=proven",
  "stability@finite:any=proven",
  "stability@finite:rne=proven",
  "stability@text:rust=proven",
  "program_matches_stencil@finite:any=proven",
  "program_matches_stencil@finite:rne=proven",
  "program_matches_stencil@ast:rust=proven",
  "program_matches_stencil@ast:wgsl=proven",
  "program_matches_stencil@text:rust=proven",
  "program_matches_stencil@env:rust=proven",
  "program_matches_stencil@env:rust=assumed",
  "program_matches_stencil@env:wgsl=assumed",
  "rust_ast_denotes_model@ast:rust=proven",
  "indices_in_range_rust@env:rust=proven",
  "indices_in_range_rust@env:rust=assumed",
  "reference_matches_python@finite:rne=tested",
  "reference_matches_python@env:wgsl=tested",
  "cpu_matches_reference@env:rust=tested"]

def row (r : Requirement) : String :=
  let ds := derivationsAt links WaveGrid.claims r.claim r.subject
  let found := if ds.isEmpty then "no claim" else
    ", ".intercalate (ds.map fun d =>
      if d.assumptions.isEmpty then Evidentc.Status.text d.status
      else s!"{Evidentc.Status.text d.status} [{", ".intercalate d.assumptions}]")
  s!"| {r.print} | {if r.holds links WaveGrid.claims then "met" else "unmet"} | {found} |"

def main : IO UInt32 := do
  let rs ← IO.ofExcept (specs.mapM Requirement.parse)
  IO.println "| requirement | result | claims at the subject |"
  IO.println "|---|---|---|"
  for r in rs do IO.println (row r)
  IO.println s!"{rs.length} requirements, {(rs.filter (·.holds links WaveGrid.claims)).length} met"
  pure 0
