-- SPDX-License-Identifier: MIT OR Apache-2.0
import EvidenceBasis.Cases

/-!
# Writing the generated code and the measurement records

`lean --run Emit.lean DIR` writes the printed text of the method `M` (`DIR/direct.rs`) and, for
each measurement record of the cases, the subject that the record states (`DIR/<label>.subject`)
and the inputs it states (`DIR/<label>.inputs`: `BELOW` and then the points, as the driver
`main.rs` reads them). `check.sh` runs the text on those inputs and compares the record's
subject with the subject of the text.
-/

open EvidenceBasis EvidenceBasis.Cases in
def main (args : List String) : IO UInt32 := do
  let [dir] := args | do IO.eprintln "usage: Emit.lean DIR"; return 2
  IO.FS.writeFile s!"{dir}/direct.rs" (directFn.print ++ "\n")
  -- E2: every input from 0 to hi, so BELOW is hi + 1 (the record starts at 0).
  if e2Record.lo != 0 then
    IO.eprintln "E2 does not start at 0"
    return 1
  IO.FS.writeFile s!"{dir}/e2.subject" e2Record.subject
  IO.FS.writeFile s!"{dir}/e2.inputs" s!"{e2Record.hi + 1}\n"
  IO.FS.writeFile s!"{dir}/e2.count" s!"{e2Record.count}\n"
  -- E1: no prefix, then the points.
  IO.FS.writeFile s!"{dir}/e1.subject" e1Record.subject
  IO.FS.writeFile s!"{dir}/e1.inputs" (" ".intercalate ("0" :: e1Record.points.map toString) ++ "\n")
  IO.FS.writeFile s!"{dir}/e1.count" s!"{e1Record.count}\n"
  return 0
