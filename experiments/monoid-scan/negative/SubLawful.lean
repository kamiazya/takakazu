import MonoidScan

/-!
Must not elaborate: the law-dependent theorem used for subtraction. Lean finds no instance of
`Std.Associative MonoidScan.sub32` (none exists: `MonoidScan.sub32_no_associative`). check.sh
requires the error, and requires that the same file with `xor32` in place of `sub32` elaborates.
-/

example (s : BitVec 32) (bs : List (List (BitVec 32))) :
    MonoidScan.scanBlocked MonoidScan.sub32 0 s bs = MonoidScan.scan MonoidScan.sub32 s bs.flatten :=
  MonoidScan.scanBlocked_eq_scan_of_lawful MonoidScan.sub32 0 s bs
