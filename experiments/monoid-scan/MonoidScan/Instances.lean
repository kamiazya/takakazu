import MonoidScan.Scan
import BlockScan.Summary
import Evidentc.Target.Binary32

/-!
# Instances: two lawful operations on 32-bit words, the summary of block-scan, and two controls

Lawful: `xor32` with `0` and `add32` (addition modulo 2³²) with `0`, by the instances of Lean
core for `BitVec` (`xor32_blocked`, `add32_blocked`), and the summary of a block of quoted text
of `experiments/block-scan`, `BlockScan.combine` on `Bool` with `false`, by the instances that
experiment declares (`combine_blocked`). `blockScan_out` connects the abstract scan to that
experiment's own scan of a list of blocks: the outgoing state of `BlockScan.scanBlocks` is the
outgoing state of `scan BlockScan.combine` over the summaries.

Controls, operations without the law:

* `sub32`, subtraction modulo 2³², with `0`. `0` is a right identity (`sub32_zero`) but the
  operation is not associative (`sub32_not_assoc`, with the values of both sides), so no
  instance of `Std.Associative` exists for it (`sub32_no_associative`). On the incoming state
  100 and the blocks `[1, 2, 3, 4]` and `[5, 6, 7, 8]` the blocked form and the sequential scan
  differ, from the fifth state on and in the outgoing state (`sub32_blocked`, `sub32_seq`,
  `sub32_blocked_ne_seq`).
* `Evidentc.Binary32.add`, binary32 addition rounded to nearest, ties to even, on bit patterns,
  with `+0`. On 2²⁴, 1 and 1 the two groupings give 2²⁴ and 2²⁴ + 2 (`f32add_not_assoc`), and
  the blocked form and the sequential scan of the block `[1, 1]` from 2²⁴ have different
  outgoing states (`f32add_blocked_ne_seq`). `+0` is not a right identity of it on every bit
  pattern either: `-0 + +0` is `+0` (`f32add_zero_not_right_id`).

The controls are decided by the kernel (`decide`, and `decide +kernel` for binary32, which
evaluates in the kernel); no proof here trusts the compiler (`Lean.ofReduceBool`).
-/

namespace MonoidScan

/-- Xor of 32-bit words. -/
def xor32 (a b : BitVec 32) : BitVec 32 := a ^^^ b

/-- Addition modulo 2³². -/
def add32 (a b : BitVec 32) : BitVec 32 := a + b

/-- Subtraction modulo 2³²: the control, not associative. -/
def sub32 (a b : BitVec 32) : BitVec 32 := a - b

instance : Std.Associative xor32 := ⟨BitVec.xor_assoc⟩

instance : Std.LawfulIdentity xor32 0 where
  left_id _ := BitVec.zero_xor
  right_id _ := BitVec.xor_zero

instance : Std.Associative add32 := ⟨BitVec.add_assoc⟩

instance : Std.LawfulIdentity add32 0 where
  left_id := BitVec.zero_add
  right_id := BitVec.add_zero

/-- The blocked form of the xor scan equals the sequential one. -/
theorem xor32_blocked (s : BitVec 32) (bs : List (List (BitVec 32))) :
    scanBlocked xor32 0 s bs = scan xor32 s bs.flatten :=
  scanBlocked_eq_scan_of_lawful xor32 0 s bs

/-- The blocked form of the scan with addition modulo 2³² equals the sequential one. -/
theorem add32_blocked (s : BitVec 32) (bs : List (List (BitVec 32))) :
    scanBlocked add32 0 s bs = scan add32 s bs.flatten :=
  scanBlocked_eq_scan_of_lawful add32 0 s bs

/-- The blocked form of the scan with the summary combination of block-scan equals the
sequential one, by the instances declared there. -/
theorem combine_blocked (s : Bool) (bs : List (List Bool)) :
    scanBlocked BlockScan.combine false s bs = scan BlockScan.combine s bs.flatten :=
  scanBlocked_eq_scan_of_lawful BlockScan.combine false s bs

/-- The outgoing state of block-scan's sequential scan of a list of blocks is the outgoing
state of the abstract scan, with `BlockScan.combine`, over the summaries of the blocks. -/
theorem blockScan_out {n : Nat} (bs : List (BlockScan.Block n)) (s : Bool) :
    (BlockScan.scanBlocks bs s).2 = (scan BlockScan.combine s (bs.map BlockScan.Block.summary)).2 := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [BlockScan.scanBlocks, List.map_cons, scan, ih, BlockScan.Block.scan_inQuote]
    rfl

/-! ## The control: subtraction modulo 2³² -/

/-- `0` is a right identity of subtraction. -/
theorem sub32_zero (a : BitVec 32) : sub32 a 0 = a := BitVec.sub_zero a

/-- Subtraction is not associative: on 1, 1 and 1 the two groupings give 2³² - 1 and 1. -/
theorem sub32_not_assoc :
    sub32 (sub32 1 1) 1 = 0xFFFFFFFF ∧ sub32 1 (sub32 1 1) = 1 := by decide

/-- No instance of `Std.Associative` exists for subtraction. -/
theorem sub32_no_associative : ¬ Std.Associative sub32 := fun h => by
  have := h.assoc 1 1 1
  revert this
  decide

/-- The input of the control: the incoming state and two blocks of four words. -/
def controlState : BitVec 32 := 100
def controlBlocks : List (List (BitVec 32)) := [[1, 2, 3, 4], [5, 6, 7, 8]]

/-- The sequential scan with subtraction on the control input. -/
theorem sub32_seq :
    scan sub32 controlState controlBlocks.flatten = ([99, 97, 94, 90, 85, 79, 72, 64], 64) := by
  decide

/-- The blocked form with subtraction on the control input. -/
theorem sub32_blocked :
    scanBlocked sub32 0 controlState controlBlocks = ([99, 97, 94, 90, 105, 99, 92, 84], 136) := by
  decide

/-- With subtraction, the blocked form differs from the sequential scan on the control input. -/
theorem sub32_blocked_ne_seq :
    scanBlocked sub32 0 controlState controlBlocks ≠ scan sub32 controlState controlBlocks.flatten := by
  decide

/-- With xor and with addition, the two forms agree on the control input, with these values
(instances of `xor32_blocked` and `add32_blocked`, evaluated). -/
theorem lawful_on_control :
    scanBlocked xor32 0 controlState controlBlocks = ([101, 103, 100, 96, 101, 99, 100, 108], 108) ∧
    scan xor32 controlState controlBlocks.flatten = ([101, 103, 100, 96, 101, 99, 100, 108], 108) ∧
    scanBlocked add32 0 controlState controlBlocks = ([101, 103, 106, 110, 115, 121, 128, 136], 136) ∧
    scan add32 controlState controlBlocks.flatten = ([101, 103, 106, 110, 115, 121, 128, 136], 136) := by
  decide

/-! ## The control: binary32 addition -/

/-- Binary32 addition, rounded to nearest with ties to even, is not associative: with
`0x4B800000` (2²⁴) and `0x3F800000` (1), `(2²⁴ + 1) + 1` is 2²⁴ and `2²⁴ + (1 + 1)` is
`0x4B800001` (2²⁴ + 2). -/
theorem f32add_not_assoc :
    Evidentc.Binary32.add (Evidentc.Binary32.add 0x4B800000 0x3F800000) 0x3F800000 = 0x4B800000 ∧
    Evidentc.Binary32.add 0x4B800000 (Evidentc.Binary32.add 0x3F800000 0x3F800000) = 0x4B800001 := by
  decide +kernel

/-- With binary32 addition and `+0`, the blocked form and the sequential scan of the one block
`[1, 1]` from 2²⁴ differ: the states inside the block are equal, the outgoing states are
2²⁴ + 2 and 2²⁴. -/
theorem f32add_blocked_ne_seq :
    scanBlocked Evidentc.Binary32.add 0 0x4B800000 [[0x3F800000, 0x3F800000]] =
      ([0x4B800000, 0x4B800000], 0x4B800001) ∧
    scan Evidentc.Binary32.add 0x4B800000 [0x3F800000, 0x3F800000] =
      ([0x4B800000, 0x4B800000], 0x4B800000) := by
  decide +kernel

/-- `+0` is not a right identity of binary32 addition on bit patterns: `-0 + +0` is `+0`. -/
theorem f32add_zero_not_right_id : Evidentc.Binary32.add 0x80000000 0 = 0 := by
  decide +kernel

end MonoidScan
