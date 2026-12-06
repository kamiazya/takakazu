import DerivedReuse.Model

/-!
# A decided example

A concrete sequence on an image of one pixel, decided by the kernel (H7 of PREREGISTRATION.md).
The pattern has bit 0 set (`g0 = 0x80000000`), every lane is selected (`mask = 15`), `scale = 1`
and the amplitude is 20, so the `exact` value of the pixel `0x10101010` is `0x24242424` and the
`preview` value (amplitude 16) is `0x20202020`. The sequence shows: a miss, then a hit; the two
profiles answer differently for the same pixel; after a `write`, the same query misses and
answers the new value; after a `reset` and a `write` (the same number of updates as before the
reset), the entry of before the reset is not served; a computation is not published before it
completes, is published after, and its entry then answers a hit; a faulted computation is not
published; after `evict`, the same query misses and answers the same value.
-/

namespace DerivedReuse

/-- The parameters `g0, g1, mask, scale, amp` and the one pixel. -/
def exampleValues : List Nat := [0x80000000, 0, 15, 1, 20, 0x10101010]

def example1 : List Op := [
  .init 1 1 exampleValues, .query 0 0 0 .exact, .query 0 0 0 .exact, .query 0 0 0 .preview,
  .write 0 0 0 0x20202020, .query 0 0 0 .exact, .reset 0, .write 0 0 0 0x30303030,
  .query 0 0 0 .exact, .submit 0 0 0 .preview, .publish 0 0, .complete 0 0 true, .publish 0 0,
  .query 0 0 0 .preview, .submit 0 0 0 .exact, .complete 0 1 false, .publish 0 1,
  .evict 0 0 0 .preview, .query 0 0 0 .preview]

theorem example_decided :
    results Comp.empty example1 = [
      .ok (.created 0), .ok (.value 0x24242424 false), .ok (.value 0x24242424 true),
      .ok (.value 0x20202020 false), .ok .updated, .ok (.value 0x34343434 false), .ok .reset,
      .ok .updated, .ok (.value 0x44444444 false), .ok (.submitted 0), .error .notCompleted,
      .ok (.completed 0), .ok (.published 0), .ok (.value 0x40404040 true), .ok (.submitted 1),
      .ok (.faulted 1), .error .stepFailed, .ok .evicted, .ok (.value 0x40404040 false)] := by
  rfl

end DerivedReuse
