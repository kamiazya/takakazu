import ModelFrontend
import Splitmix64.Model
import TwoSum.Algorithms

/-!
# Models that the request refuses

Three existing definitions, given to the command `model_frontend` as they are (or, for two-sum,
applied to the binary32 operations with round-to-nearest-even, so that it is a function of its
parameters). Each is refused before a model exists, so no `CompilationRequest` can be stated
for it, and nothing weaker is substituted. The refusals are elaboration errors that the build
requires (`#guard_msgs`); they are not values of `EndToEndRequest.Unsupported`, which exist only
for a model.

1. `Splitmix64.mix`: a function of a `BitVec 64`; the command names its result type `BitVec 64`
   (it checks the type of the result before the parameters). The fragment has 32-bit words only;
   the shared IR realizes 64-bit words as pairs of `u32` (`Evidentc.Ir.U64`) in the family
   `ArrayProgram`, which the request does not reach.
2. `Splitmix64.next`: the next state and the output, a pair `BitVec 64 × BitVec 64`; the
   fragment has one result.
3. The TwoSum error term on `Binary32.rne`: its parameters are `BitVec 32`, as the fragment
   requires, but they are bit patterns of binary32 values and the operations are the rounded
   ones of `Binary32Ops`; the command refuses the call as a term outside the fragment, rather
   than read the bits as `u32` arithmetic. The family of two-sum is `F32Program`.
-/

namespace EndToEndReuse.Refused

open Evidentc

/--
error: model_frontend: the value of Splitmix64.mix is not written with its parameters, or its result
  BitVec 64
is not BitVec 32
-/
#guard_msgs in
model_frontend mixModel from Splitmix64.mix

/--
error: model_frontend: the value of Splitmix64.next is not written with its parameters, or its result
  BitVec 64 × BitVec 64
is not BitVec 32
-/
#guard_msgs in
model_frontend nextModel from Splitmix64.next

/-- The TwoSum error term of two-sum, on the binary32 operations with round-to-nearest-even. -/
def twoSumErrRne (a b : BitVec 32) : BitVec 32 := TwoSum.twoSumErr Binary32.rne a b

/--
error: model_frontend: in EndToEndReuse.Refused.twoSumErrRne, unsupported term
  TwoSum.twoSumErr Binary32.rne a b
the fragment accepts parameters and earlier lets, literals, ^^^, &&&, |||, ~~~, +, -, *, /, %, <<< and >>> by a closed Nat or a BitVec 32, and BitVec.rotateLeft by a closed Nat, all of type BitVec 32
-/
#guard_msgs in
model_frontend twoSumErrModel from twoSumErrRne

end EndToEndReuse.Refused
