-- Inserted by `run-A.sh` before `## M1` of the scratch copy of `A/Models.lean`: the targets of F6.
def sub2Decoy (a b : BitVec 32) : BitVec 32 := b - a
def sum4Decoy {α : Type u} [Add α] (a b c d : α) : α := ((a + b) + c) + c
def addOddDecoy (a b : BitVec 32) : BitVec 32 := a + b

