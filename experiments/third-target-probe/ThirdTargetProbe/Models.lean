import ThirdTargetProbe.Interface
import Xoshiro128Output
import TilePattern

/-!
# The Go adapter on two existing models

The programs of `experiments/xoshiro128-output` (`+`, `*` and a rotation, no statements) and
`experiments/tile-pattern` (a loop, declarations, an assignment, `/`, `%`, shifts by an
expression and `select`) are legal for Go (by evaluation in the kernel), so the Go adapter emits
their lowering, and the Go functions return the models' references (xoshiro128) or the
program's value (tile-pattern, whose agreement with its reference is the model's own claim) on
every input, by `lowerProgram_eval_of_legal`. The model files do not change.
-/

namespace ThirdTargetProbe.Models

open Evidentc

def plusPlusGo : Go.FnDef := lowerProgram Xoshiro128Output.plusPlusFnName Xoshiro128Output.plusPlusProgram

def starStarGo : Go.FnDef := lowerProgram Xoshiro128Output.starStarFnName Xoshiro128Output.starStarProgram

def tileGo : Go.FnDef := lowerProgram TilePattern.fnName TilePattern.program

theorem models_goLegal :
    goLegal Xoshiro128Output.plusPlusProgram = true ∧ goLegal Xoshiro128Output.starStarProgram = true ∧
      goLegal TilePattern.program = true := by
  decide

theorem models_emit :
    goAdapter.emit Xoshiro128Output.plusPlusFnName Xoshiro128Output.plusPlusProgram = some plusPlusGo ∧
      goAdapter.emit Xoshiro128Output.starStarFnName Xoshiro128Output.starStarProgram = some starStarGo ∧
      goAdapter.emit TilePattern.fnName TilePattern.program = some tileGo := by
  simp [OpenAdapter.emit, goAdapter, models_goLegal, plusPlusGo, starStarGo, tileGo]

/-- The Go xoshiro128++ output function returns the reference on every input. -/
theorem plusPlusGo_eval (s0 s3 : BitVec 32) :
    plusPlusGo.eval [s0, s3] = some (Xoshiro128Output.plusPlus s0 s3) := by
  rw [plusPlusGo, lowerProgram_eval_of_legal _ _ models_goLegal.1]
  exact Xoshiro128Output.plusPlusProgram_eval s0 s3

/-- The Go xoshiro128** output function returns the reference on every input. -/
theorem starStarGo_eval (s1 : BitVec 32) :
    starStarGo.eval [s1] = some (Xoshiro128Output.starStar s1) := by
  rw [starStarGo, lowerProgram_eval_of_legal _ _ models_goLegal.2.1]
  exact Xoshiro128Output.starStarProgram_eval s1

/-- The Go tile-pattern function returns what the program returns on every list of arguments. -/
theorem tileGo_eval (args : List (BitVec 32)) : tileGo.eval args = TilePattern.program.eval args :=
  lowerProgram_eval_of_legal _ _ models_goLegal.2.2 args

end ThirdTargetProbe.Models
