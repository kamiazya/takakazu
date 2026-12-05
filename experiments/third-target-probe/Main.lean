import ThirdTargetProbe

/-!
Report. Prints the Go files that the Go adapter emits, the Kotlin files of the Kotlin printer (the models, and the programs legal for
Go outside the IR validity), the vectors to compare them with, the programs that the Go
legality rejects printed through the unchecked lowering, the diagnostics, and the manifest.

Usage: `lake exe report (go-models | go-difference | kotlin-models | kotlin-difference |
vectors-models | vectors-difference-masked | vectors-difference |
rejected-overflow | rejected-zero-divisor | rejected-unused | diagnostics | manifest)`.
-/

open Evidentc ThirdTargetProbe ThirdTargetProbe.Models ThirdTargetProbe.Difference
  ThirdTargetProbe.Negative

/-- The Go file of the functions the Go adapter emits, or the first program it refuses. -/
def emitFile (pkg : String) (ps : List (String × Ir.Program)) : Except String String := do
  let fs ← ps.mapM fun (n, p) =>
    match goAdapter.emit n p with
    | some f => .ok f
    | none => .error s!"the Go adapter refuses {n}: {repr (goDiagnostics p)}"
  pure (Go.printFile pkg fs)

def run (r : Except String String) : IO UInt32 :=
  match r with
  | .ok s => do IO.print s; pure 0
  | .error e => do IO.eprintln e; pure 1

/-- A xorshift32 step, for pseudo-random inputs. -/
def xorshift (x : BitVec 32) : BitVec 32 :=
  let x := x ^^^ (x <<< 13); let x := x ^^^ (x >>> 17); x ^^^ (x <<< 5)

def seq (n : Nat) (x : BitVec 32) : List (BitVec 32) :=
  match n with
  | 0 => []
  | n + 1 => let y := xorshift x; y :: seq n y

def pairs : List (BitVec 32) → List (BitVec 32 × BitVec 32)
  | a :: b :: rest => (a, b) :: pairs rest
  | _ => []

/-- Inputs of the xoshiro128 output functions: known values and edge cases, then 500 pairs. -/
def xoshiroInputs : List (BitVec 32 × BitVec 32) :=
  [(1, 4), (2, 0), (0x9e3779b9, 0x7f4a7c15), (0, 0), (0xFFFFFFFF, 0xFFFFFFFF),
    (0x80000000, 0x80000000), (0xFFFFFFFF, 1), (0x33333333, 0xCCCCCCCD)] ++
    pairs (seq 1000 0x2545F491)

def tileGen : Nat → List (BitVec 32) → List (List Nat)
  | n + 1, g0 :: g1 :: w :: c :: wd :: s :: a :: word :: rest =>
    [g0.toNat, g1.toNat, w.toNat % 4096, c.toNat % 5, wd.toNat % 33, s.toNat % 4, a.toNat,
      word.toNat] :: tileGen n rest
  | _, _ => []

/-- Inputs of tile-pattern: the model's known inputs, then 500 pseudo-random ones with small
divisors (including 0), so that the guarded divisions and both saturations are exercised. -/
def tileInputs : List (List Nat) :=
  TilePattern.knownInputs ++ tileGen 500 (seq 4000 0x13579BDF)

def line (name : String) (args : List Nat) (r : Nat) : String :=
  " ".intercalate (name :: (args ++ [r]).map toString)

def vectorsModels : List String :=
  xoshiroInputs.map (fun (a, b) =>
      line Xoshiro128Output.plusPlusFnName [a.toNat, b.toNat] (Xoshiro128Output.plusPlus a b).toNat) ++
    xoshiroInputs.map (fun (a, _) =>
      line Xoshiro128Output.starStarFnName [a.toNat] (Xoshiro128Output.starStar a).toNat) ++
    tileInputs.filterMap fun args =>
      match args with
      | [g0, g1, w, c, wd, s, a, word] =>
        some (line TilePattern.fnName args (TilePattern.reference g0 g1 w c wd s a word % 2 ^ 32))
      | _ => none

/-- The inputs of the difference programs. -/
def diffXs : List (BitVec 32) := [0, 1, 0x80000000, 0xFFFFFFFF] ++ seq 60 0x0BADF00D
def diffYs : List (BitVec 32) := [0, 1, 31, 32, 33, 40, 63, 64, 4096]

/-- The difference programs on edge cases and pseudo-random inputs, with the IR's values. The
amounts stay small: `Ir.Expr.eval` computes a shift by `k` through a natural number of `k` bits,
so an amount near `2^32` would allocate half a gigabyte. -/
def vectorsDifference : Except String (List String) := do
  let xs := diffXs
  let ys := diffYs
  let one (n : String) (p : Ir.Program) (args : List (BitVec 32)) : Except String String :=
    match p.eval args with
    | some r => .ok (line n (args.map (·.toNat)) r.toNat)
    | none => .error s!"no value: {n} {args}"
  let a ← xs.mapM fun x => one "shift_far" shiftFar [x]
  let b ← xs.mapM fun x => one "rotl_far" rotlFar [x]
  let c ← (xs.flatMap fun x => ys.map fun y => [x, y]).mapM fun args =>
    one "shift_by_any" shiftByAny args
  pure (a ++ b ++ c)

/-- The number of inputs on which a shift whose count is masked to five bits, as the Kotlin
standard library documents for `UInt.shl`, differs from the IR's shift: for the shift by 40 and
for the shift by an expression. -/
def maskedMismatches : Nat × Nat :=
  ((diffXs.filter fun (x : BitVec 32) => x <<< (40 % 32 : Nat) != x <<< (40 : Nat)).length,
    (diffXs.flatMap fun (x : BitVec 32) => diffYs.filter fun (y : BitVec 32) =>
      x <<< (y.toNat % 32) != x <<< y.toNat).length)

/-- The difference programs with the values that a shift count masked to five bits gives (the
masking the Kotlin standard library documents for `UInt.shl`), and the IR's rotation. -/
def vectorsDifferenceMasked : List String :=
  diffXs.map (fun (x : BitVec 32) => line "shift_far" [x.toNat] (x <<< (40 % 32 : Nat)).toNat) ++
    diffXs.map (fun (x : BitVec 32) => line "rotl_far" [x.toNat] (x.rotateLeft 40).toNat) ++
    diffXs.flatMap fun (x : BitVec 32) => diffYs.map fun (y : BitVec 32) =>
      line "shift_by_any" [x.toNat, y.toNat] (x <<< (y.toNat % 32)).toNat

/-- The dates of the committed records of the Go and Kotlin runs (`records/`). -/
def goRunDate : String := "2026-12-05"
def kotlinRunDate : String := "2026-12-05"

/-- The number of vectors of the difference programs. -/
def differenceCount : Nat :=
  match vectorsDifference with
  | .ok ls => ls.length
  | .error _ => 0

def claims : List Claim := [
  ⟨"go_lowering_exact", .proven, "ThirdTargetProbe.lowerProgram_eval_of, ThirdTargetProbe.lowerProgram_eval_of_legal, ThirdTargetProbe.goReady_of_goLegal (through ThirdTargetProbe.lowerExpr_eval_of, ThirdTargetProbe.lowerStmts_exec_of, ThirdTargetProbe.lowerExpr_isConst)",
    "for every Ir.Program with no shared issue that Go's AST semantics needs (a divisor not shown non-zero, a loop count of 2^32 or more) and no Go issue that it needs (constOverflow, countRange), and every list of arguments, the Go function lowered by ThirdTargetProbe.lowerProgram returns what the program returns under ThirdTargetProbe.Go.FnDef.eval; in particular for every program that goLegal accepts. No bound on a shift or rotation amount below 32 is assumed"⟩,
  ⟨"amount_bounds_not_every_target", .proven, "ThirdTargetProbe.Difference.go_legal_rust_wgsl_illegal, ThirdTargetProbe.Difference.go_values",
    "x << 40, x rotated left by 40, and x << y with y not bounded below 32 are legal for Go and satisfy TargetCapabilities.Program.irValid; the single issue of each is an amount bound (shiftAmountRange, rotationAmountRange, shiftByAmountRange), whose scope in target-capabilities is Scope.rustAndWgsl, not Scope.ir, which Go's legality does not include (goShared), and which makes each program illegal for Rust and for WGSL; the Go adapter emits the first, and the Go functions return the IR's values (0 for the shift by 40, x rotated by 8 for the rotation by 40). The amount bounds are restrictions that Rust and WGSL share, not restrictions of every target"⟩,
  ⟨"scope_ir_not_target_independent", .refuted, "ThirdTargetProbe.Difference.go_legal_rust_wgsl_illegal",
    "refuted under the current definitions of target-capabilities: the claim was that x << 40, x rotated left by 40, and x << y with y not bounded below 32 are legal for Go and fail TargetCapabilities.Program.irValid, each with the single Scope.ir reason of the amount bound. It held when it was made, while Scope.ir held the amount bounds; target-capabilities has since filed shiftAmountRange, rotationAmountRange and shiftByAmountRange under Scope.rustAndWgsl, and go_legal_rust_wgsl_illegal proves that the three programs satisfy Program.irValid. What the claim found, that the amount bounds are not every target's, is amount_bounds_not_every_target"⟩,
  ⟨"open_adapter_interface", .proven, "ThirdTargetProbe.OpenAdapter.emit_eval, ThirdTargetProbe.OpenAdapter.ofAdapter, ThirdTargetProbe.goAdapter, ThirdTargetProbe.ofAdapter_rust_emit",
    "an adapter interface whose legality is a field holds the Rust and WGSL adapters of target-capabilities with their own proofs (sound is reused, not reproved) and the Go adapter with lowerProgram_eval_of_legal; whatever an open adapter emits returns what the program returns; for a checked program the open Rust adapter emits what the Rust adapter emits"⟩,
  ⟨"closed_adapter_carries_wgsl_legality", .proven, "ThirdTargetProbe.goReady_of_wgslLegal, ThirdTargetProbe.goViaWgsl, ThirdTargetProbe.adapter_rejects_shiftFar, ThirdTargetProbe.goViaWgsl_emits_unused (through ThirdTargetProbe.goIssues_ready_of_wgsl, ThirdTargetProbe.goConst_of_hasVar)",
    "an Adapter of target-capabilities with the Go lowering and the Go semantics exists without changing that package: goViaWgsl copies the WGSL backend, and its proof obligation holds because every program legal for WGSL is ready for the Go lowering theorem. But no Adapter carries Go's own legality: every Adapter, whatever its target, rejects x << 40, which Go defines and the Go adapter emits, and goViaWgsl emits the program with an unused declaration, which goLegal rejects; Diagnostic has no constructor for a Go reason, so unusedVariable and Go keywords cannot be reported. A target's legality and reasons need an extension point (Target and Reason are closed types)"⟩,
  ⟨"go_legalize_sound", .proven, "ThirdTargetProbe.goLegalize_ok, ThirdTargetProbe.goLegalize_error_ne_nil, ThirdTargetProbe.goLegal_of_diagnostics_nil",
    "goLegalize accepts exactly the programs that goLegal accepts, returning the program itself, and rejects every other program with at least one diagnostic: a shared issue whose reason applies to Go, or an issue of Go's own"⟩,
  ⟨"models_go", .proven, "ThirdTargetProbe.Models.models_goLegal, ThirdTargetProbe.Models.models_emit, ThirdTargetProbe.Models.plusPlusGo_eval, ThirdTargetProbe.Models.starStarGo_eval, ThirdTargetProbe.Models.tileGo_eval",
    "the programs of xoshiro128-output and tile-pattern are legal for Go and the Go adapter emits their lowering; under ThirdTargetProbe.Go.FnDef.eval the Go xoshiro128++ and xoshiro128** functions return Xoshiro128Output.plusPlus and Xoshiro128Output.starStar on every input, and the Go tile-pattern function returns what TilePattern.program returns on every list of arguments"⟩,
  ⟨"negative_controls_lean", .proven, "ThirdTargetProbe.Negative.divByParam_diagnostics, ThirdTargetProbe.Negative.zeroValue_bypass_refuted, ThirdTargetProbe.Negative.no_adapter_without_divisor, ThirdTargetProbe.Negative.constOverflow_diagnostics, ThirdTargetProbe.Negative.constOverflow_values, ThirdTargetProbe.Negative.constZeroDiv_diagnostics, ThirdTargetProbe.Negative.unused_diagnostics, ThirdTargetProbe.Negative.requests",
    "x / d for a parameter d is rejected with the single diagnostic shared (div, divisorNotNonZero), and the claim that the lowering is exact on it is refuted at d = 0 (Go: no value, the IR: 0), which is what a lowering that trusted a refined divisor type would face at the type's zero value (the refined type itself is run in Go only, go_negative_controls_run); the proof obligation of an adapter with the Go lowering and semantics and a legality without the zero-divisor reason is false; uint32(4294967295) + uint32(1) is rejected with own (add, constOverflow), x / uint32(0) with shared (div, divisorNotNonZero), an unused declaration with own (bindings, unusedVariable); an exact binary32 multiply-add without conversions and a parallel loop are rejected as unsupported, the multiply-add with an explicit conversion is rejected for proven (its relation is assumed only), and a rotation is accepted for proven"⟩,
  ⟨"go_semantics_faithful", .assumed, "The Go Programming Language Specification, Language version go1.24 (Dec 30, 2024), as shipped with go1.24.7: Integer overflow, Arithmetic operators (Integer operators), Constant expressions, Representability, Numeric types, Calls, Order of evaluation, Blocks, Declarations and scope, Short variable declarations, For statements with for clause; math/bits/bits.go of go1.24.7 for RotateLeft32",
    "ThirdTargetProbe.Go.FnDef.eval agrees with Go on the emitted subset: uint32 parameters, typed constants uint32(v), ^ & | + - * / % on uint32 (+, -, * and << modulo 2^32, / and % panicking on a zero divisor), << and >> by an untyped constant below 2^32 or by a uint32 expression (no upper limit on the count), mathBits.RotateLeft32 by a constant below 2^31 (rotation by k mod 32), the helper selectU32 with every argument evaluated, short variable declarations, assignments, a counting for loop with a constant bound below 2^32, return. The semantics gives no value to constant +, -, * and << (an under-approximation of Go's exact constant evaluation) and to an assignment to a parameter or loop counter"⟩,
  ⟨"go_printer_faithful", .assumed, "none: ThirdTargetProbe.Go.FnDef.print is not proven to print text that parses back to the same AST",
    "the printed Go functions are the ASTs that the proofs are about; check.sh only checks that the Go compiler and go vet accept the printed files and that the compiled functions equal the vectors"⟩,
  ⟨"go_tool_only_reasons", .assumed, "the Go compiler messages observed by check.sh on the negative controls; the Go specification sections Keywords, Predeclared identifiers, Declarations and scope, Short variable declarations and the implementation restriction of Variable declarations",
    "the reasons that the Go lowering theorem does not use (reservedName, redeclaration, unusedVariable, and the shared nameNotLowerSnake and nameOutOfScope) are what the Go compiler requires of the printed text; that every program meeting them compiles is not proven. go vet is not modelled: it reports x << 40 on a uint32 x, which the compiler and the Go legality accept"⟩,
  ⟨"go_output_builds", .tested, s!"check.sh where the pinned Go is installed, recorded in experiments/third-target-probe/records/go.json (run of {goRunDate}): go build and go vet (go1.24.7 linux/amd64, GOTOOLCHAIN=local, standard library only) on `report go-models` with runner/harness.go and runner/table_models.go; CI does not install Go and verifies the claim against the record",
    "the emitted Go file of the xoshiro128 and tile-pattern functions compiles and go vet reports nothing, with the Go toolchain used"⟩,
  ⟨"go_models_match_vectors", .tested, s!"check.sh, recorded in experiments/third-target-probe/records/go.json (run of {goRunDate}): the compiled runner (runner/harness.go, go1.24.7 linux/amd64) against `report vectors-models`, which Lean computes from the references Xoshiro128Output.plusPlus, Xoshiro128Output.starStar and TilePattern.reference",
    s!"the emitted Go functions return the models' references on {xoshiroInputs.length} inputs of xoshiro128pp_output, {xoshiroInputs.length} inputs of xoshiro128ss_output and {tileInputs.length} inputs of tile_pattern_word ({TilePattern.knownInputs.length} known inputs of the model and {tileInputs.length - TilePattern.knownInputs.length} pseudo-random ones), with 0 mismatches; the hand-written Go references of the xoshiro128 output functions agree on the same {2 * xoshiroInputs.length} inputs, with 0 mismatches. Says nothing about other inputs, Go versions or platforms"⟩,
  ⟨"go_difference_runs", .tested, s!"check.sh, recorded in experiments/third-target-probe/records/go.json (run of {goRunDate}): go build and the runner (go1.24.7 linux/amd64) on `report go-difference` against `report vectors-difference`, whose values are those of Ir.Program.eval; go vet on the same file must report the shift by 40",
    s!"the Go functions of x << 40, x rotated by 40 and x << y return the IR's values on {differenceCount} vector inputs, including amounts of 32 or more, with 0 mismatches; go vet rejects the shift by 40, which the compiler accepts"⟩,
  ⟨"go_negative_controls_run", .tested, s!"check.sh, recorded in experiments/third-target-probe/records/go.json (run of {goRunDate}; go1.24.7 linux/amd64): the programs const_overflow, const_zero_divisor and unused printed through the unchecked lowering must each fail go build with the expected message; runner/zerovalue must print the refused constructor, the zero value 0 and the recovered division panic; runner/zerovalue/literal must fail go build",
    "the Go compiler rejects uint32(4294967295) + uint32(1) (overflows uint32), x / uint32(0) (division by zero) and a declared and unused variable; a variable of a refined type declared without its constructor holds 0 in another package, and the division that trusts the refinement panics with integer divide by zero; a composite literal that writes the unexported field from another package is rejected"⟩,
  ⟨"kotlin_legality", .proven, "ThirdTargetProbe.Difference.kotlin_legal",
    "Kotlin.legal (the shared reasons shiftAmountRange, shiftByAmountRange, divisorNotNonZero, loopCountRange, nameNotLowerSnake, nameOutOfScope, a rotation count below 2^31, and Kotlin's hard keywords) rejects x << 40, x << y and x rotated by 2^31, and accepts x rotated by 40 and the programs of xoshiro128-output and tile-pattern: Kotlin keeps the shift-amount bounds that Go drops, and drops the rotation-amount bound below 32"⟩,
  ⟨"kotlin_semantics_documented", .assumed, "kotlin-stdlib 2.1.0 sources shipped with kotlinc 2.1.0: commonMain/kotlin/UInt.kt (UInt is a value class over Int; shl and shr use only the five lowest-order bits of the count; div truncates), commonMain/kotlin/UNumbers.kt (rotateLeft(n) equals rotateLeft(n % 32))",
    "the printed Kotlin functions compute the IR's values on every input of a program that Kotlin.legal accepts; there is no Kotlin AST semantics and no lowering theorem, so this is assumed from the library documentation and tested on vectors only"⟩,
  ⟨"kotlin_models_match_vectors", .tested, s!"check.sh where the pinned kotlinc is found, recorded in experiments/third-target-probe/records/kotlin.json (run of {kotlinRunDate}): kotlinc -include-runtime (kotlinc-jvm 2.1.0 (JRE 21.0.13.1+2-1-24.04.1-Ubuntu)) on `report kotlin-models` with runner/kotlin/Harness.kt and runner/kotlin/TableModels.kt, run with java against `report vectors-models`; CI does not install Kotlin and verifies the claim against the record",
    s!"the printed Kotlin functions return the models' references on {xoshiroInputs.length} inputs of xoshiro128pp_output, {xoshiroInputs.length} inputs of xoshiro128ss_output and {tileInputs.length} inputs of tile_pattern_word, with 0 mismatches. Says nothing about other inputs, versions, Kotlin/Native or Kotlin/JS"⟩,
  ⟨"kotlin_shift_masks", .tested, s!"check.sh, recorded in experiments/third-target-probe/records/kotlin.json (run of {kotlinRunDate}): the Kotlin runner (kotlinc-jvm 2.1.0 (JRE 21.0.13.1+2-1-24.04.1-Ubuntu)) on `report kotlin-difference`, printed without Kotlin.legal, against `report vectors-difference` (the values of Ir.Program.eval) and against `report vectors-difference-masked` (the values of a count masked to five bits, computed in Lean)",
    s!"the Kotlin shift by 40 differs from the IR on {maskedMismatches.1} of {diffXs.length} inputs and the shift by an expression on {maskedMismatches.2} of {diffXs.length * diffYs.length}, the same numbers as a count masked to five bits predicts (computed in Lean); compared input by input with that prediction, the Kotlin functions differ on 0 of {differenceCount} inputs; the rotation by 40 agrees with the IR on all {diffXs.length} (0 mismatches)"⟩,
  ⟨"kotlin_negative_controls_run", .tested, s!"check.sh, recorded in experiments/third-target-probe/records/kotlin.json (run of {kotlinRunDate}; kotlinc-jvm 2.1.0 (JRE 21.0.13.1+2-1-24.04.1-Ubuntu)): runner/kotlin/Controls.kt",
    "an unsigned division by zero throws ArithmeticException; a value class whose init block refuses 0 throws IllegalArgumentException when constructed with 0; the constant expression 4294967295u + 1u compiles and evaluates to 0 (Go rejects the corresponding constant)"⟩,
  ⟨"kotlin_unexamined", .unknown, "none",
    "Kotlin float rounding and fusion, array bounds, boxing of value classes in generic and Java interop positions (and whether Java code can bypass an init block), coroutines and the memory model, Kotlin/Native and Kotlin/JS: not examined"⟩,
  ⟨"go_target_wide", .unknown, "none",
    "that the Go compiler accepts every program goLegal accepts, on any Go version, platform or other implementation (gccgo, TinyGo), is not shown"⟩
]

def manifest : String :=
  Json.objectLines 0 [
    ("model", Json.str "a bounded probe of Go as a third target of the shared u32 Program IR: a Go AST, its semantics, the lowering and its theorem, Go's legality on the reason codes of target-capabilities, an open adapter interface, a Kotlin/JVM printer as a contrast, and both run on xoshiro128-output and tile-pattern"),
    ("claims", claimsJson 1 claims)]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["go-models"] =>
    run (emitFile "main" [(Xoshiro128Output.plusPlusFnName, Xoshiro128Output.plusPlusProgram),
      (Xoshiro128Output.starStarFnName, Xoshiro128Output.starStarProgram),
      (TilePattern.fnName, TilePattern.program)])
  | ["go-difference"] =>
    run (emitFile "main" [("shift_far", shiftFar), ("rotl_far", rotlFar),
      ("shift_by_any", shiftByAny)])
  | ["kotlin-models"] =>
    IO.print (Kotlin.printFile [(Xoshiro128Output.plusPlusFnName, Xoshiro128Output.plusPlusProgram),
      (Xoshiro128Output.starStarFnName, Xoshiro128Output.starStarProgram),
      (TilePattern.fnName, TilePattern.program)]); pure 0
  | ["kotlin-difference"] =>
    IO.print (Kotlin.printFile [("shift_far", shiftFar), ("rotl_far", rotlFar),
      ("shift_by_any", shiftByAny)]); pure 0
  | ["vectors-models"] => IO.println ("\n".intercalate vectorsModels); pure 0
  | ["vectors-difference-masked"] => IO.println ("\n".intercalate vectorsDifferenceMasked); pure 0
  | ["vectors-difference"] => run (vectorsDifference.map fun ls => "\n".intercalate ls ++ "\n")
  | ["rejected-overflow"] =>
    IO.print (Go.printFile "probe" [lowerProgram "const_overflow" constOverflow]); pure 0
  | ["rejected-zero-divisor"] =>
    IO.print (Go.printFile "probe" [lowerProgram "const_zero_divisor" constZeroDiv]); pure 0
  | ["rejected-unused"] =>
    IO.print (Go.printFile "probe" [lowerProgram "unused" unused]); pure 0
  | ["diagnostics"] =>
    for (n, p) in [("div_by_param", divByParam), ("const_overflow", constOverflow),
        ("const_zero_divisor", constZeroDiv), ("unused", unused), ("shift_far", shiftFar)] do
      match goLegalize p with
      | .ok _ => IO.println s!"{n}: accepted"
      | .error ds => IO.println s!"{n}: rejected: {repr ds}"
    pure 0
  | ["manifest"] => IO.println manifest; pure 0
  | _ =>
    IO.eprintln ("usage: report (go-models | go-difference | kotlin-models | " ++
      "kotlin-difference | vectors-models | vectors-difference-masked | " ++
      "vectors-difference | rejected-overflow | rejected-zero-divisor | rejected-unused | " ++
      "diagnostics | manifest)")
    pure 2
