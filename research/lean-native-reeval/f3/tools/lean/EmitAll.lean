import F3
open Lean F3

/-! Prints every generated text, each after a line `=== <path>`; `tools/run.sh` splits them into files. -/

unsafe def emitAll : MetaM Unit := do
  for (path, m, n, t, name) in
      [("caseA/src/sum4_30.rs", ``CaseA.sum4V, ``CaseA.need30, Emit.Target.rust, "sum4_30"),
       ("caseA/src/sum4_62.rs", ``CaseA.sum4V, ``CaseA.need62, .rust, "sum4_62"),
       ("caseB/src/mix_cpu.rs", ``CaseB.mixB, ``CaseB.needCpu, .rust, "mix"),
       ("caseB/mix_gpu.wgsl", ``CaseB.mixB, ``CaseB.needGpu, .wgsl, "mix")] do
    IO.println s!"=== {path}"
    IO.println (← Emit.emitPlan m n t name)
  CaseD.Layout.printAll

#eval emitAll
