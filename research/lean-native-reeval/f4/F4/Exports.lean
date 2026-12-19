import F4.Controls.Defs

/-!
# Exports: the requested API, as Lean declaration names (no realization is named here)

An Export names a model, a need, the claims it requires, the device target for the selected
realization, and target-only roots (host or shader glue that has no Lean declaration). The
realization is not named: it is selected by the plan registered for `(model, need)`
(`F4/Reg.lean`, the F2 mechanism R + E + P), and read with `F2.R.planFor`.

`exportLeak` is the H4.1 negative control: it requires the realization theorem `cpu_rel` as a
claim, so a realization becomes visible in the Export's own terms before selection.
-/

namespace F4.Exports
open Lean

structure Export where
  name : String
  model : Name
  need : Name
  device : String
  claims : List Name
  extras : List String
  control : Bool
  deriving Repr

def exportCpu : Export :=
  { name := "cpu-only", model := ``F4.Model.scale, need := ``F4.Needs.needExact, device := "rust",
    claims := [``F4.Model.scale_within, ``F4.Model.scale_mono], extras := [], control := false }

def exportGpu : Export :=
  { name := "gpu", model := ``F4.Model.scale, need := ``F4.Needs.needApprox, device := "wgsl",
    claims := [``F4.Model.scale_within], extras := ["wgsl:entry", "rust:host_pack"], control := false }

def ctlGpuLeak : Export :=
  { name := "ctl-gpu-leak", model := ``F4.Model.scale, need := ``F4.Controls.needGpuLeak,
    device := "rust", claims := [``F4.Model.scale_within], extras := [], control := true }

def ctlProofLeak : Export :=
  { name := "ctl-proof-leak", model := ``F4.Model.scale, need := ``F4.Controls.needProofLeak,
    device := "rust", claims := [``F4.Model.scale_within], extras := [], control := true }

def ctlExportLeak : Export :=
  { name := "ctl-export-leak", model := ``F4.Model.scale, need := ``F4.Needs.needExact,
    device := "rust", claims := [``F4.Model.scale_within, ``F4.Cpu.cpu_rel], extras := [],
    control := true }

/-- POST HOC (after the first run): the T3 control for the Lean-IR view (`Controls/Defs.lean`). -/
def ctlProofLeakIr : Export :=
  { name := "ctl-proof-leak-ir", model := ``F4.Model.scale, need := ``F4.Controls.needProofLeakIr,
    device := "rust", claims := [``F4.Model.scale_within, ``F4.Controls.slack_eq_zero], extras := [],
    control := true }

def all : List Export := [exportCpu, exportGpu, ctlGpuLeak, ctlProofLeak, ctlExportLeak, ctlProofLeakIr]

end F4.Exports
