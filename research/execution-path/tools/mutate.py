# tool: p3 — apply one pre-registered negative control (PREREG.md H6) to an assembled workspace or a record file
"""usage: mutate.py <N1a|N1b|N2a|N2b|N3|N4b> <workspace>    (edits files in the workspace)
       mutate.py N4a <records.jsonl> <out.jsonl>           (drops the record of call 17)

Every replacement must hit its target text exactly once; otherwise the control is NOT RUN (exit 5). The runtime
controls (N1a, N2a, N2b) apply the same text to the real runtime (`gpu.rs`) and to the test double, because the
double uses the runtime's lines at these points.
"""
import json, os, sys

RT = "gpu.rs"  # the runtime file of the workspace's GPU crate (real or double)
CONTROLS = {
    # an early return (empty input) reported as dispatched
    "N1a": [(RT, "            sink.event(Event::HostReturn(HostReason::EmptyInput));\n",
             "            sink.event(Event::Dispatched { stages: stages.len() as u32, len: 0 });\n"
             "            sink.event(Event::ReadBack { len: 0, digest: path::digest(&[]) });\n")],
    # a validation early return reported as dispatched (generated root)
    "N1b": [("pipe_gpu/lib.rs", "sink.event(Event::HostReturn(HostReason::Validation));",
             "sink.event(Event::Dispatched { stages: 1, len: xs_p0.len() as u64 });")],
    # a dispatch whose result is not read back, but whose output (here: the input) is used
    "N2a": [(RT, "        sink.event(Event::Dispatched { stages: stages.len() as u32, len: input.len() as u64 });\n",
             "        sink.event(Event::Dispatched { stages: stages.len() as u32, len: input.len() as u64 });\n"
             "        return Ok(input.to_vec());\n")],
    # a readback reported, but a different vector (the input) used
    "N2b": [(RT, "            sink.event(Event::ReadBack { len: out.len() as u64, digest: path::digest(&out) });\n        }\n",
             "            sink.event(Event::ReadBack { len: out.len() as u64, digest: path::digest(&out) });\n        }\n"
             "        let out = input.to_vec();\n")],
    # a fallback reported as a GPU run (X1's selector)
    "N3": [("pipe/lib.rs", "crate::gpu::Ran::CpuNoDevice),", "crate::gpu::Ran::Gpu),"),
           ("pipe/lib.rs", "crate::gpu::Ran::CpuAfterGpuError(err)),", "{ let _ = err; crate::gpu::Ran::Gpu }),")],
    # a missing exit on the validation path (generated root)
    "N4b": [("pipe_gpu/lib.rs", "sink.event(Event::HostReturn(HostReason::Validation)); sink.event(Event::Exit(Outcome::ModelErr));",
             "sink.event(Event::HostReturn(HostReason::Validation));")],
}


def resolve(ws, rel):
    if rel != RT:
        return os.path.join(ws, rel)
    found = [os.path.join(ws, c, RT) for c in ("pipe_gpu", "pipe") if os.path.exists(os.path.join(ws, c, RT))]
    if len(found) != 1:
        raise SystemExit(f"NOT RUN: runtime file ambiguous or missing: {found}")
    return found[0]


def main(argv):
    ctl = argv[0]
    if ctl == "N4a":
        lines = open(argv[1], encoding="utf-8").read().splitlines()
        keep = [l for l in lines if json.loads(l).get("call") != 17]
        # post-review fix: the header names the control
        hdr = json.loads(keep[0])
        if hdr.get("header"):
            hdr["control"] = "N4a"
            keep[0] = json.dumps(hdr, separators=(",", ":"))
        if len(keep) != len(lines) - 1:
            print("NOT RUN: call 17 not found exactly once", file=sys.stderr)
            return 5
        open(argv[2], "w", encoding="utf-8").write("\n".join(keep) + "\n")
        print("N4a: dropped the record of call 17")
        return 0
    for rel, old, new in CONTROLS[ctl]:
        path = resolve(argv[1], rel)
        text = open(path, encoding="utf-8").read()
        n = text.count(old)
        if n != 1:
            print(f"NOT RUN: {ctl} target found {n} times in {rel}", file=sys.stderr)
            return 5
        open(path, "w", encoding="utf-8").write(text.replace(old, new))
        print(f"{ctl}: applied to {os.path.relpath(path, argv[1])}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
