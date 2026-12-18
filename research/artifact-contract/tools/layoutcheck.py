# tool: p2 layout check — turns record layouts into rustc const assertions (H-layout), with one negative control
"""layoutcheck.py <S> <p2dir>: writes layoutcheck/*.rs and compiles each with
`rustc +1.97.1 --edition 2021 --crate-type lib --emit=metadata`; the negative control must fail."""
import json, os, subprocess, sys

S, P = sys.argv[1], sys.argv[2]
D = f"{P}/layoutcheck"
os.makedirs(D, exist_ok=True)
SRC = {"base": f"{S}/m3/work/m4/base/B/shop_common/lib.rs", "type": f"{S}/m3/work/m4/type/fullB/shop_common/lib.rs"}
REC = {"base": f"{P}/records/M3B.json", "type": f"{P}/records/M3B-type.json"}
for name in ("base", "type"):
    lay = [x for x in json.load(open(REC[name]))["layouts"] if x["boundary"] == "api"][0]["host"]
    checks = [f"const _: () = assert!(core::mem::size_of::<Price>() == {lay['predicted_size_repr_c']});",
              f"const _: () = assert!(core::mem::align_of::<Price>() == {lay['predicted_align']});"]
    checks += [f"const _: () = assert!(core::mem::offset_of!(Price, {f}) == {o});" for f, _t, o in lay["predicted_fields_repr_c"]]
    checks.append('const _: () = assert!(cfg!(target_endian = "little"));')
    open(f"{D}/{name}.rs", "w").write(open(SRC[name]).read() + "\n// p2 layout check (record values)\n" + "\n".join(checks) + "\n")
u = [x for x in json.load(open(f"{P}/records/B.MB.json"))["layouts"] if x["name"].endswith("params")][0]["host"]
open(f"{D}/uniform.rs", "w").write(f"const _: () = assert!(core::mem::size_of::<[u32; 4]>() == {u['size']});\n"
                                   f"const _: () = assert!(core::mem::align_of::<[u32; 4]>() == {u['align']});\n")
open(f"{D}/neg-base.rs", "w").write(open(f"{D}/base.rs").read().replace("size_of::<Price>() == 8", "size_of::<Price>() == 12"))
# review control: mixed alignments, where repr(C)-order prediction (12) and repr(Rust) differ
sys.path.insert(0, f"{P}/tools")
from record import struct_layout  # noqa: E402
mix = struct_layout(["pub a: u8", "pub b: u32", "pub c: u8"])
open(f"{D}/mixed.rs", "w").write("pub struct M { pub a: u8, pub b: u32, pub c: u8 }\n"
                                 f"const _: () = assert!(core::mem::size_of::<M>() == {mix['predicted_size_repr_c']});\n")
open(f"{D}/mixed8.rs", "w").write("pub struct M { pub a: u8, pub b: u32, pub c: u8 }\n"
                                  "const _: () = assert!(core::mem::size_of::<M>() == 8);\n")
print(f"mixed {{u8,u32,u8}}: record predicts size {mix['predicted_size_repr_c']} (repr(C) order)")
ok = True
for name, expect in (("base", 0), ("type", 0), ("uniform", 0), ("neg-base", 1), ("mixed", 1), ("mixed8", 0)):
    r = subprocess.run(["rustc", "+1.97.1", "--edition", "2021", "--crate-type", "lib", "--emit=metadata", "-A", "dead_code",
                        "-o", f"{D}/{name}.rmeta", f"{D}/{name}.rs"], capture_output=True, text=True)
    if os.path.exists(f"{D}/{name}.rmeta"):
        os.remove(f"{D}/{name}.rmeta")
    got = 0 if r.returncode == 0 else 1
    ok &= got == expect
    print(f"{name}: rustc exit {r.returncode} ({'as expected' if got == expect else 'UNEXPECTED'})")
sys.exit(0 if ok else 1)
