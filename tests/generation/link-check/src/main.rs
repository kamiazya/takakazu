// Links WESL entry modules against the WESL package of the reference crate (expected/) with the
// wesl compiler (default options: imports, stripping and validation on), and writes each
// result as WGSL.
//
// Usage: link-check OUT_DIR ENTRY.wesl...
//
// Each entry starts with a line `// lean-link-keeps: N`, the number of package declarations
// that the linking model of Evidentc.Wesl keeps for the entry's imports. The linked result
// must hold exactly N functions besides the entry's own functions; the result is written to
// OUT_DIR/<stem>.wgsl. Exit code 0 if every entry linked with the expected count, 1 if one
// did not, 2 on a usage or input error.
use std::path::Path;
use std::process::exit;

use wesl::syntax::GlobalDeclaration;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        eprintln!("usage: link-check OUT_DIR ENTRY.wesl...");
        exit(2);
    }
    let out = Path::new(&args[1]);
    let mut failed = false;
    for entry in &args[2..] {
        let path = Path::new(entry);
        let text = std::fs::read_to_string(path).unwrap_or_else(|e| {
            eprintln!("cannot read {entry}: {e}");
            exit(2);
        });
        let expected: usize = text
            .lines()
            .next()
            .and_then(|l| l.strip_prefix("// lean-link-keeps: "))
            .and_then(|n| n.trim().parse().ok())
            .unwrap_or_else(|| {
                eprintln!("{entry}: first line is not `// lean-link-keeps: N`");
                exit(2);
            });
        // Functions declared in the entry itself, which keep their names (the main module
        // is not mangled).
        let own: Vec<String> = text
            .lines()
            .filter_map(|l| l.strip_prefix("fn "))
            .filter_map(|l| l.split('(').next())
            .map(|s| s.trim().to_string())
            .collect();

        let mut options = wesl::CompileOptions::default();
        options.dependencies = vec![&generation_reference::shaders::PACKAGE];
        let result = match wesl::Compiler::new(options).compile(path) {
            Ok(r) => r,
            Err(e) => {
                eprintln!("{entry}: wesl failed to link:\n{e}");
                failed = true;
                continue;
            }
        };
        let fns: Vec<String> = result
            .syntax
            .global_declarations
            .iter()
            .filter_map(|d| match &**d {
                GlobalDeclaration::Function(f) => Some(f.ident.name().to_string()),
                _ => None,
            })
            .collect();
        let kept: Vec<&String> = fns.iter().filter(|f| !own.contains(f)).collect();
        let stem = path.file_stem().unwrap().to_string_lossy();
        let wgsl = out.join(format!("{stem}.wgsl"));
        std::fs::write(&wgsl, result.to_string()).unwrap_or_else(|e| {
            eprintln!("cannot write {}: {e}", wgsl.display());
            exit(2);
        });
        if kept.len() == expected {
            println!(
                "{entry}: linked to {}, keeps {} package functions as the Lean model does: {}",
                wgsl.display(),
                kept.len(),
                kept.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(", ")
            );
        } else {
            println!(
                "{entry}: keeps {} package functions ({}), the Lean model keeps {expected}",
                kept.len(),
                kept.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(", ")
            );
            failed = true;
        }
    }
    exit(if failed { 1 } else { 0 });
}
