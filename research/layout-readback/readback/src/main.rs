// Target-specific read-back of a generated crate (method m3) and the WESL link of a consumer
// entry (part of method m4), for the layout-readback study.
//
// Usage:
//   readback rs-items CRATE_DIR      Rust items of the module tree reachable from src/lib.rs (syn)
//   readback wesl-items CRATE_DIR    WESL items of every .wesl file under src/shaders (wgsl-parse)
//   readback wesl-link CRATE_DIR ENTRY.wesl
//                                    links ENTRY, which imports from the package `layout_fixture`
//                                    (the files under src/shaders), with wesl (default options:
//                                    imports, visibility, stripping, validation on), then parses
//                                    and validates the result with naga
//
// Output lines are tab-separated: `item FILE MODPATH NAME VIS COND`, `use FILE MODPATH TEXT VIS`,
// `macro FILE MODPATH TEXT`, `file FILE`, `error TEXT` (`error KIND TEXT` for wesl-link, KIND as
// in `wesl_link`). FILE is relative to CRATE_DIR, MODPATH is
// `::`-separated (empty for the crate root).
use std::borrow::Cow;
use std::path::{Path, PathBuf};
use std::process::exit;
use std::str::FromStr;

use quote::ToTokens;
use wesl::error::ResolveError;
use wesl::resolver::FileResolver;
use wesl::syntax::{GlobalDeclaration, ModulePath, PathOrigin, TranslationUnit, Visibility};

fn rel(root: &Path, p: &Path) -> String {
    p.strip_prefix(root).unwrap_or(p).to_string_lossy().replace('\\', "/")
}

fn vis_text(v: &syn::Visibility) -> String {
    match v {
        syn::Visibility::Public(_) => "pub".into(),
        syn::Visibility::Restricted(r) => format!("pub({})", r.path.to_token_stream()).replace(' ', ""),
        syn::Visibility::Inherited => "private".into(),
    }
}

fn cfg_text(attrs: &[syn::Attribute]) -> String {
    attrs
        .iter()
        .filter(|a| a.path().is_ident("cfg"))
        .map(|a| a.meta.to_token_stream().to_string())
        .collect::<Vec<_>>()
        .join(" ")
}

fn path_attr(attrs: &[syn::Attribute]) -> Option<String> {
    attrs.iter().find(|a| a.path().is_ident("path")).and_then(|a| match &a.meta {
        syn::Meta::NameValue(nv) => match &nv.value {
            syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Str(s), .. }) => Some(s.value()),
            _ => None,
        },
        _ => None,
    })
}

struct Walk<'a> {
    root: &'a Path,
    out: Vec<String>,
}

impl Walk<'_> {
    fn file(&mut self, file: &Path, modpath: &[String], child_dir: &Path) {
        let src = match std::fs::read_to_string(file) {
            Ok(s) => s,
            Err(e) => {
                self.out.push(format!("error\tcannot read {}: {e}", rel(self.root, file)));
                return;
            }
        };
        let parsed = match syn::parse_file(&src) {
            Ok(f) => f,
            Err(e) => {
                self.out.push(format!("error\tsyn cannot parse {}: {e}", rel(self.root, file)));
                return;
            }
        };
        self.out.push(format!("file\t{}", rel(self.root, file)));
        self.items(file, &parsed.items, modpath, child_dir);
    }

    fn items(&mut self, file: &Path, items: &[syn::Item], modpath: &[String], child_dir: &Path) {
        let f = rel(self.root, file);
        let mp = modpath.join("::");
        for item in items {
            match item {
                syn::Item::Fn(func) => self.out.push(format!(
                    "item\t{f}\t{mp}\t{}\t{}\t{}",
                    func.sig.ident,
                    vis_text(&func.vis),
                    cfg_text(&func.attrs)
                )),
                syn::Item::Use(u) => self.out.push(format!(
                    "use\t{f}\t{mp}\t{}\t{}",
                    u.tree.to_token_stream().to_string().replace(' ', ""),
                    vis_text(&u.vis)
                )),
                syn::Item::Macro(m) => self.out.push(format!(
                    "macro\t{f}\t{mp}\t{}",
                    m.mac.path.to_token_stream().to_string().replace(' ', "")
                )),
                syn::Item::Mod(m) => {
                    let name = m.ident.to_string();
                    let mut sub = modpath.to_vec();
                    sub.push(name.clone());
                    if let Some((_, inner)) = &m.content {
                        self.items(file, inner, &sub, &child_dir.join(&name));
                    } else {
                        let candidates: Vec<PathBuf> = match path_attr(&m.attrs) {
                            Some(p) => vec![file.parent().unwrap().join(p)],
                            None => vec![
                                child_dir.join(format!("{name}.rs")),
                                child_dir.join(&name).join("mod.rs"),
                            ],
                        };
                        match candidates.iter().find(|c| c.exists()) {
                            Some(c) => {
                                let next_dir = if c.file_name().is_some_and(|n| n == "mod.rs") {
                                    c.parent().unwrap().to_path_buf()
                                } else {
                                    child_dir.join(&name)
                                };
                                self.file(c, &sub, &next_dir);
                            }
                            None => self
                                .out
                                .push(format!("error\tmissing module file for {}", sub.join("::"))),
                        }
                    }
                }
                _ => {}
            }
        }
    }
}

fn rs_items(root: &Path) -> Vec<String> {
    let mut w = Walk { root, out: Vec::new() };
    w.file(&root.join("src/lib.rs"), &[], &root.join("src"));
    w.out
}

fn wesl_files(dir: &Path, acc: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|e| e.path())).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            wesl_files(&p, acc);
        } else if p.extension().is_some_and(|e| e == "wesl") {
            acc.push(p);
        }
    }
}

fn wesl_items(root: &Path) -> Vec<String> {
    let shaders = root.join("src/shaders");
    let mut files = Vec::new();
    wesl_files(&shaders, &mut files);
    let mut out = Vec::new();
    for file in files {
        let f = rel(root, &file);
        let mp = rel(&shaders, &file.with_extension("")).replace('/', "::");
        let src = std::fs::read_to_string(&file).unwrap_or_default();
        match TranslationUnit::from_str(&src) {
            Err(e) => out.push(format!("error\twgsl-parse cannot parse {f}: {e}")),
            Ok(tu) => {
                out.push(format!("file\t{f}"));
                for d in &tu.global_declarations {
                    if let GlobalDeclaration::Function(func) = &**d {
                        let vis = match func.visibility {
                            Visibility::Public => "pub",
                            Visibility::Package => "internal",
                            Visibility::Private => "private",
                        };
                        let cond = func
                            .attributes
                            .iter()
                            .any(|a| format!("{a:?}").contains("If("));
                        out.push(format!(
                            "item\t{f}\t{mp}\t{}\t{vis}\t{}",
                            func.ident.name(),
                            if cond { "@if" } else { "" }
                        ));
                    }
                }
            }
        }
    }
    out
}

/// Resolves the main module to the entry, and `layout_fixture::<path>` to the files under
/// src/shaders through wesl's own `FileResolver` (which falls back to `.wgsl`).
struct EntryResolver {
    entry: String,
    files: FileResolver,
}

impl wesl::Resolver for EntryResolver {
    fn resolve_source<'b>(&'b self, path: &ModulePath) -> Result<Cow<'b, str>, ResolveError> {
        match &path.origin {
            PathOrigin::Absolute if path.components.is_empty() => Ok(Cow::Borrowed(&self.entry)),
            PathOrigin::Package(p) if p == "layout_fixture" => {
                let local = ModulePath { origin: PathOrigin::Absolute, components: path.components.clone() };
                self.files.resolve_source(&local).map(|c| Cow::Owned(c.into_owned()))
            }
            _ => Err(ResolveError::ModuleNotFound(path.clone(), "not in layout_fixture".into())),
        }
    }
}

/// The kind of a wesl error, from its enum variant (not from its message): diagnostics and
/// resolve errors wrapped in import errors are unwrapped to the error inside.
fn wesl_kind(e: &wesl::Error) -> String {
    use wesl::error::{ImportError, UsageError, ValidateError};
    match e {
        wesl::Error::Error(d) => wesl_kind(&d.error),
        wesl::Error::ResolveError(r) | wesl::Error::ImportError(ImportError::ResolveError(r)) => resolve_kind(r),
        wesl::Error::ImportError(ImportError::DuplicateSymbol(_)) => "import-duplicate".into(),
        wesl::Error::UsageError(UsageError::Visibility { .. }) => "usage-visibility".into(),
        wesl::Error::UsageError(UsageError::NotFound(..)) => "usage-not-found".into(),
        wesl::Error::ValidateError(v) => match v {
            ValidateError::UndefinedSymbol(_) => "validate-undefined-symbol".into(),
            ValidateError::ParamCount(..) => "validate-param-count".into(),
            ValidateError::NotCallable(_) => "validate-not-callable".into(),
            ValidateError::Duplicate(_) => "validate-duplicate".into(),
            ValidateError::Cycle(..) => "validate-cycle".into(),
        },
        wesl::Error::ParseError(_) => "parse".into(),
        _ => "other".into(),
    }
}

fn resolve_kind(r: &ResolveError) -> String {
    match r {
        ResolveError::Error(d) => wesl_kind(&d.error),
        ResolveError::FileNotFound(..) => "resolve-file-not-found".into(),
        ResolveError::ModuleNotFound(..) => "resolve-module-not-found".into(),
        _ => "resolve-other".into(),
    }
}

/// Ok: the linked WGSL. Err: (stage and kind, message). The kind is `wesl:<variant>` when wesl
/// fails to link, `naga-parse` or `naga-validate` when wesl linked and naga rejects the result.
fn wesl_link(root: &Path, entry: &Path) -> Result<String, (String, String)> {
    let text = std::fs::read_to_string(entry).map_err(|e| ("entry".to_string(), format!("cannot read entry: {e}")))?;
    let resolver = EntryResolver { entry: text, files: FileResolver::new(root.join("src/shaders")) };
    let wgsl = wesl::Compiler::new_with_resolver(wesl::CompileOptions::default(), resolver)
        .compile_root()
        .map_err(|e| (format!("wesl:{}", wesl_kind(&e)), format!("wesl failed to link: {e}")))?
        .to_string();
    let module = naga::front::wgsl::parse_str(&wgsl)
        .map_err(|e| ("naga-parse".to_string(), format!("naga cannot parse: {}", e.emit_to_string(&wgsl))))?;
    naga::valid::Validator::new(naga::valid::ValidationFlags::all(), naga::valid::Capabilities::empty())
        .validate(&module)
        .map_err(|e| ("naga-validate".to_string(), format!("naga rejects: {}", e.emit_to_string(&wgsl))))?;
    Ok(wgsl)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("rs-items") if args.len() == 3 => {
            for l in rs_items(Path::new(&args[2])) {
                println!("{l}");
            }
        }
        Some("wesl-items") if args.len() == 3 => {
            for l in wesl_items(Path::new(&args[2])) {
                println!("{l}");
            }
        }
        Some("wesl-link") if args.len() == 4 => match wesl_link(Path::new(&args[2]), Path::new(&args[3])) {
            Ok(_) => println!("linked"),
            Err((kind, e)) => {
                println!("error\t{kind}\t{}", e.replace('\n', " | "));
                exit(1);
            }
        },
        _ => {
            eprintln!("usage: readback (rs-items CRATE | wesl-items CRATE | wesl-link CRATE ENTRY)");
            exit(2);
        }
    }
}
