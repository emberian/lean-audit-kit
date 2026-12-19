//! Redundancy probe: find calls repeated with identical inputs, empirically.
//!
//!   rust-audit instrument --target NAME [--target NAME]... --out DIR FILE...
//!   rust-audit probe-report LOG [--top N]
//!
//! `instrument` writes copies of FILEs to DIR (same relative paths) in which
//! every function whose name or `Owner::name` is a target first hashes each of
//! its arguments and, when the function returns, appends one line to the file
//! named by `REDUNDANCY_PROBE` (no environment variable: no work, no output):
//! site, nanoseconds, and per argument a content hash (types that implement
//! `Hash`) or an identity (address and size, for the rest). The runtime is a
//! private module appended to each instrumented file; nothing else changes,
//! so an instrumented copy builds wherever the original did. Lay the copies
//! over a scratch checkout, run the narrow test or bench that exercises the
//! path, then `probe-report` the log: per site the calls, the calls whose
//! whole input repeated an earlier call and the time they took, and per
//! argument how many distinct values it took (one distinct value across many
//! calls marks an input the work could be hoisted on).

use std::collections::{HashMap, HashSet};
use std::process::ExitCode;

pub const RUNTIME: &str = r#"
#[doc(hidden)]
#[allow(dead_code, non_snake_case, clippy::all)]
mod __redundancy_probe {
    use std::hash::{Hash, Hasher};
    use std::io::Write;
    pub struct H<'a, T: ?Sized>(pub &'a T);
    pub trait ViaHash { fn probe_key(&self) -> String; }
    impl<T: Hash + ?Sized> ViaHash for &&H<'_, T> {
        fn probe_key(&self) -> String {
            let mut s = std::collections::hash_map::DefaultHasher::new();
            self.0.hash(&mut s);
            format!("h{:016x}", s.finish())
        }
    }
    pub trait ViaId { fn probe_key(&self) -> String; }
    impl<T: ?Sized> ViaId for &H<'_, T> {
        fn probe_key(&self) -> String {
            format!("o{:x}+{}", self.0 as *const T as *const u8 as usize, std::mem::size_of_val(self.0))
        }
    }
    static OUT: std::sync::OnceLock<Option<std::sync::Mutex<std::fs::File>>> = std::sync::OnceLock::new();
    fn out() -> &'static Option<std::sync::Mutex<std::fs::File>> {
        OUT.get_or_init(|| {
            let p = std::env::var_os("REDUNDANCY_PROBE")?;
            std::fs::OpenOptions::new().create(true).append(true).open(p).ok().map(std::sync::Mutex::new)
        })
    }
    pub fn on() -> bool { out().is_some() }
    pub struct Guard { site: &'static str, keys: Vec<String>, start: std::time::Instant }
    pub fn enter(site: &'static str, keys: Vec<String>) -> Guard { Guard { site, keys, start: std::time::Instant::now() } }
    impl Drop for Guard {
        fn drop(&mut self) {
            let ns = self.start.elapsed().as_nanos();
            if let Some(m) = out() {
                if let Ok(mut f) = m.lock() {
                    let _ = writeln!(f, "{}\t{}\t{}", self.site, ns, self.keys.join(","));
                }
            }
        }
    }
}
"#;

fn line_col_to_byte(text: &str, line: usize, col: usize) -> Option<usize> {
    let mut off = 0;
    for (i, l) in text.split_inclusive('\n').enumerate() {
        if i + 1 == line {
            let b = l.char_indices().nth(col).map(|(b, _)| b).unwrap_or(l.len());
            return Some(off + b);
        }
        off += l.len();
    }
    None
}

struct Site {
    at: usize,
    text: String,
}

struct Finder<'a> {
    targets: &'a [String],
    owner: Vec<Option<String>>,
    mods: usize,
    src: &'a str,
    sites: Vec<Site>,
    found: Vec<String>,
}

impl Finder<'_> {
    fn hit(&mut self, sig: &syn::Signature, block: &syn::Block) {
        let name = sig.ident.to_string();
        let qual = match self.owner.last().cloned().flatten() {
            Some(o) => format!("{o}::{name}"),
            None => name.clone(),
        };
        if !self.targets.iter().any(|t| *t == name || *t == qual) {
            return;
        }
        let mut keys = Vec::new();
        for input in &sig.inputs {
            match input {
                syn::FnArg::Receiver(_) => keys.push("self".to_string()),
                syn::FnArg::Typed(pt) => {
                    if let syn::Pat::Ident(i) = &*pt.pat {
                        keys.push(i.ident.to_string());
                    }
                }
            }
        }
        let path = format!("{}__redundancy_probe", "super::".repeat(self.mods));
        let exprs: Vec<String> = keys.iter().map(|k| format!("{{ #[allow(unused_imports)] use {path}::{{ViaHash as _, ViaId as _}}; (&&&{path}::H(&{k})).probe_key() }}")).collect();
        let text = format!(
            " let __probe = if {path}::on() {{ Some({path}::enter({qual:?}, vec![{}])) }} else {{ None }};",
            exprs.join(", ")
        );
        let open = block.brace_token.span.open().start();
        if let Some(at) = line_col_to_byte(self.src, open.line, open.column + 1) {
            self.sites.push(Site { at, text });
            self.found.push(qual);
        }
    }
}

impl<'ast> syn::visit::Visit<'ast> for Finder<'_> {
    fn visit_item_mod(&mut self, m: &'ast syn::ItemMod) {
        if m.content.is_some() {
            self.mods += 1;
            syn::visit::visit_item_mod(self, m);
            self.mods -= 1;
        }
    }
    fn visit_item_fn(&mut self, f: &'ast syn::ItemFn) {
        self.owner.push(None);
        self.hit(&f.sig, &f.block);
        syn::visit::visit_item_fn(self, f);
        self.owner.pop();
    }
    fn visit_item_impl(&mut self, i: &'ast syn::ItemImpl) {
        self.owner.push(Some(crate::model::type_name(&i.self_ty)));
        for item in &i.items {
            if let syn::ImplItem::Fn(f) = item {
                self.hit(&f.sig, &f.block);
            }
        }
        self.owner.pop();
    }
}

/// Instrument one source text; `None` when no target is defined in it.
pub fn instrument(src: &str, targets: &[String]) -> Result<Option<(String, Vec<String>)>, String> {
    let ast = syn::parse_file(src).map_err(|e| e.to_string())?;
    let mut f = Finder { targets, owner: Vec::new(), mods: 0, src, sites: Vec::new(), found: Vec::new() };
    syn::visit::Visit::visit_file(&mut f, &ast);
    if f.sites.is_empty() {
        return Ok(None);
    }
    let mut out = src.to_string();
    f.sites.sort_by(|a, b| b.at.cmp(&a.at));
    for s in &f.sites {
        out.insert_str(s.at, &s.text);
    }
    out.push_str(RUNTIME);
    Ok(Some((out, f.found)))
}

pub fn instrument_main(args: &[String]) -> ExitCode {
    let (mut targets, mut out, mut files) = (Vec::new(), None, Vec::new());
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--target" => { i += 1; targets.extend(args.get(i).cloned()); }
            "--out" => { i += 1; out = args.get(i).cloned(); }
            f => files.push(f.to_string()),
        }
        i += 1;
    }
    let Some(out) = out else {
        eprintln!("instrument needs --out DIR");
        return ExitCode::from(2);
    };
    if targets.is_empty() || files.is_empty() {
        eprintln!("instrument needs at least one --target and one file");
        return ExitCode::from(2);
    }
    let mut any = false;
    for f in &files {
        let Ok(src) = std::fs::read_to_string(f) else {
            eprintln!("cannot read {f}");
            return ExitCode::from(2);
        };
        match instrument(&src, &targets) {
            Ok(Some((text, found))) => {
                let dest = std::path::Path::new(&out).join(f.trim_start_matches('/'));
                if let Some(p) = dest.parent() {
                    let _ = std::fs::create_dir_all(p);
                }
                if std::fs::write(&dest, text).is_err() {
                    eprintln!("cannot write {}", dest.display());
                    return ExitCode::from(2);
                }
                println!("{} -> {} ({})", f, dest.display(), found.join(", "));
                any = true;
            }
            Ok(None) => {}
            Err(e) => {
                eprintln!("{f}: {e}");
                return ExitCode::from(2);
            }
        }
    }
    if !any {
        eprintln!("no target defined in the given files");
        return ExitCode::from(3);
    }
    ExitCode::SUCCESS
}

pub struct SiteStats {
    pub site: String,
    pub calls: usize,
    pub nanos: u128,
    pub repeated: usize,
    pub repeated_nanos: u128,
    pub distinct_per_arg: Vec<usize>,
}

pub fn aggregate(log: &str) -> Vec<SiteStats> {
    let mut by: HashMap<String, Vec<(u128, Vec<String>)>> = HashMap::new();
    for line in log.lines() {
        let mut it = line.splitn(3, '\t');
        let (Some(site), Some(ns), keys) = (it.next(), it.next(), it.next().unwrap_or("")) else { continue };
        let Ok(ns) = ns.parse::<u128>() else { continue };
        let keys: Vec<String> = if keys.is_empty() { Vec::new() } else { keys.split(',').map(str::to_string).collect() };
        by.entry(site.to_string()).or_default().push((ns, keys));
    }
    let mut out = Vec::new();
    for (site, calls) in by {
        let mut seen: HashSet<Vec<String>> = HashSet::new();
        let (mut repeated, mut repeated_nanos, mut nanos) = (0, 0u128, 0u128);
        let width = calls.iter().map(|c| c.1.len()).max().unwrap_or(0);
        let mut per: Vec<HashSet<&str>> = vec![HashSet::new(); width];
        for (ns, keys) in &calls {
            nanos += ns;
            // An identity (o...) is the same object, not proven the same content.
            if !seen.insert(keys.clone()) {
                repeated += 1;
                repeated_nanos += ns;
            }
            for (k, v) in keys.iter().enumerate() {
                per[k].insert(v.as_str());
            }
        }
        out.push(SiteStats { site, calls: calls.len(), nanos, repeated, repeated_nanos, distinct_per_arg: per.iter().map(|s| s.len()).collect() });
    }
    out.sort_by(|a, b| b.repeated_nanos.cmp(&a.repeated_nanos).then(b.nanos.cmp(&a.nanos)));
    out
}

pub fn report_main(args: &[String]) -> ExitCode {
    let Some(log) = args.first() else {
        eprintln!("probe-report LOG");
        return ExitCode::from(2);
    };
    let Ok(text) = std::fs::read_to_string(log) else {
        eprintln!("cannot read {log}");
        return ExitCode::from(2);
    };
    println!("site | calls | total ms | repeated calls (whole input seen before) | their ms | distinct values per argument");
    for s in aggregate(&text) {
        println!(
            "{} | {} | {:.3} | {} | {:.3} | {:?}",
            s.site, s.calls, s.nanos as f64 / 1e6, s.repeated, s.repeated_nanos as f64 / 1e6, s.distinct_per_arg
        );
    }
    ExitCode::SUCCESS
}
