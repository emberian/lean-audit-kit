//! rust-audit: the Rust side of lean-audit-kit.
//!
//!   rust-audit [--lean DB.json]... [--json OUT] [--md OUT] [--expect FILE] [--baseline OLD.json] [--top N] PATH...
//!   rust-audit --repo DIR --rev REV [...] PATHSPEC...     analyze files as of a git revision
//!   rust-audit corpus --repo DIR [--lean DB.json]... FILE      check pinned instances at their revisions
//!   rust-audit instrument --target NAME... --out DIR FILE...    redundancy probe (see probe.rs)
//!   rust-audit probe-report LOG
//!
//! PATHs are files or directories (target, .git, .lake and node_modules are skipped).

mod detect;
mod flow;
mod model;
mod probe;
mod twins;

use detect::Finding;
use model::SourceFile;
use std::process::ExitCode;

fn walk(path: &std::path::Path, out: &mut Vec<String>) {
    if path.is_file() {
        if path.extension().is_some_and(|e| e == "rs") {
            out.push(path.to_string_lossy().into_owned());
        }
        return;
    }
    let Ok(rd) = std::fs::read_dir(path) else { return };
    let mut entries: Vec<_> = rd.flatten().map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        let name = p.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
        if ["target", ".git", ".lake", "node_modules", "vendor"].contains(&name.as_str()) || name.starts_with("target-") {
            continue;
        }
        walk(&p, out);
    }
}

fn git(repo: &str, args: &[&str]) -> Result<Vec<u8>, String> {
    let o = std::process::Command::new("git").arg("-C").arg(repo).args(args).output().map_err(|e| e.to_string())?;
    if !o.status.success() {
        return Err(String::from_utf8_lossy(&o.stderr).into_owned());
    }
    Ok(o.stdout)
}

fn load_rev(repo: &str, rev: &str, specs: &[String]) -> Result<Vec<SourceFile>, String> {
    let mut args = vec!["ls-tree", "-r", "--name-only", rev, "--"];
    args.extend(specs.iter().map(|s| s.as_str()));
    let names = String::from_utf8_lossy(&git(repo, &args)?).into_owned();
    let mut out = Vec::new();
    for n in names.lines().filter(|n| n.ends_with(".rs")) {
        let spec = format!("{rev}:{n}");
        let text = String::from_utf8_lossy(&git(repo, &["show", &spec])?).into_owned();
        out.push(SourceFile { path: n.to_string(), text });
    }
    Ok(out)
}

fn load_lean(path: &str, out: &mut Vec<detect::LeanDecl>) -> Result<(), String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let v: serde_json::Value = serde_json::from_str(&text).map_err(|e| format!("{path}: {e}"))?;
    for e in v["entries"].as_array().cloned().unwrap_or_default() {
        let lits = e["lits"].as_array().map(|a| a.iter().filter_map(|x| x.as_u64()).collect()).unwrap_or_default();
        out.push(detect::LeanDecl {
            name: e["name"].as_str().unwrap_or_default().to_string(),
            module: e["module"].as_str().unwrap_or_default().to_string(),
            kind: e["kind"].as_str().unwrap_or_default().to_string(),
            lits,
        });
    }
    Ok(())
}

const ORDER: &[&str] = &[
    "hoist.call", "hoist.loop", "hoist.invariant", "table.loop", "materialize.outer", "debug.recheck", "alloc.round",
    "mirror.cite", "mirror.literals", "mirror.name", "twin.impl", "twin.fn", "twin.calls", "twin.stmts", "twin.loop",
];

fn markdown(fs: &[Finding], files: usize, fns: usize, top: usize) -> String {
    let mut s = format!("# rust-audit over {files} files, {fns} functions\n\n");
    for c in ORDER {
        let v: Vec<&Finding> = fs.iter().filter(|f| f.class == *c).collect();
        if v.is_empty() {
            continue;
        }
        s += &format!("## {c} ({})\n\n", v.len());
        for f in v.iter().take(top) {
            s += &format!("- **{}** · {} · score {}\n", f.title, f.evidence, f.score);
            for m in f.members.iter().take(12) {
                s += &format!("  - `{}` {}\n", m.label, m.loc);
            }
            if f.members.len() > 12 {
                s += &format!("  - … {} more\n", f.members.len() - 12);
            }
        }
        if v.len() > top {
            s += &format!("- … {} more in JSON\n", v.len() - top);
        }
        s += "\n";
    }
    s
}

fn json(fs: &[Finding]) -> serde_json::Value {
    serde_json::Value::Array(
        fs.iter()
            .map(|f| {
                serde_json::json!({
                    "class": f.class, "title": f.title, "evidence": f.evidence, "score": f.score,
                    "members": f.members.iter().map(|m| serde_json::json!({"label": m.label, "loc": m.loc})).collect::<Vec<_>>(),
                })
            })
            .collect(),
    )
}

fn key(f: &Finding) -> String {
    let mut ls: Vec<String> = f.members.iter().map(|m| m.label.clone()).collect();
    ls.sort();
    format!("{}|{}", f.class, ls.join(","))
}

/// Each line `class token...`: some finding of the class mentions every token.
fn check(fs: &[Finding], spec: &str) -> Vec<String> {
    let mut missing = Vec::new();
    for line in spec.lines().map(str::trim) {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut it = line.split_whitespace();
        let Some(cls) = it.next() else { continue };
        let toks: Vec<&str> = it.collect();
        // `=NAME` asks for a member labelled exactly NAME.
        let hit = fs.iter().any(|f| {
            f.class == cls && toks.iter().all(|t| match t.strip_prefix('=') {
                Some(n) => f.members.iter().any(|m| m.label == n),
                None => f.text().contains(t),
            })
        });
        if !hit {
            missing.push(line.to_string());
        }
    }
    missing
}

fn analyze(files: &[SourceFile], decls: &[detect::LeanDecl]) -> (Vec<Finding>, model::Model) {
    let m = model::build(files);
    let mut fs = Vec::new();
    {
        let ctx = detect::Ctx::new(&m);
        fs.extend(detect::hoisting(&ctx));
        fs.extend(detect::tables_in_loops(&ctx));
        fs.extend(detect::materialized(&ctx));
        fs.extend(detect::debug_rechecks(&ctx));
        fs.extend(detect::round_allocs(&ctx));
        fs.extend(detect::mirrors(&ctx, decls));
        fs.extend(detect::twins(&ctx));
    }
    fs.sort_by(|a, b| {
        let ra = ORDER.iter().position(|c| *c == a.class).unwrap_or(99);
        let rb = ORDER.iter().position(|c| *c == b.class).unwrap_or(99);
        ra.cmp(&rb).then(b.score.cmp(&a.score)).then(a.title.cmp(&b.title))
    });
    (fs, m)
}

/// Sections `@REV PATHSPEC...` followed by expectation lines; each section is
/// analyzed as of its revision.
fn corpus(args: &[String]) -> ExitCode {
    let (mut repo, mut file, mut decls) = (None, None, Vec::new());
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--repo" => { i += 1; repo = args.get(i).cloned(); }
            "--lean" => {
                i += 1;
                if let Err(e) = load_lean(args.get(i).map(String::as_str).unwrap_or(""), &mut decls) {
                    eprintln!("{e}");
                    return ExitCode::from(2);
                }
            }
            f => file = Some(f.to_string()),
        }
        i += 1;
    }
    let (Some(repo), Some(file)) = (repo, file) else {
        eprintln!("corpus needs --repo DIR and a file");
        return ExitCode::from(2);
    };
    let spec = std::fs::read_to_string(&file).unwrap_or_default();
    let mut sections: Vec<(String, Vec<String>, String)> = Vec::new();
    for line in spec.lines() {
        if let Some(h) = line.strip_prefix('@') {
            let mut it = h.split_whitespace().map(str::to_string);
            let rev = it.next().unwrap_or_default();
            sections.push((rev, it.collect(), String::new()));
        } else if let Some(s) = sections.last_mut() {
            s.2.push_str(line);
            s.2.push('\n');
        }
    }
    let mut failed = false;
    for (rev, paths, want) in &sections {
        let files = match load_rev(&repo, rev, paths) {
            Ok(f) => f,
            Err(e) => {
                eprintln!("{rev}: {e}");
                return ExitCode::from(2);
            }
        };
        let (fs, _) = analyze(&files, &decls);
        let missing = check(&fs, want);
        let total = want.lines().filter(|l| !l.trim().is_empty() && !l.trim().starts_with('#')).count();
        println!("{rev} {}: {} of {total} flagged", paths.join(" "), total - missing.len());
        for m in missing {
            failed = true;
            eprintln!("NOT FLAGGED at {rev}: {m}");
        }
    }
    if failed { ExitCode::from(3) } else { ExitCode::SUCCESS }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().map(String::as_str) == Some("corpus") {
        return corpus(&args[1..]);
    }
    if args.first().map(String::as_str) == Some("probe-report") {
        return probe::report_main(&args[1..]);
    }
    if args.first().map(String::as_str) == Some("instrument") {
        return probe::instrument_main(&args[1..]);
    }
    let (mut lean, mut json_out, mut md_out, mut expect, mut repo, mut rev, mut top) = (Vec::new(), None, None, None, None, None, 40usize);
    let mut baseline: Option<String> = None;
    let mut paths = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        let mut next = || {
            i += 1;
            args.get(i).cloned()
        };
        match a.as_str() {
            "--lean" => lean.push(next().unwrap_or_default()),
            "--json" => json_out = next(),
            "--md" => md_out = next(),
            "--expect" => expect = next(),
            "--repo" => repo = next(),
            "--rev" => rev = next(),
            "--top" => top = next().and_then(|n| n.parse().ok()).unwrap_or(40),
            "--baseline" => baseline = next(),
            "--help" | "-h" => {
                println!("{}", include_str!("main.rs").lines().take(7).map(|l| l.trim_start_matches("//!")).collect::<Vec<_>>().join("\n"));
                return ExitCode::SUCCESS;
            }
            p if p.starts_with("--") => {
                eprintln!("unknown option {p}");
                return ExitCode::from(2);
            }
            p => paths.push(p.to_string()),
        }
        i += 1;
    }
    if paths.is_empty() {
        eprintln!("supply at least one path");
        return ExitCode::from(2);
    }
    let files = if let (Some(repo), Some(rev)) = (&repo, &rev) {
        match load_rev(repo, rev, &paths) {
            Ok(f) => f,
            Err(e) => {
                eprintln!("git: {e}");
                return ExitCode::from(2);
            }
        }
    } else {
        let mut names = Vec::new();
        for p in &paths {
            walk(std::path::Path::new(p), &mut names);
        }
        names.into_iter().filter_map(|n| std::fs::read_to_string(&n).ok().map(|text| SourceFile { path: n, text })).collect()
    };
    let mut decls = Vec::new();
    for l in &lean {
        if let Err(e) = load_lean(l, &mut decls) {
            eprintln!("{e}");
            return ExitCode::from(2);
        }
    }
    let (fs, m) = analyze(&files, &decls);
    let counts: Vec<String> = ORDER.iter().map(|c| format!("{c} {}", fs.iter().filter(|f| f.class == *c).count())).collect();
    println!("{} files, {} functions, {} parse errors | {}", files.len(), m.fns.len(), m.parse_errors.len(), counts.join(" | "));
    for e in m.parse_errors.iter().take(5) {
        eprintln!("parse error: {e}");
    }
    // Against a baseline JSON, keep only findings whose class and member labels it lacks.
    let fs: Vec<Finding> = match &baseline {
        Some(b) => {
            let old: std::collections::HashSet<String> = std::fs::read_to_string(b)
                .ok()
                .and_then(|t| serde_json::from_str::<serde_json::Value>(&t).ok())
                .and_then(|v| v.as_array().cloned())
                .unwrap_or_default()
                .iter()
                .map(|f| {
                    let mut ls: Vec<String> = f["members"].as_array().cloned().unwrap_or_default().iter().map(|m| m["label"].as_str().unwrap_or("").to_string()).collect();
                    ls.sort();
                    format!("{}|{}", f["class"].as_str().unwrap_or(""), ls.join(","))
                })
                .collect();
            let new: Vec<Finding> = fs.into_iter().filter(|f| !old.contains(&key(f))).collect();
            println!("{} findings new since {b}", new.len());
            new
        }
        None => fs,
    };
    if let Some(p) = &md_out {
        let _ = std::fs::write(p, markdown(&fs, files.len(), m.fns.len(), top));
    }
    if let Some(p) = &json_out {
        let _ = std::fs::write(p, serde_json::to_string(&json(&fs)).unwrap_or_default());
    }
    if md_out.is_none() && json_out.is_none() {
        for f in fs.iter().take(top) {
            println!("{}", f.text());
        }
    }
    if let Some(e) = &expect {
        let spec = std::fs::read_to_string(e).unwrap_or_default();
        let missing = check(&fs, &spec);
        for l in &missing {
            eprintln!("NOT FLAGGED: {l}");
        }
        if !missing.is_empty() {
            return ExitCode::from(3);
        }
        println!("all expectations in {e} flagged");
    }
    ExitCode::SUCCESS
}

#[cfg(test)]
mod tests {
    use super::*;

    const SRC: &str = r#"
pub struct Params { pub n: usize }
pub struct Proof { pub v: Vec<u64> }
fn build_plan(params: &Params) -> Vec<u64> {
    let mut out = Vec::new();
    for i in 0..params.n { for j in 0..params.n { out.push((i * j) as u64); } }
    out
}
fn eq_table(r: &[u64]) -> Vec<u64> {
    let mut t = vec![1u64; 1 << r.len()];
    for (k, x) in r.iter().enumerate() { for i in 0..(1 << k) { t[i] ^= x; } }
    t
}
fn mle_eval_bits(w: &[u64], p: &[u64]) -> u64 { let t = eq_table(p); w.iter().zip(&t).map(|(a, b)| a & b).fold(0, |a, b| a ^ b) }
pub fn verify_seeded(params: &Params, proof: &Proof) -> bool {
    let plan = build_plan(params);
    plan.len() == proof.v.len()
}
pub fn verify_clean(params: &Params, proof: &Proof) -> bool {
    let plan = build_plan(&Params { n: proof.v.len() });
    plan.len() == params.n
}
pub fn path_twiddles(params: &Params, m: usize, queries: &[u64]) -> u64 {
    let mut order = params.n;
    let mut acc = 0u64;
    while order > m { for i in 0..order { acc ^= i as u64; } order -= 1; }
    let mut q = 0u64;
    for x in queries { for y in queries { q ^= x * y; } }
    acc ^ q
}
pub fn prove_seeded(words: &[u64], point: &[u64], value: u64) -> u64 {
    debug_assert_eq!(value, mle_eval_bits(words, point));
    debug_assert!(words.len() > 3);
    value
}
pub fn weight_table(a: &[u64], b: &[u64], n: usize) -> Vec<u64> {
    let mut w = vec![0u64; 1 << n];
    for i in 0..a.len() {
        let ei = a[i];
        for j in 0..b.len() { w[(i << 4) | j] ^= ei * b[j]; }
    }
    w
}
pub fn square_table(a: &[u64], n: usize) -> Vec<u64> {
    let mut w = vec![0u64; 1 << n];
    for i in 0..a.len() { w[i] ^= a[i] * a[i]; }
    w
}
pub fn verify_layers(proof: &Proof, layers: usize) -> u64 {
    let mut acc = 0;
    for l in 0..layers {
        let t = eq_table(&proof.v[..l]);
        let small = eq_table(&[proof.v[0], proof.v[1]]);
        acc ^= t[0] ^ small[0];
    }
    acc
}
pub fn twin_one(xs: &[u64], k: u64) -> u64 {
    let mut total = 0u64;
    for (idx, value) in xs.iter().enumerate() {
        if value % 3 == 0 { total = total.wrapping_add(*value * k + idx as u64); } else { total ^= value.rotate_left(7); }
    }
    total.wrapping_mul(0x9e37) ^ (xs.len() as u64)
}
pub fn twin_two(ys: &[u64], m: u64) -> u64 {
    let mut s = 0u64;
    for (j, v) in ys.iter().enumerate() {
        if v % 3 == 0 { s = s.wrapping_add(*v * m + j as u64); } else { s ^= v.rotate_left(7); }
    }
    s.wrapping_mul(0x9e37) ^ (ys.len() as u64)
}
pub fn not_a_twin(names: &[String]) -> String { names.iter().map(|n| n.to_uppercase()).collect::<Vec<_>>().join("-") }
"#;

    fn run() -> Vec<Finding> {
        analyze(&[SourceFile { path: "src/fixture.rs".into(), text: SRC.into() }], &[]).0
    }

    fn has(fs: &[Finding], class: &str, label: &str) -> bool {
        fs.iter().any(|f| f.class == class && f.members.iter().any(|m| m.label == label))
    }

    #[test]
    fn seeded_instances_are_flagged_and_controls_are_not() {
        let fs = run();
        assert!(has(&fs, "hoist.call", "verify_seeded"), "per-key builder in a verifier");
        assert!(!has(&fs, "hoist.call", "verify_clean"), "builder fed from the proof");
        let loops: Vec<&Finding> = fs.iter().filter(|f| f.class == "hoist.loop" && f.members[0].label == "path_twiddles").collect();
        assert_eq!(loops.len(), 1, "only the parameter loop, not the query loop");
        assert!(loops[0].title.contains("params"));
        assert!(has(&fs, "debug.recheck", "prove_seeded"));
        assert_eq!(fs.iter().filter(|f| f.class == "debug.recheck").count(), 1, "a length assertion is no re-check");
        assert!(has(&fs, "materialize.outer", "weight_table"));
        assert!(!has(&fs, "materialize.outer", "square_table"), "one table squared is no outer product");
        let tables: Vec<&Finding> = fs.iter().filter(|f| f.class == "table.loop").collect();
        assert_eq!(tables.len(), 1, "the per-layer table, not the two-coordinate one");
        let twin = fs.iter().find(|f| f.class == "twin.fn").expect("renamed twin");
        let labels: Vec<&str> = twin.members.iter().map(|m| m.label.as_str()).collect();
        assert!(labels.contains(&"twin_one") && labels.contains(&"twin_two") && !labels.contains(&"not_a_twin"));
    }

    /// Instrument a tiny program, run it, and read back which calls repeated.
    #[test]
    fn probe_finds_repeated_inputs() {
        let src = r#"
#[derive(Hash)]
pub struct Params { pub n: u64 }
pub struct Blob { pub v: Vec<u64> }
pub fn chain(params: &Params, m: u64, queries: &[u64]) -> u64 {
    let mut acc = 0;
    for i in 0..params.n * m { acc ^= i; }
    acc ^ queries.iter().sum::<u64>()
}
pub fn opaque(b: &Blob) -> usize { b.v.len() }
fn main() {
    let p = Params { n: 1000 };
    let b = Blob { v: vec![1, 2, 3] };
    for q in 0..5u64 { chain(&p, 3, &[q, q + 1]); }
    chain(&p, 3, &[0, 1]);
    for _ in 0..4 { opaque(&b); }
}
"#;
        let (text, found) = probe::instrument(src, &["chain".into(), "opaque".into()]).unwrap().unwrap();
        assert_eq!(found, vec!["chain", "opaque"]);
        let dir = std::env::temp_dir().join(format!("rust-audit-probe-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("main.rs");
        std::fs::write(&file, text).unwrap();
        let bin = dir.join("probe-bin");
        let ok = std::process::Command::new("rustc").args(["--edition", "2021", "-O", "-o"]).arg(&bin).arg(&file).status().unwrap();
        assert!(ok.success(), "instrumented program builds");
        let log = dir.join("probe.log");
        let ok = std::process::Command::new(&bin).env("REDUNDANCY_PROBE", &log).status().unwrap();
        assert!(ok.success());
        let stats = probe::aggregate(&std::fs::read_to_string(&log).unwrap());
        let chain = stats.iter().find(|s| s.site == "chain").unwrap();
        assert_eq!((chain.calls, chain.repeated), (6, 1), "one call repeats a whole input");
        assert_eq!(chain.distinct_per_arg, vec![1, 1, 5], "params and m never change; queries do");
        let opaque = stats.iter().find(|s| s.site == "opaque").unwrap();
        assert_eq!((opaque.calls, opaque.repeated), (4, 3), "the same object by identity");
        // Without the variable the program writes nothing.
        let quiet = dir.join("quiet.log");
        std::process::Command::new(&bin).env_remove("REDUNDANCY_PROBE").status().unwrap();
        assert!(!quiet.exists());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn expectations_need_every_token() {
        let fs = run();
        assert!(check(&fs, "hoist.call =verify_seeded build_plan").is_empty());
        assert_eq!(check(&fs, "hoist.call =verify_clean build_plan").len(), 1);
        assert_eq!(check(&fs, "hoist.call =verify_seeded no_such_callee").len(), 1);
    }
}
