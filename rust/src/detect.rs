//! Detectors over the source model. Each finding names its functions by
//! file and line and says what was seen; ranking is by an estimated cost.

use crate::flow::{self, Flow, Shape, DRAWN};
use crate::model::{FnInfo, Model};
use crate::twins::{self, Unit};
use quote::ToTokens;
use std::collections::{HashMap, HashSet};
use syn::visit::Visit;

#[derive(Clone)]
pub struct Member {
    pub label: String,
    pub loc: String,
}

#[derive(Clone)]
pub struct Finding {
    pub class: String,
    pub title: String,
    pub members: Vec<Member>,
    pub evidence: String,
    pub score: usize,
}

impl Finding {
    pub fn text(&self) -> String {
        let ms: Vec<String> = self.members.iter().map(|m| format!("{} ({})", m.label, m.loc)).collect();
        format!("[{}] {} | {} | {}", self.class, self.title, self.evidence, ms.join(", "))
    }
}

pub fn name_tokens(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    for part in s.split(|c: char| !c.is_alphanumeric()) {
        let mut cur = String::new();
        let mut prev_lower = false;
        for c in part.chars() {
            if c.is_uppercase() && prev_lower && !cur.is_empty() {
                out.push(cur.to_lowercase());
                cur.clear();
            }
            prev_lower = c.is_lowercase() || c.is_ascii_digit();
            cur.push(c);
        }
        if !cur.is_empty() {
            out.push(cur.to_lowercase());
        }
    }
    out
}

const VARY: &[&str] = &[
    "proof", "proofs", "opening", "openings", "transcript", "challenge", "challenges", "query", "queries",
    "witness", "rho", "claim", "claims", "evals", "evaluations", "response", "responses", "signature", "sig",
    "sigs", "rng", "msg", "message", "messages", "trace", "pi", "commitment", "commitments", "tx", "reader",
    "sent", "received", "answers", "openings", "paths", "path",
];

const BUILDERS: &[&str] = &[
    "build", "plan", "table", "tables", "precompute", "setup", "layout", "chain", "wiring", "schedule", "domain",
    "descriptor", "decode", "params", "key", "keys", "statement", "tree", "twiddles", "roots", "powers", "basis",
    "lagrange", "eq", "weights", "load", "parse", "compile", "lower", "expand", "records", "isogeny", "tower",
    "lookup", "index", "indices", "offsets", "masks", "constants", "generators", "bytes",
];

fn is_builder_name(n: &str) -> bool {
    name_tokens(n).iter().any(|t| BUILDERS.contains(&t.as_str()))
}

pub fn is_verifier(f: &FnInfo) -> bool {
    let t = name_tokens(&f.name);
    t.iter().any(|x| ["verify", "receive", "recv", "receiver"].contains(&x.as_str()))
        || (t.first().is_some_and(|x| x == "check") && f.params.iter().any(|p| varying(p)))
}

pub fn is_prover(f: &FnInfo) -> bool {
    name_tokens(&f.name).iter().any(|x| ["prove", "prover", "proving"].contains(&x.as_str()))
}

pub fn varying(p: &crate::model::Param) -> bool {
    let mut t = name_tokens(&p.name);
    t.extend(name_tokens(&p.ty));
    t.iter().any(|x| VARY.contains(&x.as_str()))
}

const KEYISH: &[&str] = &[
    "params", "param", "key", "keys", "vk", "pk", "layout", "plan", "config", "cfg", "circuit", "shape", "spec",
    "schedule", "domain", "desc", "descriptor", "curve", "setup", "m", "n", "k", "log", "size", "width", "vars",
    "num", "depth", "target", "dest", "level", "levels", "tier", "arity", "degree", "deg", "codec", "geometry",
    "grid", "template", "tmpl", "loaded", "kind", "mode", "rate", "window",
];

const STATEMENTISH: &[&str] = &["statement", "stmt", "pub", "public", "io", "inputs", "instance", "context", "descriptor"];

fn statementish(p: &crate::model::Param) -> bool {
    let mut t = name_tokens(&p.name);
    t.extend(name_tokens(&p.ty).into_iter().filter(|x| x.len() >= 3));
    !varying(p) && t.iter().any(|x| STATEMENTISH.contains(&x.as_str()))
}

/// A parameter positively per key: its name or type says so. `self` counts
/// when the impl type is a key-like object.
pub fn keyish(f: &FnInfo, p: &crate::model::Param) -> bool {
    if p.name == "self" {
        return f.owner.as_deref().is_some_and(|o| name_tokens(o).iter().any(|t| KEYISH.contains(&t.as_str()) || ["verifier", "receiver", "domain", "params", "key"].contains(&t.as_str())));
    }
    let mut t = name_tokens(&p.name);
    t.extend(name_tokens(&p.ty).into_iter().filter(|x| x.len() >= 3));
    !varying(p) && t.iter().any(|x| KEYISH.contains(&x.as_str()))
}

pub struct Ctx<'m> {
    pub model: &'m Model,
    pub shapes: Vec<Shape<'m>>,
    pub costly: Vec<bool>,
    /// Loop nesting including callees' (capped at 6): an estimate of the exponent of work.
    pub depth: Vec<usize>,
    /// Reaches compiled Lean (an `extern` function) through resolved calls.
    pub foreign: Vec<bool>,
    pub by_name: HashMap<String, Vec<usize>>,
    pub by_owner: HashMap<(String, String), Vec<usize>>,
    pub externs: HashSet<String>,
}

fn literal_len(e: &syn::Expr) -> bool {
    matches!(e, syn::Expr::Lit(_)) || matches!(e, syn::Expr::Path(p) if p.path.segments.last().is_some_and(|s| s.ident.to_string().chars().all(|c| c.is_uppercase() || c == '_' || c.is_ascii_digit())))
}

impl<'m> Ctx<'m> {
    pub fn new(model: &'m Model) -> Ctx<'m> {
        let shapes: Vec<Shape> = model.fns.iter().map(|f| flow::shape(&f.body)).collect();
        let mut by_name: HashMap<String, Vec<usize>> = HashMap::new();
        let mut by_owner: HashMap<(String, String), Vec<usize>> = HashMap::new();
        for (i, f) in model.fns.iter().enumerate() {
            by_name.entry(f.name.clone()).or_default().push(i);
            if let Some(o) = &f.owner {
                by_owner.entry((o.clone(), f.name.clone())).or_default().push(i);
            }
        }
        let mut costly: Vec<bool> = shapes
            .iter()
            .map(|s| {
                !s.loops.is_empty()
                    || s.macros.iter().any(|(m, _)| flow::vec_repeat(m).is_some_and(|(_, n)| !literal_len(&n)))
            })
            .collect();
        let mut ctx = Ctx { model, shapes, costly: costly.clone(), depth: vec![0; model.fns.len()], foreign: vec![false; model.fns.len()], by_name, by_owner, externs: model.externs.iter().cloned().collect() };
        for _ in 0..4 {
            for i in 0..model.fns.len() {
                if costly[i] {
                    continue;
                }
                if ctx.shapes[i].calls.iter().any(|(c, _)| ctx.resolve(c).iter().any(|&j| costly[j])) {
                    costly[i] = true;
                }
            }
            ctx.costly = costly.clone();
        }
        let local: Vec<usize> = ctx.shapes.iter().map(|s| {
            s.loops.iter().filter(|(l, _)| matches!(l, syn::Expr::ForLoop(_) | syn::Expr::While(_) | syn::Expr::Loop(_))).map(|(_, d)| d + 1).max().unwrap_or(0)
                .max(if s.loops.is_empty() { 0 } else { 1 })
        }).collect();
        let mut depth = local.clone();
        for _ in 0..6 {
            let mut next = depth.clone();
            for i in 0..model.fns.len() {
                for (c, d) in &ctx.shapes[i].calls {
                    // Ambiguous names take the cheapest candidate.
                    let cands = ctx.resolve(c);
                    if cands.len() > 4 {
                        continue;
                    }
                    let inner = cands.iter().map(|&j| depth[j]).min().unwrap_or(0);
                    next[i] = next[i].max((d + inner).min(6));
                }
            }
            depth = next;
        }
        ctx.depth = depth;
        let mut foreign: Vec<bool> = (0..model.fns.len()).map(|i| {
            let f = &model.fns[i];
            f.file.rsplit('/').next().is_some_and(|n| n.ends_with("_lean.rs"))
                || ctx.shapes[i].calls.iter().any(|(c, _)| ctx.externs.contains(&c.name) || c.name.starts_with("lean_") || c.qual.as_deref().is_some_and(|q| q.ends_with("_lean")))
        }).collect();
        for _ in 0..5 {
            for i in 0..model.fns.len() {
                if !foreign[i] && ctx.shapes[i].calls.iter().any(|(c, _)| { let v = ctx.resolve(c); !v.is_empty() && v.len() <= 4 && v.iter().all(|&j| foreign[j]) }) {
                    foreign[i] = true;
                }
            }
        }
        ctx.foreign = foreign;
        ctx
    }

    pub fn callee_depth(&self, c: &flow::Call) -> usize {
        let v = self.resolve(c);
        if v.len() > 4 { 0 } else { v.iter().map(|&j| self.depth[j]).min().unwrap_or(0) }
    }

    pub fn resolve(&self, c: &flow::Call) -> Vec<usize> {
        if c.method && STD_METHODS.contains(&c.name.as_str()) {
            return Vec::new();
        }
        if let Some(q) = &c.qual {
            if q.chars().next().is_some_and(|x| x.is_uppercase()) {
                if let Some(v) = self.by_owner.get(&(q.clone(), c.name.clone())) {
                    return v.clone();
                }
            }
        }
        let is_method = |j: usize| self.model.fns[j].params.first().is_some_and(|p| p.name == "self");
        match self.by_name.get(&c.name) {
            Some(v) if v.len() <= 24 => {
                let kind: Vec<usize> = v.iter().copied().filter(|&j| is_method(j) == c.method || (!c.method && c.qual.is_some())).collect();
                if kind.len() <= 12 { kind } else { Vec::new() }
            }
            _ => Vec::new(),
        }
    }

    fn callee_costly(&self, c: &flow::Call) -> bool {
        self.resolve(c).iter().any(|&j| self.costly[j])
    }

    fn calls_foreign(&self, i: usize) -> bool {
        self.foreign[i] || self.model.fns[i].text.contains("_lean::")
    }
}

/// Method names of the standard library and its common traits: never resolved
/// to a same-named crate function.
const STD_METHODS: &[&str] = &[
    "len", "is_empty", "iter", "iter_mut", "into_iter", "get", "get_mut", "clone", "fold", "map", "filter", "sum",
    "collect", "push", "pop", "insert", "remove", "contains", "extend", "chain", "zip", "enumerate", "rev", "take",
    "skip", "step_by", "chunks", "chunks_exact", "windows", "first", "last", "unwrap", "expect", "ok", "err",
    "as_ref", "as_slice", "as_mut", "to_vec", "to_owned", "into", "from", "eq", "cmp", "partial_cmp", "min", "max",
    "count", "any", "all", "position", "find", "for_each", "copied", "cloned", "split_at", "swap", "fill", "resize",
    "with_capacity", "new", "default", "add", "sub", "mul", "neg", "square", "pow", "inv", "inverse", "double",
    "write", "read", "flush", "hash", "fmt", "to_string", "borrow", "deref", "index", "next", "nth", "product",
    "flat_map", "filter_map", "scan", "zip_with", "retain", "sort", "sort_by", "sort_unstable", "dedup", "truncate",
    "clear", "drain", "concat", "join", "split", "trim", "starts_with", "ends_with", "parse", "bits", "bit",
];

fn member(f: &FnInfo) -> Member {
    Member { label: f.qual(), loc: f.loc() }
}

/// Function, loop-fragment and impl twins.
pub fn twins(ctx: &Ctx) -> Vec<Finding> {
    let model = ctx.model;
    let mut out = Vec::new();
    let mut units = Vec::new();
    let mut frags = Vec::new();
    let mut stmts = Vec::new();
    let mut owners: HashMap<String, (Vec<String>, String, usize)> = HashMap::new();
    for (i, f) in model.fns.iter().enumerate() {
        if f.is_test {
            continue;
        }
        let locals = twins::locals_of(f);
        let norm = twins::normalize(&f.body, &locals);
        if let Some(o) = &f.owner {
            if f.trait_.as_deref() != Some(o.as_str()) {
                let e = owners.entry(o.clone()).or_insert((Vec::new(), f.loc(), 0));
                e.0.push(format!("fn {}", f.name));
                e.0.extend(norm.iter().cloned());
                e.2 += 1;
            }
        }
        if norm.len() >= 80 {
            units.push(Unit { label: f.qual(), loc: f.loc(), file: f.file.clone(), owner: f.owner.clone(), tokens: norm.len(), exact: twins::signature(&norm, 1)[0] ^ norm.len() as u64, sig: twins::signature(&norm, 6) });
            // Exact equality of the whole normalized body.
            let last = units.last_mut().unwrap();
            last.exact = {
                use std::hash::{Hash, Hasher};
                let mut h = std::collections::hash_map::DefaultHasher::new();
                norm.hash(&mut h);
                h.finish()
            };
        }
        // Runs of three consecutive statements, for code repeated inside larger functions.
        struct Blocks<'a> {
            v: Vec<&'a syn::Block>,
        }
        impl<'a> Visit<'a> for Blocks<'a> {
            fn visit_block(&mut self, b: &'a syn::Block) {
                self.v.push(b);
                syn::visit::visit_block(self, b);
            }
        }
        let mut bs = Blocks { v: Vec::new() };
        bs.visit_block(&f.body);
        for b in bs.v {
            for w in b.stmts.windows(3) {
                let mut ts = proc_macro2::TokenStream::new();
                for s in w {
                    ts.extend(s.to_token_stream());
                }
                let n = twins::normalize(&ts, &locals);
                if n.len() < 90 || n.len() > 1500 {
                    continue;
                }
                use std::hash::{Hash, Hasher};
                let mut h = std::collections::hash_map::DefaultHasher::new();
                n.hash(&mut h);
                let line = ts.into_iter().next().map(|t| t.span().start().line).unwrap_or(f.line);
                stmts.push(Unit { label: f.qual(), loc: format!("{}:{}", f.file, line), file: f.file.clone(), owner: f.owner.clone(), tokens: n.len(), exact: h.finish(), sig: Vec::new() });
            }
        }
        for (l, _) in &ctx.shapes[i].loops {
            if !matches!(l, syn::Expr::ForLoop(_) | syn::Expr::While(_) | syn::Expr::Loop(_)) {
                continue;
            }
            let n = twins::normalize(*l, &locals);
            if n.len() < 60 {
                continue;
            }
            use std::hash::{Hash, Hasher};
            let mut h = std::collections::hash_map::DefaultHasher::new();
            n.hash(&mut h);
            let line = l.to_token_stream().into_iter().next().map(|t| t.span().start().line).unwrap_or(f.line);
            frags.push(Unit { label: f.qual(), loc: format!("{}:{}", f.file, line), file: f.file.clone(), owner: f.owner.clone(), tokens: n.len(), exact: h.finish(), sig: Vec::new() });
        }
    }
    let mut in_fn_twin: HashSet<String> = HashSet::new();
    for (g, sim, exact) in twins::cluster(&units, 0.8, true) {
        let tokens: usize = g.iter().map(|&i| units[i].tokens).sum::<usize>() - g.iter().map(|&i| units[i].tokens).max().unwrap();
        for &i in &g {
            in_fn_twin.insert(units[i].label.clone());
        }
        let files: HashSet<&str> = g.iter().map(|&i| units[i].file.as_str()).collect();
        out.push(Finding {
            class: "twin.fn".into(),
            title: format!("{} functions {}", g.len(), if exact { "identical up to local names" } else { "nearly identical" }),
            members: g.iter().map(|&i| Member { label: units[i].label.clone(), loc: units[i].loc.clone() }).collect(),
            evidence: format!("token-shingle Jaccard {:.0}%, {} file(s), {} duplicated tokens", sim * 100.0, files.len(), tokens),
            score: tokens,
        });
    }
    for (g, _, _) in twins::cluster(&frags, 1.0, false) {
        let labels: HashSet<&str> = g.iter().map(|&i| frags[i].label.as_str()).collect();
        if labels.iter().all(|l| in_fn_twin.contains(*l)) {
            continue;
        }
        let tokens = frags[g[0]].tokens * (g.len() - 1);
        out.push(Finding {
            class: "twin.loop".into(),
            title: format!("one loop written {} times", g.len()),
            members: g.iter().map(|&i| Member { label: frags[i].label.clone(), loc: frags[i].loc.clone() }).collect(),
            evidence: format!("identical up to local names, {} tokens each, in {} function(s)", frags[g[0]].tokens, labels.len()),
            score: tokens,
        });
    }
    let mut covered: HashSet<String> = HashSet::new();
    let mut groups: Vec<(Vec<usize>, usize)> = twins::cluster(&stmts, 1.0, false).into_iter().map(|(g, _, _)| { let t = stmts[g[0]].tokens * (g.len() - 1); (g, t) }).collect();
    groups.sort_by(|a, b| b.1.cmp(&a.1));
    for (g, tokens) in groups {
        let labels: HashSet<&str> = g.iter().map(|&i| stmts[i].label.as_str()).collect();
        if labels.len() < 3 && labels.iter().all(|l| in_fn_twin.contains(*l)) {
            continue;
        }
        // Overlapping windows of one repeated stretch report once.
        let key: String = { let mut v: Vec<&str> = labels.iter().copied().collect(); v.sort(); v.join(",") };
        if !covered.insert(key) || g.len() < 3 && stmts[g[0]].tokens < 150 {
            continue;
        }
        out.push(Finding {
            class: "twin.stmts".into(),
            title: format!("three statements repeated {} times in {} function(s)", g.len(), labels.len()),
            members: g.iter().map(|&i| Member { label: stmts[i].label.clone(), loc: stmts[i].loc.clone() }).collect(),
            evidence: format!("identical up to local names, {} tokens", stmts[g[0]].tokens),
            score: tokens,
        });
    }
    // Functions that call the same helpers: one algorithm written again in other words.
    let mut bags = Vec::new();
    for (i, f) in model.fns.iter().enumerate() {
        if f.is_test {
            continue;
        }
        let mut names: Vec<String> = ctx.shapes[i].calls.iter()
            .filter(|(c, _)| !(c.method && STD_METHODS.contains(&c.name.as_str())) && !ctx.resolve(c).is_empty())
            .map(|(c, _)| c.name.clone()).collect();
        names.sort();
        names.dedup();
        if names.len() < 8 {
            continue;
        }
        use std::hash::{Hash, Hasher};
        let mut h = std::collections::hash_map::DefaultHasher::new();
        names.hash(&mut h);
        let toks: Vec<String> = names.clone();
        bags.push(Unit { label: f.qual(), loc: f.loc(), file: f.file.clone(), owner: f.owner.clone(), tokens: names.len(), exact: h.finish(), sig: twins::signature(&toks, 1) });
    }
    for (g, sim, _) in twins::cluster(&bags, 0.7, true) {
        let labels: HashSet<&str> = g.iter().map(|&i| bags[i].label.as_str()).collect();
        if labels.iter().all(|l| in_fn_twin.contains(*l)) {
            continue;
        }
        out.push(Finding {
            class: "twin.calls".into(),
            title: format!("{} functions call the same helpers", g.len()),
            members: g.iter().map(|&i| Member { label: bags[i].label.clone(), loc: bags[i].loc.clone() }).collect(),
            evidence: format!("callee-set Jaccard up to {:.0}%, {} or more distinct callees each", sim * 100.0, g.iter().map(|&i| bags[i].tokens).min().unwrap_or(0)),
            score: g.iter().map(|&i| bags[i].tokens).sum::<usize>(),
        });
    }
    let mut impls = Vec::new();
    for (o, (toks, loc, n)) in &owners {
        if *n < 3 || toks.len() < 300 {
            continue;
        }
        impls.push(Unit { label: o.clone(), loc: loc.clone(), file: loc.clone(), owner: None, tokens: toks.len(), exact: 0, sig: twins::signature(toks, 6) });
        let last = impls.last_mut().unwrap();
        use std::hash::{Hash, Hasher};
        let mut h = std::collections::hash_map::DefaultHasher::new();
        toks.hash(&mut h);
        last.exact = h.finish();
    }
    for (g, sim, _) in twins::cluster(&impls, 0.5, true) {
        out.push(Finding {
            class: "twin.impl".into(),
            title: format!("{} types implemented alike", g.len()),
            members: g.iter().map(|&i| Member { label: impls[i].label.clone(), loc: impls[i].loc.clone() }).collect(),
            evidence: format!("method bodies' token-shingle Jaccard up to {:.0}%", sim * 100.0),
            score: g.iter().map(|&i| impls[i].tokens).min().unwrap_or(0),
        });
    }
    out
}

/// Readers, writers and transcripts change state with each call, and a
/// mutable borrow makes two calls differ.
fn stateful(c: &flow::Call) -> bool {
    let named = name_tokens(&c.name).iter().any(|t| ["read", "write", "next", "take", "pop", "absorb", "squeeze", "draw", "sample", "recv", "send", "push", "parse", "decode", "bytes", "check", "validate", "verify", "ct", "eq"].contains(&t.as_str()) && t != "eq" || c.name == "eq");
    let args: Vec<&syn::Expr> = match c.expr {
        syn::Expr::Call(x) => x.args.iter().collect(),
        syn::Expr::MethodCall(x) => x.args.iter().collect(),
        _ => Vec::new(),
    };
    named || args.iter().any(|a| matches!(a, syn::Expr::Reference(r) if r.mutability.is_some()))
}

fn call_mask(flow: &Flow, c: &flow::Call) -> (u64, usize) {
    match c.expr {
        syn::Expr::Call(x) => (x.args.iter().fold(0, |m, a| m | flow.mask_expr(a)), x.args.len()),
        syn::Expr::MethodCall(x) => (x.args.iter().fold(flow.mask_expr(&x.receiver), |m, a| m | flow.mask_expr(a)), x.args.len() + 1),
        _ => (u64::MAX, 0),
    }
}

fn param_names(f: &FnInfo, mask: u64) -> Vec<String> {
    let mut v: Vec<String> = f.params.iter().enumerate().filter(|(i, _)| *i < 63 && mask >> i & 1 == 1).map(|(_, p)| p.name.clone()).collect();
    if mask & DRAWN != 0 {
        v.push("<drawn>".into());
    }
    v
}

/// Dependencies as they stand when control reaches `line`: the flow of the
/// top-level statements that start at or before it. Later reuse of a name
/// cannot taint an earlier loop.
fn flow_before(f: &FnInfo, line: usize) -> Flow {
    let stmts: Vec<syn::Stmt> = f.body.stmts.iter().take_while(|s| first_line(*s).is_none_or(|l| l <= line)).cloned().collect();
    let block = syn::Block { brace_token: f.body.brace_token, stmts };
    let mut flow = Flow::new(&f.params);
    flow.run(&block);
    flow
}

fn first_line<T: ToTokens>(t: &T) -> Option<usize> {
    t.to_token_stream().into_iter().next().map(|t| t.span().start().line)
}

fn call_line(e: &syn::Expr, f: &FnInfo) -> usize {
    match e {
        syn::Expr::MethodCall(m) => m.method.span().start().line,
        syn::Expr::Call(c) => c.func.to_token_stream().into_iter().next().map(|t| t.span().start().line).unwrap_or(f.line),
        _ => f.line,
    }
}

/// A loop over a literal array or a short literal range.
fn short_loop(l: &syn::Expr) -> bool {
    let syn::Expr::ForLoop(f) = l else { return false };
    let mut e = &*f.expr;
    while let syn::Expr::MethodCall(m) = e {
        e = &m.receiver;
    }
    match e {
        syn::Expr::Array(_) => true,
        syn::Expr::Reference(r) => matches!(&*r.expr, syn::Expr::Array(_)),
        syn::Expr::Range(r) => {
            let lit = |x: &Option<Box<syn::Expr>>| x.as_ref().map_or(Some(0), |b| match &**b {
                syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Int(i), .. }) => i.base10_parse::<u64>().ok(),
                _ => None,
            });
            matches!((lit(&r.start), lit(&r.end)), (Some(_), Some(b)) if r.end.is_some() && b <= 16)
        }
        _ => false,
    }
}

/// Free identifiers a loop reads, and those it binds or mutates.
fn loop_vars(l: &syn::Expr) -> (Vec<String>, HashSet<String>) {
    let reads = flow::reads_expr(l);
    let mut bound = flow::binds_expr(l);
    #[derive(Default)]
    struct Mut {
        names: HashSet<String>,
    }
    impl<'ast> Visit<'ast> for Mut {
        fn visit_expr_assign(&mut self, a: &'ast syn::ExprAssign) {
            for n in flow::reads_expr(&a.left) {
                self.names.insert(n);
            }
            syn::visit::visit_expr_assign(self, a);
        }
        fn visit_expr_binary(&mut self, b: &'ast syn::ExprBinary) {
            if b.op.to_token_stream().to_string().ends_with('=') && !matches!(b.op, syn::BinOp::Eq(_) | syn::BinOp::Le(_) | syn::BinOp::Ge(_) | syn::BinOp::Ne(_)) {
                for n in flow::reads_expr(&b.left) {
                    self.names.insert(n);
                }
            }
            syn::visit::visit_expr_binary(self, b);
        }
        fn visit_expr_method_call(&mut self, c: &'ast syn::ExprMethodCall) {
            if let syn::Expr::Path(p) = &*c.receiver {
                if p.path.segments.len() == 1 {
                    self.names.insert(p.path.segments[0].ident.to_string());
                }
            }
            syn::visit::visit_expr_method_call(self, c);
        }
    }
    let mut m = Mut::default();
    m.visit_expr(l);
    bound.extend(m.names);
    (reads.into_iter().filter(|r| !bound.contains(r)).collect(), bound)
}

/// Work that depends only on per-key data, repeated per proof, per verify or per iteration.
pub fn hoisting(ctx: &Ctx) -> Vec<Finding> {
    let mut out = Vec::new();
    for (i, f) in ctx.model.fns.iter().enumerate() {
        // Constructors are where hoisted work belongs.
        let ctor = name_tokens(&f.name).first().is_some_and(|t| ["new", "build", "precompute", "setup", "make", "init", "create", "from", "with", "compile", "load"].contains(&t.as_str()));
        if f.is_test || ctor {
            continue;
        }
        let vary: u64 = f.params.iter().enumerate().filter(|(k, p)| *k < 63 && varying(p)).fold(DRAWN, |m, (k, _)| m | 1 << k);
        let stmt: u64 = f.params.iter().enumerate().filter(|(k, p)| *k < 63 && statementish(p)).fold(0, |m, (k, _)| m | 1 << k);
        let key: u64 = f.params.iter().enumerate().filter(|(k, p)| *k < 63 && keyish(f, p)).fold(0, |m, (k, _)| m | 1 << k);
        let mut flow = Flow::new(&f.params);
        flow.run(&f.body);
        let shape = &ctx.shapes[i];
        let has_vary = vary != DRAWN || flow.deps.values().any(|m| m & DRAWN != 0);
        // (1) A proof-independent builder call in a verifier or prover.
        if (is_verifier(f) || is_prover(f)) && has_vary {
            for (c, _) in &shape.calls {
                if c.in_closure || !is_builder_name(&c.name) || ctx.callee_depth(c) < 2 || stateful(c) {
                    continue;
                }
                let at = flow_before(f, call_line(c.expr, f));
                let (m, n) = call_mask(&at, c);
                if n == 0 || m == 0 || m & !(key | stmt) != 0 || m & key == 0 {
                    continue;
                }
                let per_key = m & !key == 0;
                let line = call_line(c.expr, f);
                out.push(Finding {
                    class: "hoist.call".into(),
                    title: if per_key { format!("{} calls {} on per-key data only", f.qual(), c.name) } else { format!("{} calls {} on the key and public inputs, not the proof", f.qual(), c.name) },
                    members: vec![Member { label: f.qual(), loc: format!("{}:{}", f.file, line) }],
                    evidence: format!("arguments derive only from {:?}; {} nests loops {} deep; {} reads {:?} per call", param_names(f, m), c.name, ctx.callee_depth(c), f.name, param_names(f, vary & !DRAWN)),
                    score: ctx.callee_depth(c) * 100 + if is_verifier(f) { 100 } else { 0 } + if per_key { 50 } else { 0 },
                });
            }
        }
        // (2) A loop that reads none of the varying inputs.
        if has_vary && f.params.len() >= 2 {
            for (l, d) in &shape.loops {
                if *d != 0 || !matches!(l, syn::Expr::ForLoop(_) | syn::Expr::While(_) | syn::Expr::Loop(_)) {
                    continue;
                }
                // Loop-carried state enters with its value before the loop: only
                // names a pattern inside the loop binds are local to it.
                let pattern_bound = flow::binds_expr(l);
                let free: Vec<String> = flow::reads_expr(l).into_iter().filter(|r| !pattern_bound.contains(r)).collect();
                let at = flow_before(f, first_line(*l).unwrap_or(f.line));
                let m = at.mask(&free) | if flow::draws(l) { DRAWN } else { 0 };
                if std::env::var("RUST_AUDIT_DEBUG").is_ok_and(|v| v == f.name) {
                    let per: Vec<String> = free.iter().map(|r| format!("{r}:{:?}", param_names(f, at.deps.get(r).copied().unwrap_or(0)))).collect();
                    eprintln!("loop in {}: key {:?} mask {:?} free {:?}", f.name, param_names(f, key), param_names(f, m), per);
                }
                if m == 0 || m & !key != 0 {
                    continue;
                }
                let inner = flow::shape_expr(l);
                let nested = inner.loops.iter().any(|(x, _)| !std::ptr::eq(*x, *l));
                let calls_costly = inner.calls.iter().any(|(c, d)| *d >= 1 && ctx.callee_depth(c) >= 1);
                let toks = flow::token_count(*l);
                if !(nested || calls_costly) || short_loop(l) {
                    continue;
                }
                let line = l.to_token_stream().into_iter().next().map(|t| t.span().start().line).unwrap_or(f.line);
                out.push(Finding {
                    class: "hoist.loop".into(),
                    title: format!("a loop in {} depends only on {:?}", f.qual(), param_names(f, m)),
                    members: vec![Member { label: f.qual(), loc: format!("{}:{}", f.file, line) }],
                    evidence: format!("{} tokens{}{}; not on {:?}", toks, if nested { ", nested loops" } else { "" }, if calls_costly { ", calls looping helpers" } else { "" }, param_names(f, vary & !DRAWN)),
                    score: toks + if is_verifier(f) { 200 } else { 0 },
                });
            }
        }
        // (3) A builder call inside a loop that reads nothing the loop changes.
        for (l, _) in &shape.loops {
            if !matches!(l, syn::Expr::ForLoop(_) | syn::Expr::While(_) | syn::Expr::Loop(_)) || short_loop(l) {
                continue;
            }
            let (_, bound) = loop_vars(l);
            let inner = flow::shape_expr(l);
            for (c, d) in &inner.calls {
                if *d != 1 || c.in_closure || !is_builder_name(&c.name) || ctx.callee_depth(c) < 1 || stateful(c) {
                    continue;
                }
                let args: Vec<&syn::Expr> = match c.expr {
                    syn::Expr::Call(x) => x.args.iter().collect(),
                    syn::Expr::MethodCall(x) => x.args.iter().collect(),
                    _ => continue,
                };
                // A mutable borrow (a reader, a transcript, an output buffer) makes calls differ.
                if args.iter().any(|a| matches!(a, syn::Expr::Reference(r) if r.mutability.is_some())) {
                    continue;
                }
                if c.method && ctx.resolve(c).iter().any(|&j| ctx.model.fns[j].params.first().is_some_and(|p| p.name == "self" && p.ty.contains("mut"))) {
                    continue;
                }
                let reads = match c.expr {
                    syn::Expr::Call(x) => x.args.iter().flat_map(flow::reads_expr).collect::<Vec<_>>(),
                    syn::Expr::MethodCall(x) => std::iter::once(&*x.receiver).chain(x.args.iter()).flat_map(flow::reads_expr).collect(),
                    _ => continue,
                };
                if reads.is_empty() || reads.iter().any(|r| bound.contains(r)) || flow::draws(c.expr) {
                    continue;
                }
                let line = call_line(c.expr, f);
                out.push(Finding {
                    class: "hoist.invariant".into(),
                    title: format!("{} calls {} with the same arguments on every iteration", f.qual(), c.name),
                    members: vec![Member { label: f.qual(), loc: format!("{}:{}", f.file, line) }],
                    evidence: format!("reads {:?}, none bound or changed in the loop", reads.iter().collect::<HashSet<_>>()),
                    score: 40 + f.lines() / 4,
                });
            }
        }
    }
    out
}

fn alloc_kind(e: &syn::Expr, m: Option<&syn::Macro>) -> Option<&'static str> {
    if let Some(m) = m {
        if let Some((_, n)) = flow::vec_repeat(m) {
            if !literal_len(&n) {
                return Some("vec![x; n]");
            }
        }
        return None;
    }
    match e {
        syn::Expr::Call(c) => {
            let s = c.func.to_token_stream().to_string().replace(' ', "");
            if (s.ends_with("Vec::with_capacity") || s.ends_with("vec_zeroed")) && !c.args.iter().all(literal_len) {
                return Some("Vec::with_capacity(n)");
            }
            None
        }
        syn::Expr::MethodCall(mc) => {
            let n = mc.method.to_string();
            if n == "to_vec" {
                return Some(".to_vec()");
            }
            if n == "collect" && mc.turbofish.as_ref().is_some_and(|t| t.to_token_stream().to_string().contains("Vec")) {
                return Some(".collect::<Vec<_>>()");
            }
            None
        }
        _ => None,
    }
}

const ROUNDISH: &[&str] = &["round", "rounds", "layer", "layers", "vars", "var", "level", "levels", "step", "steps", "log", "fold", "folds", "num"];

/// Fresh allocations inside round loops of sum-check-like provers and verifiers.
pub fn round_allocs(ctx: &Ctx) -> Vec<Finding> {
    let mut out = Vec::new();
    for (i, f) in ctx.model.fns.iter().enumerate() {
        if f.is_test {
            continue;
        }
        let ft = name_tokens(&f.name);
        let fn_roundy = ft.iter().any(|t| ["sumcheck", "sum", "round", "rounds", "fold", "zerocheck", "gkr", "layer", "prove", "verify"].contains(&t.as_str()));
        for (l, _) in &ctx.shapes[i].loops {
            let (head, body): (String, &syn::Block) = match l {
                syn::Expr::ForLoop(x) => (format!("{} {}", x.pat.to_token_stream(), x.expr.to_token_stream()), &x.body),
                syn::Expr::While(x) => (x.cond.to_token_stream().to_string(), &x.body),
                syn::Expr::Loop(x) => (String::new(), &x.body),
                _ => continue,
            };
            let ht = name_tokens(&head);
            let roundy = ht.iter().any(|t| ROUNDISH.contains(&t.as_str()));
            if !(roundy && fn_roundy) {
                continue;
            }
            let inner = flow::shape(body);
            let mut sites = Vec::new();
            for (c, _) in &inner.calls {
                if c.in_closure {
                    continue;
                }
                if let Some(k) = alloc_kind(c.expr, None) {
                    sites.push((k, call_line(c.expr, f)));
                }
            }
            for (m, _) in &inner.macros {
                if let Some(k) = alloc_kind(&syn::parse_quote!(()), Some(m)) {
                    sites.push((k, m.path.segments[0].ident.span().start().line));
                }
            }
            sites.sort();
            sites.dedup();
            if sites.is_empty() {
                continue;
            }
            let line = l.to_token_stream().into_iter().next().map(|t| t.span().start().line).unwrap_or(f.line);
            let kinds: Vec<String> = sites.iter().map(|(k, l)| format!("{k} at {l}")).collect();
            out.push(Finding {
                class: "alloc.round".into(),
                title: format!("{} allocates {} fresh buffer(s) per iteration of `{}`", f.qual(), sites.len(), head.chars().take(60).collect::<String>()),
                members: vec![Member { label: f.qual(), loc: format!("{}:{}", f.file, line) }],
                evidence: kinds.join(", "),
                score: 30 * sites.len(),
            });
        }
    }
    out
}

const RECHECK: &[&str] = &["mle", "eval", "eq", "table", "check", "verify", "sum", "dot", "recompute", "naive", "reference", "slow", "direct", "brute"];

/// Whole-table re-checks under debug assertions on prover and verifier paths.
pub fn debug_rechecks(ctx: &Ctx) -> Vec<Finding> {
    let mut out = Vec::new();
    for (i, f) in ctx.model.fns.iter().enumerate() {
        if f.is_test {
            continue;
        }
        let shape = &ctx.shapes[i];
        let mut sites: Vec<(usize, String)> = Vec::new();
        for (m, _) in &shape.macros {
            let name = m.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
            if !name.starts_with("debug_assert") {
                continue;
            }
            let Ok(args) = m.parse_body_with(syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated) else { continue };
            for a in args.iter() {
                let s = flow::shape_expr(a);
                for (c, _) in &s.calls {
                    let named = name_tokens(&c.name).iter().any(|t| RECHECK.contains(&t.as_str()));
                    // A helper from a crate outside the analyzed set still counts by a telling name.
                    let telling = name_tokens(&c.name).iter().any(|t| ["mle", "naive", "recompute", "brute", "reference"].contains(&t.as_str()));
                    if (ctx.callee_costly(c) && (named || !c.method)) || (named && !c.method && !ctx.resolve(c).is_empty()) || (telling && !c.method) {
                        sites.push((m.path.segments[0].ident.span().start().line, format!("{name}! calls {}", c.name)));
                    }
                }
            }
        }
        let regions: Vec<&syn::Expr> = shape.debug_regions.clone();
        for r in regions {
            let s = flow::shape_expr(r);
            if let Some((c, _)) = s.calls.iter().find(|(c, _)| ctx.callee_costly(c)) {
                let line = r.to_token_stream().into_iter().next().map(|t| t.span().start().line).unwrap_or(f.line);
                sites.push((line, format!("cfg!(debug_assertions) block calls {}", c.name)));
            }
        }
        for st in &shape.debug_stmts {
            let mut s = Shape::default();
            s.visit_stmt(st);
            if let Some((c, _)) = s.calls.iter().find(|(c, _)| ctx.callee_costly(c)) {
                let line = st.to_token_stream().into_iter().next().map(|t| t.span().start().line).unwrap_or(f.line);
                sites.push((line, format!("#[cfg(debug_assertions)] statement calls {}", c.name)));
            }
        }
        sites.dedup();
        for (line, what) in sites {
            let hot = is_prover(f) || is_verifier(f) || f.trait_.is_some();
            out.push(Finding {
                class: "debug.recheck".into(),
                title: format!("{} re-checks under debug assertions", f.qual()),
                members: vec![Member { label: f.qual(), loc: format!("{}:{line}", f.file) }],
                evidence: format!("{what}{}", if hot { " on a prover or verifier path" } else { "" }),
                score: if hot { 120 } else { 40 },
            });
        }
    }
    out
}

/// Verifiers that build a whole table on every iteration of a loop.
pub fn tables_in_loops(ctx: &Ctx) -> Vec<Finding> {
    let mut out = Vec::new();
    for (i, f) in ctx.model.fns.iter().enumerate() {
        if f.is_test || !is_verifier(f) {
            continue;
        }
        for (c, d) in &ctx.shapes[i].calls {
            if *d == 0 || c.in_closure {
                continue;
            }
            let t = name_tokens(&c.name);
            if !(t.iter().any(|x| x == "table" || x == "tables") && ctx.callee_costly(c)) {
                continue;
            }
            // A table over a literal handful of coordinates is a few entries.
            let small = match c.expr {
                syn::Expr::Call(x) => x.args.iter().all(|a| matches!(a, syn::Expr::Reference(r) if matches!(&*r.expr, syn::Expr::Array(_))) || matches!(a, syn::Expr::Array(_))),
                _ => false,
            };
            if small {
                continue;
            }
            out.push(Finding {
                class: "table.loop".into(),
                title: format!("{} builds {} inside a loop", f.qual(), c.name),
                members: vec![Member { label: f.qual(), loc: format!("{}:{}", f.file, call_line(c.expr, f)) }],
                evidence: format!("loop depth {d}; a verifier needs evaluations, not tables"),
                score: 80 * d,
            });
        }
    }
    out
}

/// A large table filled with products of entries of smaller tables indexed by
/// different loop variables: an outer product a structured form avoids.
pub fn materialized(ctx: &Ctx) -> Vec<Finding> {
    let mut out = Vec::new();
    for (i, f) in ctx.model.fns.iter().enumerate() {
        if f.is_test {
            continue;
        }
        let shape = &ctx.shapes[i];
        let big: Vec<String> = shape
            .macros
            .iter()
            .filter_map(|(m, _)| flow::vec_repeat(m))
            .filter_map(|(_, n)| {
                let s = n.to_token_stream().to_string();
                (s.contains("<<") || s.matches('*').count() >= 2).then_some(s)
            })
            .collect();
        if big.is_empty() {
            continue;
        }
        // Locals bound to an indexed entry, `let e = t[i];`.
        #[derive(Default)]
        struct Entries {
            idx: HashMap<String, String>,
            products: Vec<(usize, String)>,
            depth: usize,
        }
        fn index_base(e: &syn::Expr, idx: &HashMap<String, String>) -> Option<String> {
            match e {
                syn::Expr::Index(x) => Some(x.expr.to_token_stream().to_string()),
                syn::Expr::Path(p) if p.path.segments.len() == 1 => idx.get(&p.path.segments[0].ident.to_string()).cloned(),
                syn::Expr::Paren(p) => index_base(&p.expr, idx),
                syn::Expr::Unary(u) => index_base(&u.expr, idx),
                _ => None,
            }
        }
        impl<'ast> Visit<'ast> for Entries {
            fn visit_local(&mut self, l: &'ast syn::Local) {
                if let (syn::Pat::Ident(p), Some(init)) = (&l.pat, &l.init) {
                    if let syn::Expr::Index(x) = &*init.expr {
                        self.idx.insert(p.ident.to_string(), x.expr.to_token_stream().to_string());
                    }
                }
                syn::visit::visit_local(self, l);
            }
            fn visit_expr(&mut self, e: &'ast syn::Expr) {
                let lp = matches!(e, syn::Expr::ForLoop(_) | syn::Expr::While(_) | syn::Expr::Loop(_));
                if lp {
                    self.depth += 1;
                }
                if let syn::Expr::Binary(b) = e {
                    let assign = matches!(b.op, syn::BinOp::BitXorAssign(_) | syn::BinOp::AddAssign(_));
                    if assign && self.depth >= 2 && matches!(&*b.left, syn::Expr::Index(_)) {
                        if let syn::Expr::Binary(r) = &*b.right {
                            if matches!(r.op, syn::BinOp::Mul(_)) {
                                if let (Some(x), Some(y)) = (index_base(&r.left, &self.idx), index_base(&r.right, &self.idx)) {
                                    if x != y {
                                        let line = b.left.to_token_stream().into_iter().next().map(|t| t.span().start().line).unwrap_or(0);
                                        self.products.push((line, format!("{x}[·] * {y}[·]")));
                                    }
                                }
                            }
                        }
                    }
                }
                syn::visit::visit_expr(self, e);
                if lp {
                    self.depth -= 1;
                }
            }
        }
        let mut en = Entries::default();
        en.visit_block(&f.body);
        if en.products.is_empty() {
            continue;
        }
        let (line, what) = en.products[0].clone();
        out.push(Finding {
            class: "materialize.outer".into(),
            title: format!("{} fills a table of size {} with products of smaller tables", f.qual(), big[0]),
            members: vec![Member { label: f.qual(), loc: format!("{}:{line}", f.file) }],
            evidence: format!("{} product write(s) in nested loops, e.g. {what}", en.products.len()),
            score: 150 + 20 * en.products.len(),
        });
    }
    out
}

/// Integer literals of at least 256 that are not powers of two.
pub fn rare_literals(f: &FnInfo) -> Vec<u64> {
    let mut v = Vec::new();
    let mut toks = Vec::new();
    crate::model::flat(f.body.to_token_stream(), &mut toks);
    for t in toks {
        if let crate::model::Tok::Lit(l) = t {
            if let Some(n) = parse_int(&l) {
                if n >= 256 && n & (n - 1) != 0 && n != u64::MAX && n.count_ones() > 1 && (n + 1) & n != 0 {
                    v.push(n);
                }
            }
        }
    }
    v.sort();
    v.dedup();
    v
}

pub fn parse_int(s: &str) -> Option<u64> {
    let s = s.replace('_', "");
    let strip = |s: &str| -> String {
        for suf in ["u128", "usize", "u64", "u32", "u16", "u8", "i128", "isize", "i64", "i32", "i16", "i8"] {
            if let Some(x) = s.strip_suffix(suf) {
                return x.to_string();
            }
        }
        s.to_string()
    };
    let s = strip(&s);
    if let Some(h) = s.strip_prefix("0x") {
        u64::from_str_radix(h, 16).ok()
    } else if let Some(b) = s.strip_prefix("0b") {
        u64::from_str_radix(b, 2).ok()
    } else if let Some(o) = s.strip_prefix("0o") {
        u64::from_str_radix(o, 8).ok()
    } else {
        s.parse().ok()
    }
}

pub struct LeanDecl {
    pub name: String,
    pub module: String,
    pub kind: String,
    pub lits: Vec<u64>,
}

/// Rust that restates Lean: functions citing Lean definitions without
/// calling compiled Lean, types named after Lean declarations, and constant
/// tables shared with a Lean definition.
pub fn mirrors(ctx: &Ctx, lean: &[LeanDecl]) -> Vec<Finding> {
    let mut out = Vec::new();
    if lean.is_empty() {
        return out;
    }
    let mut suffix: HashMap<String, Vec<usize>> = HashMap::new();
    let mut short: HashMap<String, Vec<usize>> = HashMap::new();
    for (k, d) in lean.iter().enumerate() {
        let parts: Vec<&str> = d.name.split('.').collect();
        for s in 0..parts.len().saturating_sub(1) {
            suffix.entry(parts[s..].join(".")).or_default().push(k);
        }
        if let Some(last) = parts.last() {
            short.entry(last.to_string()).or_default().push(k);
        }
    }
    // Citations in docs and comments.
    for (i, f) in ctx.model.fns.iter().enumerate() {
        if f.is_test {
            continue;
        }
        let mut cited: Vec<usize> = Vec::new();
        for raw in f.text.split(|c: char| !(c.is_alphanumeric() || c == '.' || c == '_' || c == '\'')) {
            let w = raw.trim_matches('.');
            if !w.contains('.') || !w.chars().next().is_some_and(|c| c.is_uppercase()) {
                continue;
            }
            if let Some(ks) = suffix.get(w) {
                if ks.len() <= 3 {
                    cited.extend(ks.iter().copied().filter(|&k| lean[k].kind != "theorem"));
                }
            }
        }
        cited.sort();
        cited.dedup();
        if cited.is_empty() {
            continue;
        }
        let computes = ctx.costly[i] || flow::token_count(&f.body) >= 100;
        if !computes || ctx.calls_foreign(i) {
            continue;
        }
        let snake = |x: &str| name_tokens(x).join("_");
        let fname = snake(&f.name);
        // What ties the function to the citation beyond the mention.
        let same: Vec<&str> = cited.iter().filter(|&&k| lean[k].name.rsplit('.').next().is_some_and(|s| snake(s).len() >= 4 && (snake(s) == fname || fname.contains(&snake(s))))).map(|&k| lean[k].name.as_str()).collect();
        let preds = cited.iter().any(|&k| lean[k].kind == "pred");
        let low = f.text.to_lowercase();
        let phrase = ["mirror", "restat", "port of", "same as", "matches the lean", "lean's", "as in lean", "check `", "decides"].iter().any(|p| low.contains(p));
        // Work done by the helpers it delegates to counts once.
        let delegates: usize = {
            let mut seen = HashSet::new();
            ctx.shapes[i].calls.iter().flat_map(|(c, _)| { let v = ctx.resolve(c); if v.len() == 1 { v } else { Vec::new() } }).filter(|j| *j != i && seen.insert(*j)).map(|j| ctx.model.fns[j].lines()).sum::<usize>().min(2000)
        };
        let weight = 1 + 2 * usize::from(!same.is_empty()) + usize::from(phrase) + usize::from(preds);
        let names: Vec<String> = cited.iter().map(|&k| format!("{} ({})", lean[k].name, lean[k].kind)).collect();
        out.push(Finding {
            class: "mirror.cite".into(),
            title: if preds { format!("{} decides the Lean predicate it cites", f.qual()) } else { format!("{} computes what it cites from Lean", f.qual()) },
            members: vec![member(f)],
            evidence: format!("cites {}{}; calls no compiled Lean; {} lines, {} in direct helpers", names.join(", "), if same.is_empty() { String::new() } else { format!(" under the same name") }, f.lines(), delegates),
            score: (f.lines() + delegates) * weight / 2,
        });
    }
    // Types named after Lean declarations.
    let mut seen: HashMap<String, Vec<Member>> = HashMap::new();
    for t in &ctx.model.types {
        if t.is_test || t.name.len() < 8 || !t.name.chars().next().is_some_and(|c| c.is_uppercase()) {
            continue;
        }
        if let Some(ks) = short.get(&t.name) {
            if ks.iter().any(|&k| lean[k].kind != "theorem") {
                seen.entry(t.name.clone()).or_default().push(Member { label: t.name.clone(), loc: format!("{}:{}", t.file, t.line) });
            }
        }
    }
    for (name, ms) in seen {
        let ks = &short[&name];
        let lean_names: Vec<String> = ks.iter().map(|&k| format!("{} ({})", lean[k].name, lean[k].module)).take(4).collect();
        out.push(Finding {
            class: "mirror.name".into(),
            title: format!("Rust type `{name}` shares its name with Lean"),
            members: ms,
            evidence: format!("Lean: {}", lean_names.join(", ")),
            score: 20,
        });
    }
    // Shared constant tables.
    let mut inv: HashMap<u64, Vec<usize>> = HashMap::new();
    for (k, d) in lean.iter().enumerate() {
        for &x in &d.lits {
            if x >= 256 {
                inv.entry(x).or_default().push(k);
            }
        }
    }
    for f in ctx.model.fns.iter() {
        if f.is_test {
            continue;
        }
        let lits = rare_literals(f);
        if lits.len() < 6 {
            continue;
        }
        let mut count: HashMap<usize, usize> = HashMap::new();
        for x in &lits {
            if let Some(ks) = inv.get(x) {
                if ks.len() > 30 {
                    continue;
                }
                for &k in ks {
                    *count.entry(k).or_default() += 1;
                }
            }
        }
        let mut best: Vec<(usize, usize)> = count.into_iter().filter(|&(k, c)| {
            let lk = lean[k].lits.iter().filter(|&&x| x >= 256).count();
            c >= 6 && c * 5 >= 2 * (lits.len() + lk - c)
        }).collect();
        best.sort_by(|a, b| b.1.cmp(&a.1));
        if best.is_empty() {
            continue;
        }
        let names: Vec<String> = best.iter().take(4).map(|&(k, c)| format!("{} ({c} shared)", lean[k].name)).collect();
        out.push(Finding {
            class: "mirror.literals".into(),
            title: format!("{} holds a constant table Lean also holds", f.qual()),
            members: vec![member(f)],
            evidence: format!("{} rare literals; Lean {}", lits.len(), names.join(", ")),
            score: best[0].1 * 5,
        });
    }
    out
}
