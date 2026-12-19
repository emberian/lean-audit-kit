//! Intraprocedural facts: which identifiers an expression reads, which a
//! pattern binds, and, per local, the set of parameters it may be derived
//! from (a bit per parameter, unioned through `let`, assignment, mutating
//! method calls, `for` and `if let`/`match` bindings, to a fixed point).

use quote::ToTokens;
use std::collections::{HashMap, HashSet};
use syn::visit::Visit;

pub fn pat_idents(p: &syn::Pat, out: &mut Vec<String>) {
    match p {
        syn::Pat::Ident(i) => {
            out.push(i.ident.to_string());
            if let Some((_, sub)) = &i.subpat {
                pat_idents(sub, out);
            }
        }
        syn::Pat::Tuple(t) => t.elems.iter().for_each(|e| pat_idents(e, out)),
        syn::Pat::TupleStruct(t) => t.elems.iter().for_each(|e| pat_idents(e, out)),
        syn::Pat::Struct(s) => s.fields.iter().for_each(|f| pat_idents(&f.pat, out)),
        syn::Pat::Slice(s) => s.elems.iter().for_each(|e| pat_idents(e, out)),
        syn::Pat::Reference(r) => pat_idents(&r.pat, out),
        syn::Pat::Type(t) => pat_idents(&t.pat, out),
        syn::Pat::Or(o) => o.cases.iter().for_each(|e| pat_idents(e, out)),
        syn::Pat::Paren(p) => pat_idents(&p.pat, out),
        _ => {}
    }
}

/// Identifiers read: single-segment paths (locals, parameters, `self`) and
/// identifiers inside macro arguments.
#[derive(Default)]
pub struct Reads {
    pub names: Vec<String>,
}

impl<'ast> Visit<'ast> for Reads {
    fn visit_expr_path(&mut self, p: &'ast syn::ExprPath) {
        if p.qself.is_none() && p.path.leading_colon.is_none() && p.path.segments.len() == 1 {
            self.names.push(p.path.segments[0].ident.to_string());
        }
    }
    fn visit_macro(&mut self, m: &'ast syn::Macro) {
        let mut toks = Vec::new();
        crate::model::flat(m.tokens.clone(), &mut toks);
        let mut prev_dot = false;
        for t in toks {
            match &t {
                crate::model::Tok::Ident(i) => {
                    if !prev_dot {
                        self.names.push(i.clone());
                    }
                    prev_dot = false;
                }
                crate::model::Tok::Punct(p) => prev_dot = *p == '.',
                _ => prev_dot = false,
            }
        }
    }
}

pub fn reads_expr(e: &syn::Expr) -> Vec<String> {
    let mut r = Reads::default();
    r.visit_expr(e);
    r.names
}

/// Identifiers bound by patterns anywhere inside `e`.
#[derive(Default)]
pub struct Binds {
    pub names: HashSet<String>,
}

impl<'ast> Visit<'ast> for Binds {
    fn visit_pat(&mut self, p: &'ast syn::Pat) {
        let mut v = Vec::new();
        pat_idents(p, &mut v);
        self.names.extend(v);
        syn::visit::visit_pat(self, p);
    }
}

pub fn binds_expr(e: &syn::Expr) -> HashSet<String> {
    let mut b = Binds::default();
    b.visit_expr(e);
    b.names
}

const MUTATORS: &[&str] = &[
    "push", "extend", "extend_from_slice", "insert", "append", "push_str", "copy_from_slice", "fill",
    "resize", "set", "absorb", "absorb_ext", "update", "swap", "clone_from",
];

fn base_ident(e: &syn::Expr) -> Option<String> {
    match e {
        syn::Expr::Path(p) if p.path.segments.len() == 1 => Some(p.path.segments[0].ident.to_string()),
        syn::Expr::Field(f) => base_ident(&f.base),
        syn::Expr::Index(i) => base_ident(&i.expr),
        syn::Expr::Unary(u) => base_ident(&u.expr),
        syn::Expr::Paren(p) => base_ident(&p.expr),
        syn::Expr::MethodCall(m) => base_ident(&m.receiver),
        _ => None,
    }
}

pub struct Flow {
    pub deps: HashMap<String, u64>,
    pub n_params: usize,
}

impl Flow {
    pub fn new(params: &[crate::model::Param]) -> Flow {
        let mut deps = HashMap::new();
        for (i, p) in params.iter().enumerate().take(63) {
            *deps.entry(p.name.clone()).or_insert(0) |= 1u64 << i;
        }
        Flow { deps, n_params: params.len().min(63) }
    }

    pub fn mask(&self, names: &[String]) -> u64 {
        names.iter().fold(0, |m, n| m | self.deps.get(n).copied().unwrap_or(0))
    }

    pub fn mask_expr(&self, e: &syn::Expr) -> u64 {
        self.mask(&reads_expr(e)) | if draws(e) { DRAWN } else { 0 }
    }

    fn bind(&mut self, p: &syn::Pat, m: u64) {
        let mut v = Vec::new();
        pat_idents(p, &mut v);
        for n in v {
            *self.deps.entry(n).or_insert(0) |= m;
        }
    }

    pub fn run(&mut self, body: &syn::Block) {
        for _ in 0..3 {
            self.visit_block(body);
        }
    }
}

impl<'ast> Visit<'ast> for Flow {
    fn visit_local(&mut self, l: &'ast syn::Local) {
        if let Some(init) = &l.init {
            self.visit_expr(&init.expr);
            let m = self.mask_expr(&init.expr);
            self.bind(&l.pat, m);
        } else {
            self.bind(&l.pat, 0);
        }
    }
    fn visit_expr_assign(&mut self, a: &'ast syn::ExprAssign) {
        syn::visit::visit_expr_assign(self, a);
        let m = self.mask_expr(&a.right);
        if let Some(b) = base_ident(&a.left) {
            *self.deps.entry(b).or_insert(0) |= m;
        }
    }
    fn visit_expr_binary(&mut self, b: &'ast syn::ExprBinary) {
        syn::visit::visit_expr_binary(self, b);
        let assign = matches!(
            b.op,
            syn::BinOp::AddAssign(_) | syn::BinOp::SubAssign(_) | syn::BinOp::MulAssign(_) | syn::BinOp::DivAssign(_)
                | syn::BinOp::RemAssign(_) | syn::BinOp::BitXorAssign(_) | syn::BinOp::BitAndAssign(_)
                | syn::BinOp::BitOrAssign(_) | syn::BinOp::ShlAssign(_) | syn::BinOp::ShrAssign(_)
        );
        if assign {
            let m = self.mask_expr(&b.right);
            if let Some(x) = base_ident(&b.left) {
                *self.deps.entry(x).or_insert(0) |= m;
            }
        }
    }
    fn visit_expr_method_call(&mut self, c: &'ast syn::ExprMethodCall) {
        syn::visit::visit_expr_method_call(self, c);
        let name = c.method.to_string();
        if MUTATORS.contains(&name.as_str()) {
            let m = c.args.iter().fold(0, |m, a| m | self.mask_expr(a));
            if let Some(x) = base_ident(&c.receiver) {
                *self.deps.entry(x).or_insert(0) |= m;
            }
        }
    }
    fn visit_expr_for_loop(&mut self, f: &'ast syn::ExprForLoop) {
        self.visit_expr(&f.expr);
        let m = self.mask_expr(&f.expr);
        self.bind(&f.pat, m);
        self.visit_block(&f.body);
    }
    fn visit_expr_let(&mut self, l: &'ast syn::ExprLet) {
        self.visit_expr(&l.expr);
        let m = self.mask_expr(&l.expr);
        self.bind(&l.pat, m);
    }
    fn visit_expr_match(&mut self, mt: &'ast syn::ExprMatch) {
        self.visit_expr(&mt.expr);
        let m = self.mask_expr(&mt.expr);
        for arm in &mt.arms {
            self.bind(&arm.pat, m);
            if let Some((_, g)) = &arm.guard {
                self.visit_expr(g);
            }
            self.visit_expr(&arm.body);
        }
    }
    fn visit_expr_closure(&mut self, c: &'ast syn::ExprClosure) {
        // Closure parameters carry whatever the caller passes; their uses
        // inside the closure still read the captured locals.
        for p in &c.inputs {
            self.bind(p, 0);
        }
        self.visit_expr(&c.body);
    }
}

/// A call site: the callee's last path segment, an optional type qualifier
/// (`Type::f`), whether it is a method call, and the expression.
pub struct Call<'a> {
    pub name: String,
    pub qual: Option<String>,
    pub method: bool,
    pub expr: &'a syn::Expr,
    pub in_closure: bool,
}

/// Loops and calls of a body, each with its loop nesting depth.
#[derive(Default)]
pub struct Shape<'a> {
    pub loops: Vec<(&'a syn::Expr, usize)>,
    pub calls: Vec<(Call<'a>, usize)>,
    pub macros: Vec<(&'a syn::Macro, usize)>,
    pub depth: usize,
    pub closure: usize,
    /// `if cfg!(debug_assertions)` and `#[cfg(debug_assertions)]` regions.
    pub debug_regions: Vec<&'a syn::Expr>,
    pub debug_stmts: Vec<&'a syn::Stmt>,
}

fn is_debug_cfg_attr(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| a.path().is_ident("cfg") && a.meta.to_token_stream().to_string().contains("debug_assertions"))
}

impl<'a> Visit<'a> for Shape<'a> {
    fn visit_stmt(&mut self, s: &'a syn::Stmt) {
        let attrs: &[syn::Attribute] = match s {
            syn::Stmt::Local(l) => &l.attrs,
            syn::Stmt::Expr(syn::Expr::Block(b), _) => &b.attrs,
            syn::Stmt::Expr(syn::Expr::If(i), _) => &i.attrs,
            syn::Stmt::Expr(syn::Expr::ForLoop(f), _) => &f.attrs,
            syn::Stmt::Macro(m) => &m.attrs,
            _ => &[],
        };
        if is_debug_cfg_attr(attrs) {
            self.debug_stmts.push(s);
        }
        syn::visit::visit_stmt(self, s);
    }
    fn visit_expr(&mut self, e: &'a syn::Expr) {
        match e {
            syn::Expr::ForLoop(f) => {
                // The iterator expression runs once; the body once per item.
                self.loops.push((e, self.depth));
                self.visit_expr(&f.expr);
                self.depth += 1;
                self.visit_pat(&f.pat);
                self.visit_block(&f.body);
                self.depth -= 1;
                return;
            }
            syn::Expr::While(_) | syn::Expr::Loop(_) => {
                self.loops.push((e, self.depth));
                self.depth += 1;
                syn::visit::visit_expr(self, e);
                self.depth -= 1;
                return;
            }
            syn::Expr::Call(c) => {
                if let syn::Expr::Path(p) = &*c.func {
                    let segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
                    if let Some(last) = segs.last() {
                        let qual = if segs.len() >= 2 { Some(segs[segs.len() - 2].clone()) } else { None };
                        self.calls.push((Call { name: last.clone(), qual, method: false, expr: e, in_closure: self.closure > 0 }, self.depth));
                    }
                }
            }
            syn::Expr::MethodCall(m) => {
                self.calls.push((Call { name: m.method.to_string(), qual: None, method: true, expr: e, in_closure: self.closure > 0 }, self.depth));
                // Iterator pipelines that consume a sequence count as a loop.
                let n = m.method.to_string();
                if ["for_each", "fold", "sum", "product", "collect", "try_for_each"].contains(&n.as_str()) {
                    self.loops.push((e, self.depth));
                }
            }
            syn::Expr::If(i) => {
                if i.cond.to_token_stream().to_string().contains("debug_assertions") {
                    self.debug_regions.push(e);
                }
            }
            syn::Expr::Closure(_) => {
                self.closure += 1;
                syn::visit::visit_expr(self, e);
                self.closure -= 1;
                return;
            }
            _ => {}
        }
        syn::visit::visit_expr(self, e);
    }
    fn visit_macro(&mut self, m: &'a syn::Macro) {
        self.macros.push((m, self.depth));
        // Parse expression-like macro arguments so calls inside them count.
        let name = m.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
        if ["vec", "assert", "assert_eq", "assert_ne", "debug_assert", "debug_assert_eq", "debug_assert_ne", "format", "println", "eprintln", "write", "writeln", "matches"].contains(&name.as_str()) {
            if let Ok(args) = m.parse_body_with(syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated) {
                for a in args.iter() {
                    // Leak a boxed copy so the borrow outlives this visit: the
                    // model lives for the whole run.
                    let a: &'a syn::Expr = Box::leak(Box::new(a.clone()));
                    self.visit_expr(a);
                }
            } else if name == "vec" {
                if let Some((x, n)) = vec_repeat(m) {
                    let x: &'a syn::Expr = Box::leak(Box::new(x));
                    let n: &'a syn::Expr = Box::leak(Box::new(n));
                    self.visit_expr(x);
                    self.visit_expr(n);
                }
            }
        }
    }
}

/// `vec![x; n]` as its element and length.
pub fn vec_repeat(m: &syn::Macro) -> Option<(syn::Expr, syn::Expr)> {
    if !m.path.segments.last().is_some_and(|s| s.ident == "vec") {
        return None;
    }
    let ts = m.tokens.clone();
    let r: syn::ExprRepeat = syn::parse2(quote::quote!([#ts])).ok()?;
    Some((*r.expr, *r.len))
}

/// Method names whose results come from the transcript or a random source.
pub const DRAWS: &[&str] = &[
    "challenge", "challenges", "draw", "draws", "squeeze", "sample", "sample_ext", "read", "receive",
    "recv", "next_challenge", "challenge_ext", "draw_ext", "draw_point", "challenge_vec",
];

#[derive(Default)]
struct DrawFinder {
    hit: bool,
}

impl<'ast> Visit<'ast> for DrawFinder {
    fn visit_expr_method_call(&mut self, c: &'ast syn::ExprMethodCall) {
        let n = c.method.to_string();
        if DRAWS.contains(&n.as_str()) || n.starts_with("challenge") || n.starts_with("draw") {
            self.hit = true;
        }
        syn::visit::visit_expr_method_call(self, c);
    }
}

pub fn draws(e: &syn::Expr) -> bool {
    let mut d = DrawFinder::default();
    d.visit_expr(e);
    d.hit
}

/// The bit standing for "drawn from the transcript".
pub const DRAWN: u64 = 1 << 63;

pub fn shape(body: &syn::Block) -> Shape<'_> {
    let mut s = Shape::default();
    s.visit_block(body);
    s
}

pub fn shape_expr(e: &syn::Expr) -> Shape<'_> {
    let mut s = Shape::default();
    s.visit_expr(e);
    s
}

/// Count tokens of an expression or block.
pub fn token_count<T: ToTokens>(t: &T) -> usize {
    let mut v = Vec::new();
    crate::model::flat(t.to_token_stream(), &mut v);
    v.len()
}
