//! Source model: every function body in a set of Rust files, with its owner,
//! parameters, documentation, test status and source span.

use proc_macro2::{Span, TokenStream, TokenTree};
use quote::ToTokens;
use syn::visit::Visit;

#[derive(Clone)]
pub struct Param {
    pub name: String,
    pub ty: String,
}

#[derive(Clone)]
pub struct FnInfo {
    pub file: String,
    pub line: usize,
    pub end: usize,
    pub name: String,
    /// The `impl` self type, when a method.
    pub owner: Option<String>,
    /// The implemented trait, when a trait method.
    pub trait_: Option<String>,
    pub is_test: bool,
    pub params: Vec<Param>,
    pub body: syn::Block,
    pub doc: String,
    /// Source text of the function, comments included.
    pub text: String,
}

impl FnInfo {
    pub fn qual(&self) -> String {
        match &self.owner {
            Some(o) => format!("{o}::{}", self.name),
            None => self.name.clone(),
        }
    }
    pub fn loc(&self) -> String {
        format!("{}:{}", self.file, self.line)
    }
    pub fn lines(&self) -> usize {
        self.end + 1 - self.line
    }
}

#[derive(Clone)]
pub struct TypeInfo {
    pub file: String,
    pub line: usize,
    pub name: String,
    pub is_test: bool,
}

pub struct SourceFile {
    pub path: String,
    pub text: String,
}

#[derive(Default)]
pub struct Model {
    pub fns: Vec<FnInfo>,
    pub types: Vec<TypeInfo>,
    /// Functions declared in `extern` blocks (foreign calls, e.g. compiled Lean).
    pub externs: Vec<String>,
    pub parse_errors: Vec<String>,
}

pub fn is_test_path(path: &str) -> bool {
    path.split('/').any(|c| {
        c == "tests" || c == "benches" || c == "examples" || c == "fuzz" || c == "tests.rs" || c.ends_with("_tests.rs") || c.ends_with("_test.rs") || c.starts_with("test_")
    })
}

fn has_cfg_test(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| {
        let p = a.path();
        if p.is_ident("test") || p.segments.last().is_some_and(|s| s.ident == "test") {
            return true;
        }
        if p.is_ident("cfg") {
            let t = a.meta.to_token_stream().to_string();
            return t.contains("test") && !t.contains("not (test") && !t.contains("not(test");
        }
        false
    })
}

fn doc_of(attrs: &[syn::Attribute]) -> String {
    let mut out = String::new();
    for a in attrs {
        if a.path().is_ident("doc") {
            if let syn::Meta::NameValue(nv) = &a.meta {
                if let syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Str(s), .. }) = &nv.value {
                    out.push_str(&s.value());
                    out.push('\n');
                }
            }
        }
    }
    out
}

pub fn type_name(ty: &syn::Type) -> String {
    match ty {
        syn::Type::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default(),
        syn::Type::Reference(r) => type_name(&r.elem),
        _ => ty.to_token_stream().to_string(),
    }
}

struct Collector<'a> {
    file: &'a str,
    lines: Vec<&'a str>,
    test_depth: usize,
    file_test: bool,
    owner: Vec<(Option<String>, Option<String>)>,
    out: &'a mut Model,
}

impl Collector<'_> {
    fn span_text(&self, a: Span, b: Span) -> (usize, usize, String) {
        let (l0, l1) = (a.start().line, b.end().line);
        let text = if l0 >= 1 && l1 <= self.lines.len() && l0 <= l1 {
            self.lines[l0 - 1..l1].join("\n")
        } else {
            String::new()
        };
        (l0, l1, text)
    }

    fn push_fn(&mut self, attrs: &[syn::Attribute], sig: &syn::Signature, block: &syn::Block, start: Span) {
        let (line, end, text) = self.span_text(start, block.brace_token.span.close());
        let mut params = Vec::new();
        for input in &sig.inputs {
            match input {
                syn::FnArg::Receiver(r) => params.push(Param {
                    name: "self".into(),
                    ty: if r.mutability.is_some() || r.reference.as_ref().is_some_and(|(_, _)| r.mutability.is_some()) { "&mut Self".into() } else { "Self".into() },
                }),
                syn::FnArg::Typed(pt) => {
                    let ty = pt.ty.to_token_stream().to_string();
                    let mut names = Vec::new();
                    crate::flow::pat_idents(&pt.pat, &mut names);
                    if names.is_empty() {
                        names.push("_".into());
                    }
                    for n in names {
                        params.push(Param { name: n, ty: ty.clone() });
                    }
                }
            }
        }
        let (owner, trait_) = self.owner.last().cloned().unwrap_or((None, None));
        self.out.fns.push(FnInfo {
            file: self.file.to_string(),
            line,
            end,
            name: sig.ident.to_string(),
            owner,
            trait_,
            is_test: self.file_test || self.test_depth > 0 || has_cfg_test(attrs),
            params,
            body: block.clone(),
            doc: doc_of(attrs),
            text,
        });
    }
}

impl<'ast> Visit<'ast> for Collector<'_> {
    fn visit_item_mod(&mut self, m: &'ast syn::ItemMod) {
        let t = has_cfg_test(&m.attrs);
        if t {
            self.test_depth += 1;
        }
        syn::visit::visit_item_mod(self, m);
        if t {
            self.test_depth -= 1;
        }
    }
    fn visit_item_fn(&mut self, f: &'ast syn::ItemFn) {
        let start = f.sig.fn_token.span;
        let start = f.attrs.first().map(|a| a.pound_token.span).unwrap_or(start);
        self.owner.push((None, None));
        self.push_fn(&f.attrs, &f.sig, &f.block, start);
        // Nested items inside function bodies are rare; visit them for completeness.
        syn::visit::visit_block(self, &f.block);
        self.owner.pop();
    }
    fn visit_item_impl(&mut self, i: &'ast syn::ItemImpl) {
        let owner = type_name(&i.self_ty);
        let tr = i.trait_.as_ref().and_then(|(_, p, _)| p.segments.last().map(|s| s.ident.to_string()));
        let t = has_cfg_test(&i.attrs);
        if t {
            self.test_depth += 1;
        }
        self.owner.push((Some(owner), tr));
        for item in &i.items {
            if let syn::ImplItem::Fn(f) = item {
                let start = f.attrs.first().map(|a| a.pound_token.span).unwrap_or(f.sig.fn_token.span);
                self.push_fn(&f.attrs, &f.sig, &f.block, start);
            }
        }
        self.owner.pop();
        if t {
            self.test_depth -= 1;
        }
    }
    fn visit_item_trait(&mut self, t: &'ast syn::ItemTrait) {
        self.owner.push((Some(t.ident.to_string()), Some(t.ident.to_string())));
        for item in &t.items {
            if let syn::TraitItem::Fn(f) = item {
                if let Some(b) = &f.default {
                    let start = f.attrs.first().map(|a| a.pound_token.span).unwrap_or(f.sig.fn_token.span);
                    self.push_fn(&f.attrs, &f.sig, b, start);
                }
            }
        }
        self.owner.pop();
    }
    fn visit_item_struct(&mut self, s: &'ast syn::ItemStruct) {
        let line = s.ident.span().start().line;
        self.out.types.push(TypeInfo { file: self.file.into(), line, name: s.ident.to_string(), is_test: self.file_test || self.test_depth > 0 });
    }
    fn visit_item_enum(&mut self, s: &'ast syn::ItemEnum) {
        let line = s.ident.span().start().line;
        self.out.types.push(TypeInfo { file: self.file.into(), line, name: s.ident.to_string(), is_test: self.file_test || self.test_depth > 0 });
    }
    fn visit_item_foreign_mod(&mut self, f: &'ast syn::ItemForeignMod) {
        for item in &f.items {
            if let syn::ForeignItem::Fn(x) = item {
                self.out.externs.push(x.sig.ident.to_string());
            }
        }
    }
}

pub fn build(files: &[SourceFile]) -> Model {
    let mut model = Model::default();
    for f in files {
        match syn::parse_file(&f.text) {
            Ok(ast) => {
                let mut c = Collector {
                    file: &f.path,
                    lines: f.text.lines().collect(),
                    test_depth: 0,
                    file_test: is_test_path(&f.path),
                    owner: Vec::new(),
                    out: &mut model,
                };
                c.visit_file(&ast);
            }
            Err(e) => model.parse_errors.push(format!("{}: {e}", f.path)),
        }
    }
    model
}

/// A flattened token: groups become open and close marks.
pub enum Tok {
    Ident(String),
    Lit(String),
    Punct(char),
    Open(char),
    Close(char),
}

/// Flatten a token stream, descending into groups with their delimiters.
pub fn flat(ts: TokenStream, out: &mut Vec<Tok>) {
    for t in ts {
        match t {
            TokenTree::Group(g) => {
                let (open, close) = match g.delimiter() {
                    proc_macro2::Delimiter::Parenthesis => (Some('('), Some(')')),
                    proc_macro2::Delimiter::Brace => (Some('{'), Some('}')),
                    proc_macro2::Delimiter::Bracket => (Some('['), Some(']')),
                    proc_macro2::Delimiter::None => (None, None),
                };
                if let Some(o) = open {
                    out.push(Tok::Open(o));
                }
                flat(g.stream(), out);
                if let Some(c) = close {
                    out.push(Tok::Close(c));
                }
            }
            TokenTree::Ident(i) => out.push(Tok::Ident(i.to_string())),
            TokenTree::Literal(l) => out.push(Tok::Lit(l.to_string())),
            TokenTree::Punct(p) => out.push(Tok::Punct(p.as_char())),
        }
    }
}
