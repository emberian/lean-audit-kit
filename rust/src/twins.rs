//! Rust twins: functions, loop fragments and `impl` blocks whose bodies agree
//! after renaming their own locals. Calls, methods, fields and types keep
//! their names; small integer literals keep their values.

use crate::model::{flat, FnInfo, Tok};
use quote::ToTokens;
use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};

pub const WIDTH: usize = 32;

fn h64<T: Hash + ?Sized>(t: &T) -> u64 {
    let mut s = std::collections::hash_map::DefaultHasher::new();
    t.hash(&mut s);
    s.finish()
}

fn mix(a: u64, b: u64) -> u64 {
    let mut x = a ^ b.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    x ^= x >> 33;
    x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
    x ^= x >> 33;
    x
}

/// Normalized token strings of a body: its own bound names become `$k` by
/// first occurrence.
pub fn normalize<T: ToTokens>(t: &T, locals: &HashSet<String>) -> Vec<String> {
    let mut toks = Vec::new();
    flat(t.to_token_stream(), &mut toks);
    let mut rename: HashMap<String, usize> = HashMap::new();
    let mut out = Vec::with_capacity(toks.len());
    for t in toks {
        out.push(match t {
            Tok::Ident(s) => {
                if locals.contains(&s) {
                    let k = rename.len();
                    format!("${}", *rename.entry(s).or_insert(k))
                } else {
                    s
                }
            }
            Tok::Lit(s) => {
                match s.replace('_', "").parse::<u64>() {
                    Ok(v) if v < 1024 => s,
                    _ if s.starts_with('"') => "STR".into(),
                    _ => "LIT".into(),
                }
            }
            Tok::Punct(p) | Tok::Open(p) | Tok::Close(p) => p.to_string(),
        });
    }
    out
}

pub fn locals_of(f: &FnInfo) -> HashSet<String> {
    let mut b = crate::flow::Binds::default();
    syn::visit::Visit::visit_block(&mut b, &f.body);
    let mut s = b.names;
    for p in &f.params {
        s.insert(p.name.clone());
    }
    s
}

pub fn signature(tokens: &[String], k: usize) -> Vec<u64> {
    let mut sig = vec![u64::MAX; WIDTH];
    if tokens.len() < k {
        return sig;
    }
    for w in tokens.windows(k) {
        let h = h64(&w);
        for (j, s) in sig.iter_mut().enumerate() {
            let v = mix(h, j as u64 + 1);
            if v < *s {
                *s = v;
            }
        }
    }
    sig
}

pub fn similarity(a: &[u64], b: &[u64]) -> f64 {
    let same = a.iter().zip(b).filter(|(x, y)| x == y).count();
    same as f64 / WIDTH as f64
}

pub struct Unit {
    pub label: String,
    pub loc: String,
    pub file: String,
    pub owner: Option<String>,
    pub tokens: usize,
    pub exact: u64,
    pub sig: Vec<u64>,
}

/// Union-find groups of `units` that are exact (`exact` equal) or whose
/// estimated Jaccard is at least `threshold`.
pub fn cluster(units: &[Unit], threshold: f64, near: bool) -> Vec<(Vec<usize>, f64, bool)> {
    let mut parent: Vec<usize> = (0..units.len()).collect();
    fn find(p: &mut Vec<usize>, i: usize) -> usize {
        let mut r = i;
        while p[r] != r {
            r = p[r];
        }
        let mut x = i;
        while p[x] != r {
            let n = p[x];
            p[x] = r;
            x = n;
        }
        r
    }
    let mut best: HashMap<(usize, usize), f64> = HashMap::new();
    let mut exact_groups: HashMap<u64, Vec<usize>> = HashMap::new();
    for (i, u) in units.iter().enumerate() {
        exact_groups.entry(u.exact).or_default().push(i);
    }
    for g in exact_groups.values() {
        for w in g.windows(2) {
            let (a, b) = (find(&mut parent, w[0]), find(&mut parent, w[1]));
            parent[a.max(b)] = a.min(b);
            best.insert((w[0], w[1]), 1.0);
        }
    }
    if near {
        let rows = 4;
        let mut buckets: HashMap<(usize, u64), Vec<usize>> = HashMap::new();
        for (i, u) in units.iter().enumerate() {
            for band in 0..WIDTH / rows {
                let key = h64(&u.sig[band * rows..(band + 1) * rows]);
                buckets.entry((band, key)).or_default().push(i);
            }
        }
        for b in buckets.values() {
            if b.len() < 2 || b.len() > 40 {
                continue;
            }
            for x in 0..b.len() {
                for y in x + 1..b.len() {
                    let (i, j) = (b[x], b[y]);
                    if units[i].exact == units[j].exact {
                        continue;
                    }
                    let (ti, tj) = (units[i].tokens as f64, units[j].tokens as f64);
                    if ti.max(tj) / ti.min(tj) > 2.0 {
                        continue;
                    }
                    let s = similarity(&units[i].sig, &units[j].sig);
                    if s >= threshold {
                        let (a, c) = (find(&mut parent, i), find(&mut parent, j));
                        parent[a.max(c)] = a.min(c);
                        let e = best.entry((i.min(j), i.max(j))).or_insert(0.0);
                        *e = e.max(s);
                    }
                }
            }
        }
    }
    let mut groups: HashMap<usize, Vec<usize>> = HashMap::new();
    for i in 0..units.len() {
        let r = find(&mut parent, i);
        groups.entry(r).or_default().push(i);
    }
    let mut out = Vec::new();
    for g in groups.into_values() {
        if g.len() < 2 {
            continue;
        }
        let set: HashSet<usize> = g.iter().copied().collect();
        let mut sim: f64 = 0.0;
        let mut all_exact = true;
        for ((a, b), s) in &best {
            if set.contains(a) && set.contains(b) {
                sim = sim.max(*s);
            }
        }
        let e0 = units[g[0]].exact;
        if g.iter().any(|&i| units[i].exact != e0) {
            all_exact = false;
        }
        out.push((g, sim, all_exact));
    }
    out
}
