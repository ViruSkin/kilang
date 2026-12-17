//! Content-addressed store of definitions plus a mutable namespace (name -> hash).
//!
//! Stored trees keep local names but refer to other definitions only by full hash, so the
//! hash of a tree never depends on the namespace. Hash: BLAKE2b-256, base32
//! (SPEC.md asks for BLAKE3).
use crate::scope::{analyse, self_path};
use crate::tree::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::path::PathBuf;

/// Canonical text: binders erased (written `_`), local uses numbered, the pattern `_` written `%_`, :doc and the name dropped.
/// An extern keeps its name: the name is the symbol it links to, so it is part of what the definition is.
pub fn canon(t: &Tree, drop_body: bool) -> String {
    let sc = analyse(t);
    let index: HashMap<&Path, usize> = sc.binders.iter().enumerate().map(|(i, (p, _))| (p, i)).collect();
    fn ser(n: &Tree, p: &mut Path, sc: &crate::scope::Scope, index: &HashMap<&Path, usize>, drop_body: bool, out: &mut String) {
        if index.contains_key(p) {
            out.push('_');
            return;
        }
        if let Some((s, Some(b))) = sc.uses.get(p) {
            if *b == self_path() {
                out.push_str("%self");
            } else {
                out.push_str(&format!("%{}", index[b]));
            }
            if let Some((_, m)) = s.split_once('.') {
                if !m.is_empty() {
                    out.push('.');
                    out.push_str(m);
                }
            }
            return;
        }
        match n {
            Tree::List(v) => {
                let top = p.is_empty();
                out.push('(');
                let (mut i, mut first) = (0, true);
                while i < v.len() {
                    if top && (v[i].is_kw(":doc") || (drop_body && v[i].is_kw(":body"))) {
                        i += 2;
                        continue;
                    }
                    if !first {
                        out.push(' ');
                    }
                    first = false;
                    if top && i == 1 && v[0].s() == Some("extern") {
                        out.push_str(&show(&v[i], None, true));
                    } else {
                        p.push(i);
                        ser(&v[i], p, sc, index, drop_body, out);
                        p.pop();
                    }
                    i += 1;
                }
                out.push(')');
            }
            Tree::Ref(r) => {
                out.push('#');
                out.push_str(&r.hash);
                if let Some(m) = &r.member {
                    if !m.is_empty() {
                        out.push('.');
                        out.push_str(m);
                    }
                }
            }
            Tree::Str(s) => out.push_str(&json_encode(s, true)),
            // a binder is written `_` above; the pattern `_` (and the `_` of `(rgn f _)`) binds nothing and must not
            // look the same, or `(t _ v _)` and `(t _ _ v)` would be one definition
            _ if n.is("_") => out.push_str("%_"),
            _ => out.push_str(&show(n, None, true)),
        }
    }
    let mut out = String::new();
    ser(t, &mut vec![], &sc, &index, drop_body, &mut out);
    out
}

// ---- BLAKE2b-256 ------------------------------------------------------------

const IV: [u64; 8] = [
    0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
];
const SIGMA: [[usize; 16]; 12] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
];

fn compress(h: &mut [u64; 8], block: &[u8; 128], t: u128, last: bool) {
    let mut m = [0u64; 16];
    for i in 0..16 {
        m[i] = u64::from_le_bytes(block[i * 8..i * 8 + 8].try_into().unwrap());
    }
    let mut v = [0u64; 16];
    v[..8].copy_from_slice(h);
    v[8..].copy_from_slice(&IV);
    v[12] ^= t as u64;
    v[13] ^= (t >> 64) as u64;
    if last {
        v[14] = !v[14];
    }
    let mut g = |a: usize, b: usize, c: usize, d: usize, x: u64, y: u64| {
        v[a] = v[a].wrapping_add(v[b]).wrapping_add(x);
        v[d] = (v[d] ^ v[a]).rotate_right(32);
        v[c] = v[c].wrapping_add(v[d]);
        v[b] = (v[b] ^ v[c]).rotate_right(24);
        v[a] = v[a].wrapping_add(v[b]).wrapping_add(y);
        v[d] = (v[d] ^ v[a]).rotate_right(16);
        v[c] = v[c].wrapping_add(v[d]);
        v[b] = (v[b] ^ v[c]).rotate_right(63);
    };
    for s in SIGMA.iter() {
        g(0, 4, 8, 12, m[s[0]], m[s[1]]);
        g(1, 5, 9, 13, m[s[2]], m[s[3]]);
        g(2, 6, 10, 14, m[s[4]], m[s[5]]);
        g(3, 7, 11, 15, m[s[6]], m[s[7]]);
        g(0, 5, 10, 15, m[s[8]], m[s[9]]);
        g(1, 6, 11, 12, m[s[10]], m[s[11]]);
        g(2, 7, 8, 13, m[s[12]], m[s[13]]);
        g(3, 4, 9, 14, m[s[14]], m[s[15]]);
    }
    for i in 0..8 {
        h[i] ^= v[i] ^ v[i + 8];
    }
}

pub fn blake2b_256(data: &[u8]) -> [u8; 32] {
    let mut h = IV;
    h[0] ^= 0x0101_0000 ^ 32;
    let mut t: u128 = 0;
    let mut rest = data;
    while rest.len() > 128 {
        t += 128;
        compress(&mut h, rest[..128].try_into().unwrap(), t, false);
        rest = &rest[128..];
    }
    let mut block = [0u8; 128];
    block[..rest.len()].copy_from_slice(rest);
    t += rest.len() as u128;
    compress(&mut h, &block, t, true);
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[i * 8..i * 8 + 8].copy_from_slice(&h[i].to_le_bytes());
    }
    out
}

pub fn digest(text: &str) -> String {
    const ALPHA: &[u8] = b"abcdefghijklmnopqrstuvwxyz234567";
    let d = blake2b_256(text.as_bytes());
    let (mut out, mut acc, mut bits) = (String::new(), 0u32, 0);
    for b in d {
        acc = (acc << 8) | b as u32;
        bits += 8;
        while bits >= 5 {
            bits -= 5;
            out.push(ALPHA[((acc >> bits) & 31) as usize] as char);
        }
    }
    if bits > 0 {
        out.push(ALPHA[((acc << (5 - bits)) & 31) as usize] as char);
    }
    out
}

pub struct StoreError {
    pub code: &'static str,
    pub msg: String,
}

fn unknown<T>(msg: String) -> Result<T, StoreError> {
    Err(StoreError { code: "E-STORE-UNKNOWN", msg })
}

pub struct Store {
    pub path: Option<PathBuf>,
    pub objects: HashMap<String, Tree>,
    pub names: BTreeMap<String, String>,
    pub sigs: RefCell<HashMap<String, std::rc::Rc<crate::check::Sig>>>,
    pub decls: RefCell<HashMap<String, Option<std::rc::Rc<crate::check::Decl>>>>,
}

impl Store {
    pub fn new(path: Option<&str>) -> Result<Store, String> {
        let mut s = Store {
            path: path.map(PathBuf::from),
            objects: HashMap::new(),
            names: BTreeMap::new(),
            sigs: RefCell::new(HashMap::new()),
            decls: RefCell::new(HashMap::new()),
        };
        if let Some(dir) = &s.path {
            let objs = dir.join("objects");
            fs::create_dir_all(&objs).map_err(|e| e.to_string())?;
            for ent in fs::read_dir(&objs).map_err(|e| e.to_string())? {
                let ent = ent.map_err(|e| e.to_string())?;
                let text = fs::read_to_string(ent.path()).map_err(|e| e.to_string())?;
                let name = ent.file_name().to_string_lossy().to_string();
                match parse(&text) {
                    Ok(t) => {
                        s.objects.insert(name, t);
                    }
                    Err(e) => return Err(format!("corrupt object {}: {}", name, e.msg)),
                }
            }
            if let Ok(text) = fs::read_to_string(dir.join("names")) {
                for line in text.lines() {
                    let mut it = line.split_whitespace();
                    if let (Some(n), Some(h)) = (it.next(), it.next()) {
                        s.names.insert(n.to_string(), h.to_string());
                    }
                }
            }
        }
        Ok(s)
    }

    pub fn put(&mut self, tree: &Tree, overwrite: bool) -> String {
        let h = digest(&canon(tree, false));
        if !self.objects.contains_key(&h) || overwrite {
            self.objects.insert(h.clone(), tree.clone());
            self.sigs.borrow_mut().remove(&h);
            self.decls.borrow_mut().remove(&h);
            if let Some(dir) = &self.path {
                let _ = fs::write(dir.join("objects").join(&h), show(tree, None, true) + "\n");
            }
        }
        h
    }

    pub fn sig_hash(&self, h: &str) -> String {
        let t = &self.objects[h];
        digest(&canon(t, t.head() != Some("deftype")))
    }

    pub fn expand(&self, prefix: &str) -> Result<String, StoreError> {
        if self.objects.contains_key(prefix) {
            return Ok(prefix.to_string());
        }
        let found: Vec<&String> = self.objects.keys().filter(|h| h.starts_with(prefix)).collect();
        if prefix.len() < 4 || found.len() != 1 {
            return unknown(format!("hash prefix #{} matches {} definitions", prefix, found.len()));
        }
        Ok(found[0].clone())
    }

    pub fn deps(&self, h: &str) -> BTreeSet<String> {
        subtrees(&self.objects[h]).into_iter().filter_map(|(_, n)| n.rf().map(|r| r.hash.clone())).collect()
    }

    pub fn all_deps(&self, h: &str) -> BTreeSet<String> {
        fn go(s: &Store, h: &str, acc: &mut BTreeSet<String>) {
            for d in s.deps(h) {
                if !acc.contains(&d) && s.objects.contains_key(&d) {
                    acc.insert(d.clone());
                    go(s, &d, acc);
                }
            }
        }
        let mut acc = BTreeSet::new();
        go(self, h, &mut acc);
        acc
    }

    pub fn dependents(&self, h: &str) -> BTreeSet<String> {
        self.objects.keys().filter(|o| self.deps(o).contains(h)).cloned().collect()
    }

    pub fn bind(&mut self, name: &str, h: &str) {
        self.names.insert(name.to_string(), h.to_string());
        self.save_names();
    }

    pub fn unbind(&mut self, name: &str) {
        self.names.remove(name);
        self.save_names();
    }

    fn save_names(&self) {
        if let Some(dir) = &self.path {
            let text: String = self.names.iter().map(|(n, h)| format!("{} {}\n", n, h)).collect();
            let tmp = dir.join("names.tmp");
            if fs::write(&tmp, text).is_ok() {
                let _ = fs::rename(&tmp, dir.join("names"));
            }
        }
    }

    pub fn name_of(&self, h: &str) -> Option<String> {
        self.names.iter().find(|(_, x)| *x == h).map(|(n, _)| n.clone())
    }

    /// Name (Sym) or Ref -> full hash.
    pub fn resolve(&self, x: &Tree) -> Result<String, StoreError> {
        match x {
            Tree::Ref(r) => self.expand(&r.hash),
            Tree::Sym(s) => match self.names.get(&**s) {
                Some(h) => Ok(h.clone()),
                None => unknown(format!("no definition is bound to the name {}", s)),
            },
            _ => unknown(format!("expected a name or a hash, got {}", show(x, None, false))),
        }
    }
}
