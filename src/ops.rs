//! Tree edit operations and queries. Everything goes in and comes out as S-expressions.
use crate::check::{Checked, Checker};
use crate::schema::{def_fields, shape_errors, valid_binder};
use crate::scope::{analyse, rewrite};
use crate::store::{Store, StoreError};
use crate::tree::*;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

fn s(x: &str) -> Tree {
    sym(x)
}
const EDITS: &[&str] = &["replace", "insert", "delete", "wrap", "unwrap", "swap", "move", "set-field", "rename"];
const QUERIES: &[&str] = &["define", "publish", "tx", "bind", "unbind", "retarget", "get", "check", "sig", "type-of", "ctx", "deps",
    "dependents", "names", "find"];

fn usage(name: &str) -> Tree {
    st(match name {
        "replace" => "(replace addr tree)",
        "insert" => "(insert addr index tree)",
        "delete" => "(delete addr)",
        "wrap" => "(wrap addr template-with-one-_)",
        "unwrap" => "(unwrap addr child)",
        "swap" => "(swap addr addr)",
        "move" => "(move from-addr to-parent-addr index)",
        "set-field" => "(set-field root :field tree)",
        _ => "(rename binder-addr new-name)",
    })
}

pub struct OpError {
    pub code: String,
    pub msg: String,
    pub extra: Vec<(&'static str, Tree)>,
}

impl From<StoreError> for OpError {
    fn from(e: StoreError) -> OpError {
        OpError { code: e.code.to_string(), msg: e.msg, extra: vec![] }
    }
}

pub fn operr<T>(code: &str, msg: &str) -> Result<T, OpError> {
    Err(OpError { code: code.to_string(), msg: msg.to_string(), extra: vec![] })
}
fn operr_x<T>(code: &str, msg: &str, extra: Vec<(&'static str, Tree)>) -> Result<T, OpError> {
    Err(OpError { code: code.to_string(), msg: msg.to_string(), extra })
}
fn path_err(msg: String) -> OpError {
    OpError { code: "E-OP-PATH".to_string(), msg, extra: vec![] }
}

pub fn diag(code: &str, msg: &str, at: Option<Tree>, extra: Vec<(&str, Option<Tree>)>) -> Tree {
    let mut out = vec![s("diag"), kw(":code"), s(code), kw(":severity"), s("error")];
    if let Some(a) = at {
        out.push(kw(":at"));
        out.push(a);
    }
    out.push(kw(":msg"));
    out.push(st(msg));
    for (k, v) in extra {
        if let Some(v) = v {
            out.push(kw(&format!(":{}", k)));
            out.push(v);
        }
    }
    list(out)
}

pub fn rejected(diags: Vec<Tree>) -> Tree {
    list(vec![s("rejected"), kw(":diags"), list(diags)])
}

/// Split :key value pairs from positional arguments.
fn kwargs(op: &Tree, start: usize) -> (Vec<Tree>, HashMap<String, Tree>) {
    let (mut pos, mut kws, mut i) = (vec![], HashMap::new(), start);
    while i < op.len() {
        match op.at(i) {
            Tree::Kw(k) if i + 1 < op.len() => {
                kws.insert(k.to_string(), op.at(i + 1).clone());
                i += 2;
            }
            x => {
                pos.push(x.clone());
                i += 1;
            }
        }
    }
    (pos, kws)
}

type Work = Vec<(String, Tree)>;
type Named = Vec<(String, BTreeSet<String>)>;

fn wget(work: &Work, h: &str) -> Tree {
    work.iter().find(|x| x.0 == h).map(|x| x.1.clone()).unwrap()
}
fn wset(work: &mut Work, h: &str, t: Tree) {
    if let Some(x) = work.iter_mut().find(|x| x.0 == h) {
        x.1 = t;
    }
}

pub struct Session {
    pub store: Store,
    checked: HashMap<String, Rc<Checked>>,
    /// hash of the latest result, addressable as $
    last: Option<String>,
    /// native code compiled so far (see compile.rs)
    pub jit: Option<Box<crate::compile::Jit>>,
    pub proofs: HashMap<String, Rc<crate::verify::Proof>>,
    /// macros of this session, by name, and how many expansions have been made (each names its own binders)
    macros: HashMap<String, crate::macros::Macro>,
    /// functions (defn) published in this session, as written (before expansion): a macro may call them
    fns: HashMap<String, Tree>,
    mac_ids: usize,
}

type R = Result<Tree, OpError>;

impl Session {
    pub fn new(store: Store) -> Session {
        Session { store, checked: HashMap::new(), last: None, jit: None, proofs: HashMap::new(), macros: HashMap::new(), fns: HashMap::new(), mac_ids: 0 }
    }

    /// Run a script; each result is rendered with the names bound at that moment.
    /// Results are handed over one by one: compiled code that aborts ends the process.
    pub fn run_script(&mut self, text: &str, mut out: impl FnMut(&Tree, String)) {
        match parse_all(text) {
            Ok(ops) => {
                for op in &ops {
                    let r = self.run(op);
                    let shown = self.text(&r);
                    out(&r, shown);
                }
            }
            Err(_) => {
                for r in self.run_text(text) {
                    let shown = self.text(&r);
                    out(&r, shown);
                }
            }
        }
    }

    pub fn run_text(&mut self, text: &str) -> Vec<Tree> {
        let ops = match parse_all(text) {
            Ok(ops) => ops,
            Err(e) => {
                let ch: Vec<char> = text.chars().collect();
                let before = &ch[..e.pos.min(ch.len())];
                let line = before.iter().filter(|c| **c == '\n').count() + 1;
                let col = e.pos - before.iter().rposition(|c| *c == '\n').map_or(0, |i| i + 1) + 1;
                return vec![rejected(vec![diag("E-SYNTAX", &e.msg, None, vec![("line", Some(int(line))), ("column", Some(int(col)))])])];
            }
        };
        ops.iter().map(|op| self.run(op)).collect()
    }

    pub fn run(&mut self, op: &Tree) -> Tree {
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.dispatch(op)));
        match r {
            Ok(Ok(t)) => t,
            Ok(Err(e)) => rejected(vec![diag(&e.code, &e.msg, None, e.extra.into_iter().map(|(k, v)| (k, Some(v))).collect())]),
            Err(p) => {
                let msg = p.downcast_ref::<String>().cloned().or_else(|| p.downcast_ref::<&str>().map(|x| x.to_string())).unwrap_or_default();
                rejected(vec![diag("E-INTERNAL", &msg, None, vec![])])
            }
        }
    }

    fn dispatch(&mut self, op: &Tree) -> R {
        let name = match op.head() {
            Some(n) => n,
            None => return operr("E-OP-UNKNOWN", "an operation is a list that starts with its name"),
        };
        if EDITS.contains(&name) {
            return self.tx(&[op.clone()], None);
        }
        match name {
            "define" => self.op_define(op),
            "publish" => self.op_publish(op),
            "tx" => self.op_tx(op),
            "bind" => self.op_bind(op),
            "unbind" => self.op_unbind(op),
            "retarget" => self.op_retarget(op),
            "get" => self.op_get(op),
            "check" => {
                let h = self.addr(op.at(1), None, None)?.0;
                Ok(self.result(&h, vec![]))
            }
            "sig" => self.op_sig(op),
            "type-of" => self.op_type_of(op),
            "ctx" => self.op_ctx(op),
            "deps" => {
                let h = self.addr(op.at(1), None, None)?.0;
                let mut v = vec![s("deps")];
                v.extend(self.store.deps(&h).iter().map(|x| rf(x, None)));
                Ok(list(v))
            }
            "dependents" => {
                let h = self.addr(op.at(1), None, None)?.0;
                let mut v = vec![s("dependents")];
                v.extend(self.store.dependents(&h).iter().map(|x| rf(x, None)));
                Ok(list(v))
            }
            "names" => self.op_names(),
            "find" => self.op_find(op),
            "run" | "build" | "ir" => crate::compile::op(self, op),
            "prove" => {
                let h = self.addr(op.at(1), None, None)?.0;
                let pr = crate::verify::prove(self, &h);
                self.last = Some(h.clone());
                Ok(list(vec![s("proof"), kw(":hash"), rfx(&h), kw(":status"), s(if pr.verified { "verified" } else { "unverified" }),
                             kw(":obligations"), int(pr.total), kw(":proved"), int(pr.proved_n), kw(":diags"), list(pr.diags.clone())]))
            }
            _ => {
                let mut all: Vec<&str> = EDITS.iter().chain(QUERIES.iter()).cloned().collect();
                all.sort();
                // a definition written as an operation: say how it is added
                let hint = if matches!(name, "defn" | "deftype" | "defspec" | "deflemma" | "defmacro" | "extern") { format!(": a definition is added with (publish ({} ...))", name) } else { String::new() };
                operr_x("E-OP-UNKNOWN", &format!("unknown operation {}{}", name, hint), vec![("expected", list(all.iter().map(|x| s(x)).collect()))])
            }
        }
    }

    pub fn namer(&self) -> impl Fn(&str) -> Option<String> + '_ {
        move |h: &str| self.store.name_of(h)
    }

    pub fn text(&self, result: &Tree) -> String {
        let n = self.namer();
        pretty(result, Some(&n), 100, 0)
    }

    // ---- checking ----
    pub fn check(&mut self, h: &str) -> Rc<Checked> {
        if let Some(c) = self.checked.get(h) {
            return c.clone();
        }
        let c = Rc::new(Checker::new(&self.store, h, &self.store.objects[h]).run().finish());
        self.checked.insert(h.to_string(), c.clone());
        c
    }

    fn result(&mut self, h: &str, extra: Vec<(&str, Option<Tree>)>) -> Tree {
        let c = self.check(h);
        self.last = Some(h.to_string());
        let mut out = vec![s("result"), kw(":hash"), rfx(h), kw(":status"), s(c.status)];
        for (k, v) in extra {
            if let Some(v) = v {
                out.push(kw(&format!(":{}", k)));
                out.push(v);
            }
        }
        out.push(kw(":diags"));
        out.push(list(c.diags.clone()));
        list(out)
    }

    // ---- storing ----
    /// Names of other definitions and hash prefixes -> full hash references.
    fn globalize(&self, tree: &Tree) -> Result<Tree, OpError> {
        let sc = analyse(tree);
        let mut m: HashMap<Path, Tree> = HashMap::new();
        for (p, (name, b)) in &sc.uses {
            if b.is_none() {
                let (base, member) = match name.split_once('.') {
                    Some((b, m)) => (b, Some(m).filter(|m| !m.is_empty())),
                    None => (&name[..], None),
                };
                if let Some(h) = self.store.names.get(base) {
                    m.insert(p.clone(), rf(h, member));
                }
            }
        }
        for (p, n) in subtrees(tree) {
            if let Some(r) = n.rf() {
                m.insert(p, rf(&self.store.expand(&r.hash)?, r.member.as_deref()));
            }
        }
        Ok(rewrite(tree, &m))
    }

    fn shape_diags(&self, tree: &Tree, root: &Tree) -> Vec<Tree> {
        shape_errors(tree).into_iter().map(|e| {
            let mut at = vec![s("@"), root.clone()];
            at.extend(nice_path(tree, &e.path));
            diag(e.code, &e.msg, Some(list(at)), vec![("expected", e.expected), ("found", e.found)])
        }).collect()
    }

    /// Name, hash reference or $ (the latest result) -> full hash.
    pub fn h(&self, x: &Tree) -> Result<String, OpError> {
        if x.is("$") {
            return match &self.last {
                Some(h) => Ok(h.clone()),
                None => operr("E-STORE-UNKNOWN", "$ refers to the latest result, and there is none yet"),
            };
        }
        Ok(self.store.resolve(x)?)
    }

    /// define + bind under the definition's own name, if it checks
    fn op_publish(&mut self, op: &Tree) -> R {
        if op.len() != 2 {
            return operr("E-OP-ARGS", "usage: (publish tree)");
        }
        if op.at(1).head() == Some("defmacro") {
            return self.op_defmacro(op.at(1));
        }
        let form = self.expand_macros(op.at(1))?;
        let ds = self.shape_diags(&form, &s("input"));
        if !ds.is_empty() {
            return Ok(rejected(ds));
        }
        let g = self.globalize(&form)?;
        let h = self.store.put(&g, false);
        let name = s(form.at(1).s().unwrap_or(""));
        if self.check(&h).status == "checked" {
            self.store.bind(name.s().unwrap(), &h);
            // the functions and the types an expansion computes with, as written
            if matches!(op.at(1).head(), Some("defn") | Some("deftype")) {
                self.fns.insert(name.s().unwrap().to_string(), op.at(1).clone());
            }
            return Ok(self.result(&h, vec![("bound", Some(list(vec![name])))]));
        }
        Ok(self.result(&h, vec![("not-rebound-draft", Some(list(vec![name])))]))
    }

    fn op_define(&mut self, op: &Tree) -> R {
        if op.len() != 2 {
            return operr("E-OP-ARGS", "usage: (define tree)");
        }
        if op.at(1).head() == Some("defmacro") {
            return self.op_defmacro(op.at(1));
        }
        let form = self.expand_macros(op.at(1))?;
        let ds = self.shape_diags(&form, &s("input"));
        if !ds.is_empty() {
            return Ok(rejected(ds));
        }
        let g = self.globalize(&form)?;
        let h = self.store.put(&g, false);
        Ok(self.result(&h, vec![]))
    }

    /// (defmacro ...): checked and kept for the rest of the session.
    fn op_defmacro(&mut self, form: &Tree) -> R {
        let (names, macros) = (&self.store.names, &self.macros);
        let (name, m) = crate::macros::define(form, &|n| names.contains_key(n) || macros.contains_key(n))?;
        // the body is checked as that of a function over trees; the macro is that function too, for bodies to call
        let f = crate::macros::as_fn(&name, &m);
        let ds = self.shape_diags(&f, &s("input"));
        if !ds.is_empty() {
            return Ok(rejected(ds));
        }
        let g = self.globalize(&f)?;
        let h = self.store.put(&g, false);
        if self.check(&h).status != "checked" {
            return Ok(self.result(&h, vec![("not-rebound-draft", Some(list(vec![s(&name)])))]));
        }
        self.store.bind(&name, &h);
        self.fns.insert(name.clone(), f);
        self.macros.insert(name.clone(), m);
        Ok(list(vec![s("macro"), s(&name)]))
    }

    /// The calls of macros in a form, expanded; a definition may not take the name of a macro.
    fn expand_macros(&mut self, t: &Tree) -> Result<Tree, OpError> {
        if self.macros.is_empty() {
            return Ok(t.clone());
        }
        if t.at(1).s().map_or(false, |n| self.macros.contains_key(n)) {
            return operr("E-MACRO-NAME", "the name is already defined");
        }
        let names = &self.store.names;
        let mut ids = self.mac_ids;
        let r = crate::macros::expand(t, &self.macros, &self.fns, &|n| names.contains_key(n), &mut ids);
        self.mac_ids = ids;
        r
    }

    // ---- addresses ----
    /// (@ root step...) -> (root hash, raw path). Inside a tx, work maps root hash -> current tree.
    pub fn addr(&self, a: &Tree, mut work: Option<&mut Work>, named: Option<&mut Named>) -> Result<(String, Path), OpError> {
        let a = if matches!(a, Tree::Sym(_) | Tree::Ref(_)) { list(vec![s("@"), a.clone()]) } else { a.clone() };
        if !(a.is_list() && a.len() >= 2 && a.at(0).is("@")) {
            return operr_x("E-OP-ADDR", "an address looks like (@ root step...)", vec![("found", a)]);
        }
        let h = self.h(a.at(1))?;
        if let Some(named) = named {
            if let Some(n) = a.at(1).s().filter(|n| *n != "$") {
                match named.iter_mut().find(|x| x.0 == h) {
                    Some(x) => {
                        x.1.insert(n.to_string());
                    }
                    None => named.push((h.clone(), [n.to_string()].into_iter().collect())),
                }
            }
        }
        let tree = match work.as_ref().and_then(|w| w.iter().find(|x| x.0 == h)) {
            Some(x) => x.1.clone(),
            None => self.store.objects[&h].clone(),
        };
        if let Some(w) = work.as_mut() {
            if !w.iter().any(|x| x.0 == h) {
                w.push((h.clone(), tree.clone()));
            }
        }
        let raw = raw_path(&tree, a.tail(2)).map_err(path_err)?;
        Ok((h, raw))
    }

    // ---- edits ----
    fn op_tx(&mut self, op: &Tree) -> R {
        let (ops, kws) = kwargs(op, 1);
        for o in &ops {
            if !o.head().map_or(false, |h| EDITS.contains(&h)) {
                let mut names: Vec<&str> = EDITS.to_vec();
                names.sort();
                return operr_x("E-OP-ARGS", "tx may contain only edit operations",
                               vec![("expected", list(names.iter().map(|x| s(x)).collect())), ("found", o.clone())]);
            }
        }
        self.tx(&ops, kws.get(":base"))
    }

    fn tx(&mut self, ops: &[Tree], base: Option<&Tree>) -> R {
        let (mut work, mut named): (Work, Named) = (vec![], vec![]);
        for o in ops {
            self.edit(o, &mut work, &mut named)?;
        }
        if let Some(b) = base {
            let want = self.h(b)?;
            for (h, names) in &named {
                if *h != want {
                    return operr_x("E-STORE-STALE", "the name no longer points at the base version",
                                   vec![("expected", rfx(&want)), ("found", rfx(h)), ("name", s(names.iter().next().unwrap()))]);
                }
            }
        }
        let mut ds = vec![];
        for (h, tree) in &work {
            if *tree != self.store.objects[h] {
                ds.extend(self.shape_diags(tree, &rfx(h)));
            }
        }
        if !ds.is_empty() {
            return Ok(rejected(ds));
        }
        let mut out = vec![];
        for (h, tree) in &work {
            if *tree == self.store.objects[h] {
                continue;
            }
            let mut canon_same = false;
            let g = self.globalize(tree)?;
            let new = self.store.put(&g, false);
            if new == *h {
                // only names changed (rename): refresh the stored projection
                self.store.put(&g, true);
                self.checked.remove(h);
                canon_same = true;
            }
            let names: Vec<Tree> = named.iter().find(|x| x.0 == *h).map(|x| x.1.iter().map(|n| s(n)).collect()).unwrap_or_default();
            let (mut bound, mut kept) = (vec![], vec![]);
            if self.check(&new).status == "checked" || canon_same {
                for n in &names {
                    self.store.bind(n.s().unwrap(), &new);
                    bound.push(n.clone());
                }
            } else {
                kept = names;
            }
            let opt = |v: Vec<Tree>| if v.is_empty() { None } else { Some(list(v)) };
            out.push(self.result(&new, vec![("was", Some(rfx(h))), ("bound", opt(bound)), ("not-rebound-draft", opt(kept))]));
        }
        if out.is_empty() {
            return Ok(list(vec![s("unchanged")]));
        }
        if out.len() == 1 {
            return Ok(out.pop().unwrap());
        }
        let mut v = vec![s("results")];
        v.extend(out);
        Ok(list(v))
    }

    fn edit(&mut self, o: &Tree, work: &mut Work, named: &mut Named) -> Result<(), OpError> {
        let name = o.head().unwrap_or("");
        let a = o.tail(1);
        let need = |n: usize| -> Result<(), OpError> {
            if a.len() != n {
                return operr_x("E-OP-ARGS", &format!("wrong number of arguments for {}", name), vec![("expected", usage(name))]);
            }
            Ok(())
        };
        match name {
            "replace" => {
                need(2)?;
                let (h, p) = self.addr(&a[0], Some(work), Some(named))?;
                let t = set_at(&wget(work, &h), &p, a[1].clone());
                wset(work, &h, t);
            }
            "insert" => {
                need(3)?;
                let (h, p) = self.addr(&a[0], Some(work), Some(named))?;
                let i = match &a[1] {
                    Tree::Int(i) => *i,
                    _ => return operr_x("E-OP-ARGS", "insert needs a child index", vec![("expected", usage(name))]),
                };
                let t = ins_at(&wget(work, &h), &p, i, a[2].clone()).map_err(path_err)?;
                wset(work, &h, t);
            }
            "delete" => {
                need(1)?;
                let (h, p) = self.addr(&a[0], Some(work), Some(named))?;
                if p.is_empty() {
                    return operr("E-OP-PATH", "cannot delete the root; use unbind");
                }
                let cur = wget(work, &h);
                let (par, last) = (&p[..p.len() - 1], p[p.len() - 1]);
                let parent = get_at(&cur, par);
                let mut tree = del_at(&cur, &p);
                if last > 0 && matches!(parent.at(last - 1), Tree::Kw(_)) {
                    // a field value goes together with its key
                    tree = del_at(&tree, &pj(par, &[last - 1]));
                }
                wset(work, &h, tree);
            }
            "wrap" => {
                need(2)?;
                let (h, p) = self.addr(&a[0], Some(work), Some(named))?;
                let spots: Vec<Path> = subtrees(&a[1]).into_iter().filter(|(_, n)| n.is("_")).map(|x| x.0).collect();
                if spots.len() != 1 {
                    return operr_x("E-OP-TEMPLATE", "the template must contain exactly one _", vec![("found", int(spots.len()))]);
                }
                let cur = wget(work, &h);
                let t = set_at(&cur, &p, set_at(&a[1], &spots[0], get_at(&cur, &p)));
                wset(work, &h, t);
            }
            "unwrap" => {
                need(2)?;
                let (h, p) = self.addr(&a[0], Some(work), Some(named))?;
                let cur = wget(work, &h);
                let node = get_at(&cur, &p);
                let q = raw_path(&node, &a[1..2]).map_err(path_err)?;
                wset(work, &h, set_at(&cur, &p, get_at(&node, &q)));
            }
            "swap" => {
                need(2)?;
                let (h, p) = self.addr(&a[0], Some(work), Some(named))?;
                let (h2, q) = self.addr(&a[1], Some(work), Some(named))?;
                if h != h2 || p.starts_with(&q) || q.starts_with(&p) {
                    return operr("E-OP-PATH", "swap needs two disjoint nodes of one definition");
                }
                let cur = wget(work, &h);
                let (x, y) = (get_at(&cur, &p), get_at(&cur, &q));
                wset(work, &h, set_at(&set_at(&cur, &p, y), &q, x));
            }
            "move" => {
                need(3)?;
                let (h, p) = self.addr(&a[0], Some(work), Some(named))?;
                let (h2, mut q) = self.addr(&a[1], Some(work), Some(named))?;
                let idx = match &a[2] {
                    Tree::Int(i) => Some(*i),
                    _ => None,
                };
                if h != h2 || p.is_empty() || q.starts_with(&p) || idx.is_none() {
                    return operr_x("E-OP-PATH", "move needs a node and a parent outside it, in one definition", vec![("expected", usage(name))]);
                }
                let mut i = idx.unwrap();
                let cur = wget(work, &h);
                let node = get_at(&cur, &p);
                let tree = del_at(&cur, &p);
                let (par, last) = (p[..p.len() - 1].to_vec(), p[p.len() - 1]);
                if q == par {
                    if i > last as i128 {
                        i -= 1;
                    }
                } else if q.starts_with(&par) && q[par.len()] > last {
                    q[par.len()] -= 1;
                }
                wset(work, &h, ins_at(&tree, &q, i, node).map_err(path_err)?);
            }
            "set-field" => {
                need(3)?;
                let (h, p) = self.addr(&a[0], Some(work), Some(named))?;
                let tree = wget(work, &h);
                let order: Vec<&str> = tree.head().and_then(def_fields).map(|f| f.iter().map(|k| k.trim_end_matches('?')).collect()).unwrap_or_default();
                let key = match &a[1] {
                    Tree::Kw(k) if p.is_empty() && order.contains(&&**k) => k.to_string(),
                    _ => return operr_x("E-OP-ARGS", "set-field needs a definition and one of its fields",
                                        vec![("expected", list(order.iter().map(|k| kw(k)).collect())), ("found", a[1].clone())]),
                };
                let f = fields(&tree);
                if let Some((_, i)) = f.get(&key) {
                    wset(work, &h, set_at(&tree, &[i], a[2].clone()));
                } else {
                    let mut at = tree.len();
                    let pos = order.iter().position(|k| *k == key).unwrap();
                    for k in &order[pos + 1..] {
                        if let Some((_, i)) = f.get(k) {
                            at = i - 1;
                            break;
                        }
                    }
                    let mut v = tree.items().to_vec();
                    v.insert(at, a[2].clone());
                    v.insert(at, a[1].clone());
                    wset(work, &h, list(v));
                }
            }
            "rename" => {
                need(2)?;
                let (h, p) = self.addr(&a[0], Some(work), Some(named))?;
                let (tree, new) = (wget(work, &h), &a[1]);
                let sc = if shape_errors(&tree).is_empty() { analyse(&tree) } else { Default::default() };
                if !sc.binders.iter().any(|b| b.0 == p) {
                    return operr_x("E-OP-RENAME", "the address must point at a binder (a name being introduced)", vec![("found", get_at(&tree, &p))]);
                }
                if !valid_binder(new) {
                    return operr_x("E-OP-RENAME", "not a valid name", vec![("found", new.clone())]);
                }
                let newn = new.s().unwrap();
                let taken = subtrees(&tree).into_iter().any(|(_, n)| n.s().map_or(false, |x| x.split('.').next() == Some(newn)));
                if taken {
                    return operr("E-OP-RENAME", &format!("the name {} already occurs in this definition", newn));
                }
                let mut m: HashMap<Path, Tree> = HashMap::new();
                m.insert(p.clone(), new.clone());
                for (q, (name, b)) in &sc.uses {
                    if b.as_ref() == Some(&p) {
                        let base_len = name.split('.').next().unwrap_or("").len();
                        m.insert(q.clone(), s(&format!("{}{}", newn, &name[base_len..])));
                    }
                }
                wset(work, &h, rewrite(&tree, &m));
            }
            _ => {}
        }
        Ok(())
    }

    // ---- namespace ----
    fn op_bind(&mut self, op: &Tree) -> R {
        if op.len() != 3 || !op.at(1).is_sym() {
            return operr("E-OP-ARGS", "usage: (bind name #hash)");
        }
        if !valid_binder(op.at(1)) {
            return operr_x("E-OP-ARGS", "not a valid name", vec![("found", op.at(1).clone())]);
        }
        let h = self.h(op.at(2))?;
        let c = self.check(&h);
        if c.status != "checked" {
            let mut ds = vec![diag("E-STORE-DRAFT", "a draft cannot be published under a name", None, vec![("found", Some(rfx(&h)))])];
            ds.extend(c.errors());
            return Ok(rejected(ds));
        }
        let name = op.at(1).s().unwrap();
        let old = self.store.names.get(name).cloned();
        self.store.bind(name, &h);
        let mut v = vec![s("bound"), op.at(1).clone(), rfx(&h)];
        if let Some(o) = old.filter(|o| *o != h) {
            v.push(kw(":was"));
            v.push(rfx(&o));
        }
        Ok(list(v))
    }

    fn op_unbind(&mut self, op: &Tree) -> R {
        let name = op.at(1).s().unwrap_or("").to_string();
        let h = match self.store.names.get(&name) {
            Some(h) if op.len() == 2 => h.clone(),
            _ => return operr("E-STORE-UNKNOWN", "usage: (unbind name) with a bound name"),
        };
        self.store.unbind(&name);
        Ok(list(vec![s("unbound"), op.at(1).clone(), rfx(&h)]))
    }

    fn op_retarget(&mut self, op: &Tree) -> R {
        if op.len() != 3 {
            return operr("E-OP-ARGS", "usage: (retarget old new)");
        }
        let (old, new) = (self.h(op.at(1))?, self.h(op.at(2))?);
        let mut m: HashMap<String, String> = HashMap::new();
        m.insert(old.clone(), new.clone());
        let mut affected: Vec<(usize, String, String)> = self.store.names.iter()
            .filter_map(|(n, h)| {
                let deps = self.store.all_deps(h);
                if deps.contains(&old) { Some((deps.len(), n.clone(), h.clone())) } else { None }
            }).collect();
        affected.sort();
        let mut out = vec![];
        let mut done: HashMap<String, String> = HashMap::new();
        for (_, n, h) in affected {
            if !done.contains_key(&h) {
                let tree = self.store.objects[&h].clone();
                let mp: HashMap<Path, Tree> = subtrees(&tree).into_iter().filter_map(|(p, x)| {
                    x.rf().and_then(|r| m.get(&r.hash).map(|to| (p, rf(to, r.member.as_deref()))))
                }).collect();
                let h2 = self.store.put(&rewrite(&tree, &mp), false);
                done.insert(h.clone(), h2.clone());
                m.insert(h.clone(), h2);
            }
            let h2 = done[&h].clone();
            let c = self.check(&h2);
            let ok = c.status == "checked";
            if ok {
                self.store.bind(&n, &h2);
            }
            out.push(list(vec![s(&n), rfx(&h), rfx(&h2), kw(":status"), s(c.status), kw(":rebound"), s(if ok { "true" } else { "false" }),
                               kw(":diags"), list(c.errors())]));
        }
        let same = self.store.sig_hash(&old) == self.store.sig_hash(&new);
        Ok(list(vec![s("retargeted"), kw(":sig"), s(if same { "same" } else { "changed" }), kw(":dependents"), list(out)]))
    }

    // ---- queries ----
    fn op_get(&mut self, op: &Tree) -> R {
        let (pos, kws) = kwargs(op, 1);
        let (h, p) = self.addr(pos.first().unwrap_or(&Tree::Int(-1)), None, None)?;
        let t = get_at(&self.store.objects[&h], &p);
        fn cut(n: &Tree, d: i128) -> Tree {
            match n {
                Tree::List(v) if !v.is_empty() => {
                    if d == 0 {
                        sym("...")
                    } else {
                        list(v.iter().map(|c| cut(c, d - 1)).collect())
                    }
                }
                _ => n.clone(),
            }
        }
        Ok(match kws.get(":depth") {
            Some(Tree::Int(d)) => cut(&t, *d),
            _ => t,
        })
    }

    fn op_sig(&mut self, op: &Tree) -> R {
        let (h, _) = self.addr(op.at(1), None, None)?;
        let t = self.store.objects[&h].clone();
        let f = fields(&t);
        match f.get(":body") {
            Some((_, i)) if t.head() != Some("deftype") => {
                let mut v = t.items().to_vec();
                v.drain(i - 1..=i);
                Ok(list(v))
            }
            _ => Ok(t),
        }
    }

    fn op_type_of(&mut self, op: &Tree) -> R {
        let (h, p) = self.addr(op.at(1), None, None)?;
        let c = self.check(&h);
        match c.types.get(&p) {
            Some(t) => Ok(list(vec![s("type"), t.clone()])),
            None => operr("E-OP-PATH", "this node is not an expression that was type-checked"),
        }
    }

    fn op_ctx(&mut self, op: &Tree) -> R {
        let (h, p) = self.addr(op.at(1), None, None)?;
        let c = self.check(&h);
        match c.ctxs.get(&p) {
            Some((env, state)) => {
                let mut v = vec![s("ctx")];
                v.extend(c.ctx_tree(env, state).items().iter().cloned());
                Ok(list(v))
            }
            None => operr("E-OP-PATH", "this node is not an expression that was type-checked"),
        }
    }

    fn op_names(&mut self) -> R {
        let names: Vec<(String, String)> = self.store.names.iter().map(|(n, h)| (n.clone(), h.clone())).collect();
        let mut v = vec![s("names")];
        for (n, h) in names {
            let kind = self.store.objects[&h].head().unwrap_or("").to_string();
            let status = self.check(&h).status;
            v.push(list(vec![s(&n), rfx(&h), s(&kind), s(status)]));
        }
        Ok(list(v))
    }

    fn op_find(&mut self, op: &Tree) -> R {
        if op.len() != 2 {
            return operr("E-OP-ARGS", "usage: (find pattern), _ matches one node, ___ the rest of a list");
        }
        let pat = self.name_refs(op.at(1))?;
        let mut out = vec![];
        for (n, h) in &self.store.names {
            let tree = &self.store.objects[h];
            for (p, node) in subtrees(tree) {
                if matches(&pat, &node) {
                    let mut a = vec![s("@"), s(n)];
                    a.extend(nice_path(tree, &p));
                    out.push(list(a));
                    if out.len() >= 100 {
                        let mut v = vec![s("found"), kw(":truncated"), s("true")];
                        v.extend(out);
                        return Ok(list(v));
                    }
                }
            }
        }
        let mut v = vec![s("found")];
        v.extend(out);
        Ok(list(v))
    }

    fn name_refs(&self, t: &Tree) -> Result<Tree, OpError> {
        match t {
            Tree::List(v) => Ok(list(v.iter().map(|x| self.name_refs(x)).collect::<Result<Vec<_>, _>>()?)),
            Tree::Sym(n) => {
                let (base, member) = match n.split_once('.') {
                    Some((b, m)) => (b, Some(m).filter(|m| !m.is_empty())),
                    None => (&n[..], None),
                };
                Ok(match self.store.names.get(base) {
                    Some(h) => rf(h, member),
                    None => t.clone(),
                })
            }
            Tree::Ref(r) => Ok(rf(&self.store.expand(&r.hash)?, r.member.as_deref())),
            _ => Ok(t.clone()),
        }
    }
}

fn matches(pat: &Tree, node: &Tree) -> bool {
    if pat.is("_") {
        return true;
    }
    if let Tree::List(pv) = pat {
        let nv = match node {
            Tree::List(nv) => nv,
            _ => return false,
        };
        if pv.last().map_or(false, |x| x.is("___")) {
            return nv.len() >= pv.len() - 1 && pv[..pv.len() - 1].iter().zip(nv.iter()).all(|(a, b)| matches(a, b));
        }
        return pv.len() == nv.len() && pv.iter().zip(nv.iter()).all(|(a, b)| matches(a, b));
    }
    pat == node
}
