//! Type, effect, linearity and region checker. Proof obligations are NOT generated:
//! contracts and proof forms are only type-checked. Ported from the first prototype, in Python (since removed).
use crate::schema::*;
use crate::store::Store;
use crate::tree::*;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

fn s(x: &str) -> Tree {
    sym(x)
}
fn subst(t: &Tree, m: &HashMap<String, Tree>) -> Tree {
    match t {
        Tree::Sym(n) => m.get(&**n).cloned().unwrap_or_else(|| t.clone()),
        Tree::List(v) => list(v.iter().map(|x| subst(x, m)).collect()),
        Tree::Set(v) => mkset(v.iter().map(|x| subst(x, m)).collect()),
        _ => t.clone(),
    }
}
fn ord(u: &str) -> u8 {
    match u {
        "aff" => 1,
        "lin" => 2,
        _ => 0,
    }
}
const CODE_ONLY: &[&str] = &["loop", "par", "recur", "region", "device", "new", "box", "unbox", "borrow", "borrow!", "slice", "slice-as", "map-file", "set!", "grow!", "raise", "try", "cast", "cast%"];
const ARITH: &[&str] = &["+", "-", "*", "/", "mod", "+%", "-%", "*%", "bit-and", "bit-or", "bit-xor", "shl", "shr"];
const INTS_ONLY: &[&str] = &["mod", "+%", "-%", "*%", "bit-and", "bit-or", "bit-xor", "shl", "shr"];
/// the forms over trees, computed at expansion: words of the language only in a function that declares the effect
/// expand, and where no variable has the name
pub const TREE_WORDS: &[&str] = &["at", "drop", "num", "fail", "is-word", "is-name", "is-list"];

fn distance(a: &str, b: &str) -> usize {
    let (a, b): (Vec<char>, Vec<char>) = (a.chars().collect(), b.chars().collect());
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    for (i, x) in a.iter().enumerate() {
        let mut cur = vec![i + 1];
        for (j, y) in b.iter().enumerate() {
            cur.push((prev[j + 1] + 1).min(cur[j] + 1).min(prev[j] + (x != y) as usize));
        }
        prev = cur;
    }
    prev[b.len()]
}

/// Names within edit distance max(1, len/3), nearest first, then alphabetical.
pub fn close_matches(word: &str, pool: &[String], n: usize) -> Vec<String> {
    let limit = (word.chars().count() / 3).max(1);
    let scored: BTreeSet<(usize, String)> = pool.iter().filter(|c| *c != word).map(|c| (distance(word, c), c.clone())).collect();
    scored.into_iter().filter(|x| x.0 <= limit).take(n).map(|x| x.1).collect()
}

/// The regions that a type names (the second item of & and &!), in order.
fn rgn_names(t: &Tree, out: &mut Vec<String>) {
    if let Tree::List(v) = t {
        if matches!(t.head(), Some("&") | Some("&!")) && v.len() == 3 {
            if let Some(n) = v[1].s() {
                out.push(n.to_string());
            }
            rgn_names(&v[2], out);
        } else {
            for x in v.iter() {
                rgn_names(x, out);
            }
        }
    }
}

/// t with the regions named in m replaced.
fn rgn_subst(t: &Tree, m: &HashMap<String, Tree>) -> Tree {
    match t {
        Tree::List(v) if matches!(t.head(), Some("&") | Some("&!")) && v.len() == 3 => {
            let r = v[1].s().and_then(|n| m.get(n)).cloned().unwrap_or_else(|| v[1].clone());
            list(vec![v[0].clone(), r, rgn_subst(&v[2], m)])
        }
        Tree::List(v) => list(v.iter().map(|x| rgn_subst(x, m)).collect()),
        _ => t.clone(),
    }
}

/// A function type with region parameters of its own, written (-> (r...) (T...) T eff): inside it is
/// [->, params, ret, effs, (names)], the names made canonical (%h_k: k counts them as they first come in the
/// parameters, h is above every such type inside), so that types equal up to the names are equal trees.
/// None: one of the region parameters is the region of no parameter.
pub fn poly_fn(names: &[String], params: Vec<Tree>, ret: Tree, effs: Tree) -> Option<Tree> {
    if names.is_empty() {
        return Some(list(vec![s("->"), list(params), ret, effs]));
    }
    let mut seen = vec![];
    for x in &params {
        rgn_names(x, &mut seen);
    }
    let mut all = seen.clone();
    rgn_names(&ret, &mut all);
    let mut h = 0;
    for n in &all {
        if let Some(k) = n.strip_prefix('%').and_then(|x| x.split('_').next()).and_then(|x| x.parse::<usize>().ok()) {
            h = h.max(k + 1);
        }
    }
    let mut order: Vec<String> = vec![];
    for n in &seen {
        if names.contains(n) && !order.contains(n) {
            order.push(n.clone());
        }
    }
    if names.iter().any(|n| !order.contains(n)) {
        return None;
    }
    let canon: Vec<Tree> = (0..order.len()).map(|k| s(&format!("%{}_{}", h, k))).collect();
    let m: HashMap<String, Tree> = order.iter().cloned().zip(canon.iter().cloned()).collect();
    Some(list(vec![s("->"), list(params.iter().map(|x| rgn_subst(x, &m)).collect()), rgn_subst(&ret, &m), effs, list(canon)]))
}

/// A condition as a function type says it: parameter k is named %pk and the result %res, so that conditions equal
/// up to these names are equal trees.
fn cond_canon(t: &Tree, pn: &[String], res: Option<&str>) -> Tree {
    match t {
        Tree::Sym(n) => {
            if let Some(i) = pn.iter().position(|x| x == &**n) {
                s(&format!("%p{}", i))
            } else if res == Some(&**n) {
                s("%res")
            } else {
                t.clone()
            }
        }
        Tree::List(v) => list(v.iter().map(|x| cond_canon(x, pn, res)).collect()),
        _ => t.clone(),
    }
}

/// :pre and :post of a function type written (-> (r...) ((x T)...) (res T) eff :pre P :post Q); - : not said.
fn surf_ctr(t: &Tree) -> (Tree, Tree) {
    let pn: Vec<String> = t.at(2).items().iter().map(|x| x.at(0).s().unwrap_or("").to_string()).collect();
    let res = t.at(3).at(0).s().map(|x| x.to_string());
    let (mut pre, mut post) = (s("-"), s("-"));
    let mut j = 5;
    while j + 1 < t.len() {
        if t.at(j).is_kw(":pre") {
            pre = cond_canon(t.at(j + 1), &pn, res.as_deref());
        } else if t.at(j).is_kw(":post") {
            post = cond_canon(t.at(j + 1), &pn, res.as_deref());
        }
        j += 2;
    }
    (pre, post)
}

/// The function type with :pre and :post: inside it is [->, params, ret, effs, (names), pre, post].
fn ctr_fn(names: &[String], params: Vec<Tree>, ret: Tree, effs: Tree, c: (Tree, Tree)) -> Option<Tree> {
    let base = if names.is_empty() { list(vec![s("->"), list(params), ret, effs, list(vec![])]) } else { poly_fn(names, params, ret, effs)? };
    let mut v = base.items().to_vec();
    v.push(c.0);
    v.push(c.1);
    Some(list(v))
}

/// Surface type of an already stored definition -> internal type (no diagnostics).
/// The function type that the definition h is a name for: (deftype n :body (-> ...)).
pub fn alias_of(store: &Store, h: &str) -> Option<Tree> {
    let t = store.objects.get(h)?;
    if t.head() != Some("deftype") {
        return None;
    }
    let f = fields(t);
    let body = &f.get(":body")?.0;
    if body.head() == Some("->") {
        Some(simple_ty(store, body, None, ""))
    } else {
        None
    }
}

fn simple_ty(store: &Store, t: &Tree, selfname: Option<&str>, selfhash: &str) -> Tree {
    let rec = |x: &Tree| simple_ty(store, x, selfname, selfhash);
    match t {
        Tree::Sym(n) => {
            if selfname == Some(&**n) {
                list(vec![rf(selfhash, None)])
            } else {
                t.clone()
            }
        }
        Tree::Ref(r) => alias_of(store, &r.hash).unwrap_or_else(|| list(vec![t.clone()])),
        Tree::List(v) if !v.is_empty() => {
            if is_hole(t) {
                return s("?"); // a hole in the signature of a draft dependency: matches anything
            }
            match t.head().unwrap_or("") {
                "->" if v.len() == 5 => {
                    let names: Vec<String> = t.at(1).items().iter().filter_map(|x| x.s().map(|n| n.to_string())).collect();
                    let es = mkset(t.at(4).items().iter().map(|e| simple_eff(store, e, selfname, selfhash)).collect());
                    poly_fn(&names, t.at(2).items().iter().map(rec).collect(), rec(t.at(3)), es).unwrap_or_else(|| s("?"))
                }
                "->" if v.len() == 7 || v.len() == 9 => {
                    let names: Vec<String> = t.at(1).items().iter().filter_map(|x| x.s().map(|n| n.to_string())).collect();
                    let es = mkset(t.at(4).items().iter().map(|e| simple_eff(store, e, selfname, selfhash)).collect());
                    ctr_fn(&names, t.at(2).items().iter().map(|x| rec(x.at(1))).collect(), rec(t.at(3).at(1)), es, surf_ctr(t)).unwrap_or_else(|| s("?"))
                }
                "->" => list(vec![
                    v[0].clone(),
                    list(t.at(1).items().iter().map(rec).collect()),
                    rec(t.at(2)),
                    mkset(t.at(3).items().iter().map(|e| simple_eff(store, e, selfname, selfhash)).collect()),
                ]),
                "refine" => rec(t.at(1).at(1)),
                "&" | "&!" => list(vec![v[0].clone(), v[1].clone(), rec(t.at(2))]),
                "arr" | "own" => list(vec![v[0].clone(), rec(t.at(1))]),
                h => {
                    let head = if selfname.is_some() && selfname == Some(h) { rf(selfhash, None) } else { v[0].clone() };
                    let mut out = vec![head];
                    out.extend(v[1..].iter().map(rec));
                    list(out)
                }
            }
        }
        _ => t.clone(),
    }
}

fn simple_eff(store: &Store, e: &Tree, selfname: Option<&str>, selfhash: &str) -> Tree {
    if e.head() == Some("err") {
        list(vec![e.at(0).clone(), simple_ty(store, e.at(1), selfname, selfhash)])
    } else {
        e.clone()
    }
}

#[allow(dead_code)]
pub struct Sig {
    pub kind: String,
    pub hash: String,
    pub rgn: Vec<String>,
    pub gen: Vec<(String, String)>,
    pub pnames: Vec<String>,
    pub params: Vec<Tree>,
    pub out: Tree,
    /// declaration order
    pub eff: Vec<Tree>,
    pub dec: bool,
}

fn gen_list(f: &Fields) -> Vec<(String, String)> {
    f.get(":gen").map(|(v, _)| v.items().iter().map(|g| (g.at(0).s().unwrap_or("").to_string(), g.at(1).s().unwrap_or("").to_string())).collect()).unwrap_or_default()
}

impl Sig {
    fn new(store: &Store, h: &str) -> Sig {
        let t = &store.objects[h];
        let f = fields(t);
        let ins = f.get(":in").map(|x| x.0.items().to_vec()).unwrap_or_default();
        Sig {
            kind: t.head().unwrap_or("").to_string(),
            hash: h.to_string(),
            rgn: f.get(":rgn").map(|(v, _)| v.items().iter().map(|r| r.s().unwrap_or("").to_string()).collect()).unwrap_or_default(),
            gen: gen_list(&f),
            pnames: ins.iter().map(|p| p.at(0).s().unwrap_or("").to_string()).collect(),
            params: ins.iter().map(|p| simple_ty(store, p.at(1), None, "")).collect(),
            out: f.get(":out").map(|(v, _)| simple_ty(store, v.at(1), None, "")).unwrap_or_else(|| s("unit")),
            eff: f.get(":eff").map(|(v, _)| v.items().iter().map(|e| simple_eff(store, e, None, "")).collect()).unwrap_or_default(),
            dec: f.has(":dec"),
        }
    }
}

#[allow(dead_code)]
pub struct Decl {
    pub name: String,
    pub hash: String,
    pub gen: Vec<(String, String)>,
    pub univ: Option<String>,
    /// "struct" or "enum"
    pub kind: String,
    /// struct: (field, [type]); enum: (constructor, [types])
    pub items: Vec<(String, Vec<Tree>)>,
}

impl Decl {
    fn new(store: &Store, h: &str) -> Decl {
        let t = &store.objects[h];
        let f = fields(t);
        let name = t.at(1).s().unwrap_or("").to_string();
        let body = f.get(":body").map(|x| x.0.clone()).unwrap_or_else(|| list(vec![]));
        // the region parameters come first, as parameters of the universe rgn: a region named in an application
        let mut gen: Vec<(String, String)> = f.get(":rgn").map(|(v, _)| v.items().iter().map(|r| (r.s().unwrap_or("").to_string(), "rgn".to_string())).collect()).unwrap_or_default();
        gen.extend(gen_list(&f));
        Decl {
            hash: h.to_string(),
            gen,
            univ: f.get(":univ").and_then(|(v, _)| v.s().map(|x| x.to_string())),
            kind: body.head().unwrap_or("").to_string(),
            items: body.tail(1).iter().map(|it| (it.at(0).s().unwrap_or("").to_string(), it.tail(1).iter().map(|x| simple_ty(store, x, Some(&name), h)).collect())).collect(),
            name,
        }
    }
    pub fn gen_names(&self) -> Vec<String> {
        self.gen.iter().map(|g| g.0.clone()).collect()
    }
}

pub fn sig_of(store: &Store, h: &str) -> Rc<Sig> {
    if let Some(x) = store.sigs.borrow().get(h) {
        return x.clone();
    }
    let x = Rc::new(Sig::new(store, h));
    store.sigs.borrow_mut().insert(h.to_string(), x.clone());
    x
}

pub fn decl_of(store: &Store, h: &str) -> Option<Rc<Decl>> {
    if let Some(x) = store.decls.borrow().get(h) {
        return x.clone();
    }
    let x = match store.objects.get(h) {
        Some(t) if t.head() == Some("deftype") => Some(Rc::new(Decl::new(store, h))),
        _ => None,
    };
    store.decls.borrow_mut().insert(h.to_string(), x.clone());
    x
}

#[derive(Clone, PartialEq, Debug)]
pub enum Bind {
    Var(usize),
    /// "param", "arena" or "borrow"
    Rgn(&'static str),
    Ty,
    SelfDef,
}

/// Insertion-ordered immutable environment (rebinding a name keeps its position).
#[derive(Clone, Default)]
pub struct Env(Rc<Vec<(Rc<str>, Bind)>>);

impl Env {
    pub fn get(&self, name: &str) -> Option<&Bind> {
        self.0.iter().find(|x| &*x.0 == name).map(|x| &x.1)
    }
    pub fn with(&self, name: &str, b: Bind) -> Env {
        let mut v = (*self.0).clone();
        match v.iter().position(|x| &*x.0 == name) {
            Some(i) => v[i].1 = b,
            None => v.push((Rc::from(name), b)),
        }
        Env(Rc::new(v))
    }
    pub fn iter(&self) -> impl Iterator<Item = &(Rc<str>, Bind)> {
        self.0.iter()
    }
    fn var_of(&self, t: &Tree) -> Option<usize> {
        match t.s().and_then(|n| self.get(n)) {
            Some(Bind::Var(i)) => Some(*i),
            _ => None,
        }
    }
    fn is_self(&self, t: &Tree) -> bool {
        matches!(t.s().and_then(|n| self.get(n)), Some(Bind::SelfDef))
    }
}

#[derive(Clone, PartialEq, Debug)]
pub enum St {
    Live,
    Moved(Path),
    /// exclusive?
    Locked(bool),
}

impl St {
    fn name(&self) -> &'static str {
        match self {
            St::Live => "live",
            St::Moved(_) => "moved",
            St::Locked(_) => "locked",
        }
    }
    fn moved(&self) -> bool {
        matches!(self, St::Moved(_))
    }
}

pub struct Var {
    pub id: usize,
    pub name: String,
    pub ty: Tree,
    pub univ: String,
    pub path: Path,
    lp: usize,
    tryd: usize,
    ghost: bool,
}

struct Frame {
    mark: usize,
    catches: Vec<Tree>,
}
struct Loop {
    mark: usize,
    types: Vec<Tree>,
    recur: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Target {
    Def(String),
    Ctor(String, Option<String>),
    SelfDef,
    Value,
}

/// What a call site resolved to (for the compiler).
#[derive(Clone, Debug)]
pub struct CallRec {
    pub target: Target,
    pub params: Vec<Tree>,
    pub ret: Tree,
    pub effs: Vec<Tree>,
    pub rgns: Vec<Tree>,
    pub gens: Vec<Tree>,
}

#[derive(Default)]
struct Dg {
    expected: Option<Tree>,
    found: Option<Tree>,
    related: Vec<Path>,
    fixes: Vec<(String, Vec<Tree>)>,
    sev: Option<&'static str>,
    extra: Vec<(&'static str, Tree)>,
}

impl Dg {
    fn new() -> Dg {
        Dg::default()
    }
    fn exp(mut self, t: Tree) -> Dg {
        self.expected = Some(t);
        self
    }
    fn found(mut self, t: Tree) -> Dg {
        self.found = Some(t);
        self
    }
    fn rel(mut self, p: &[usize]) -> Dg {
        self.related.push(p.to_vec());
        self
    }
    fn fix(mut self, effect: &str, ops: Vec<Tree>) -> Dg {
        self.fixes.push((effect.to_string(), ops));
        self
    }
    fn sev(mut self, x: &'static str) -> Dg {
        self.sev = Some(x);
        self
    }
    fn extra(mut self, k: &'static str, t: Tree) -> Dg {
        self.extra.push((k, t));
        self
    }
}

/// Owned result of checking one definition.
pub struct Checked {
    pub status: &'static str,
    pub diags: Vec<Tree>,
    pub types: HashMap<Path, Tree>,
    pub ctxs: HashMap<Path, (Env, Vec<St>)>,
    /// (name, universe, type) by variable id
    pub vars: Vec<(String, String, Tree)>,
    pub calls: HashMap<Path, CallRec>,
    /// a definition used as a value: which one, and with which type arguments
    pub fvals: HashMap<Path, CallRec>,
    pub vartys: HashMap<Path, Tree>,
}

impl Checked {
    pub fn errors(&self) -> Vec<Tree> {
        self.diags.iter().filter(|x| x.at(4).is("error")).cloned().collect()
    }
    pub fn ctx_tree(&self, env: &Env, state: &[St]) -> Tree {
        let mut out = vec![];
        for (name, b) in env.iter() {
            match b {
                Bind::Var(i) => {
                    let v = &self.vars[*i];
                    out.push(list(vec![s(name), v.2.clone(), s(&v.1), s(state.get(*i).map_or("live", |x| x.name()))]));
                }
                Bind::Rgn(_) => out.push(list(vec![s(name), s("region")])),
                Bind::Ty => out.push(list(vec![s(name), s("type")])),
                Bind::SelfDef => {}
            }
        }
        list(out)
    }
}

#[derive(PartialEq)]
enum Cov {
    All,
    Name(String),
    Partial,
}

type Snap = (Vec<St>, bool);
type P<'a> = &'a [usize];

pub struct Checker<'a> {
    store: &'a Store,
    pub root: String,
    pub tree: Tree,
    pub kind: String,
    name: String,
    f: Fields,
    pub diags: Vec<Tree>,
    seen: HashSet<String>,
    pub types: HashMap<Path, Tree>,
    pub ctxs: HashMap<Path, (Env, Vec<St>)>,
    pub vars: Vec<Var>,
    state: Vec<St>,
    dead: bool,
    /// set by `new` while its argument, a constructor of a struct with arrays in it, is checked: the region the arrays must be in
    arr_rgn: Option<Tree>,
    /// set by `place` for a field access that is used where it stands (get, set-at, len, deref, set!, another field)
    dot_in_place: bool,
    /// a field of a unique borrow is being lent to a call (call): it does not use up the borrow it is taken from
    dot_lend: bool,
    frames: Vec<Frame>,
    loops: Vec<Loop>,
    effs: Vec<(Tree, Path)>,
    spec: bool,
    pub holes: usize,
    nrho: usize,
    /// inside a branch of par: the variables used there
    par_used: Option<Vec<(usize, bool)>>,
    tyuniv: HashMap<String, String>,
    self_sig: Option<Rc<Sig>>,
    tvs: Vec<Option<Tree>>,
    pub calls: HashMap<Path, CallRec>,
    pub fvals: HashMap<Path, CallRec>,
    /// binder path -> type of the variable
    pub vartys: HashMap<Path, Tree>,
    /// the definition declares the effect expand: in it at, drop, num, fail, is-word, is-name and is-list are forms
    expand_fn: bool,
}

struct Callee {
    params: Vec<Tree>,
    ret: Tree,
    effs: Vec<Tree>,
    rtvs: Vec<Tree>,
    gens: Vec<Tree>,
    /// the universe each type parameter of a function is declared in (none for a constructor)
    gunivs: Vec<String>,
    target: Target,
}

impl<'a> Checker<'a> {
    pub fn new(store: &'a Store, root: &str, tree: &Tree) -> Checker<'a> {
        Checker {
            store,
            root: root.to_string(),
            tree: tree.clone(),
            kind: tree.head().unwrap_or("").to_string(),
            name: tree.at(1).s().unwrap_or("").to_string(),
            f: fields(tree),
            diags: vec![],
            seen: HashSet::new(),
            types: HashMap::new(),
            ctxs: HashMap::new(),
            vars: vec![],
            state: vec![],
            dead: false,
            arr_rgn: None,
            dot_in_place: false,
            dot_lend: false,
            frames: vec![],
            loops: vec![],
            effs: vec![],
            spec: false,
            holes: 0,
            nrho: 0,
            par_used: None,
            tyuniv: HashMap::new(),
            self_sig: None,
            tvs: vec![],
            calls: HashMap::new(),
            fvals: HashMap::new(),
            vartys: HashMap::new(),
            expand_fn: fields(tree).get(":eff").map_or(false, |(v, _)| v.items().iter().any(|e| e.is("expand"))),
        }
    }

    // ---- type variables ----
    fn fresh(&mut self) -> Tree {
        self.tvs.push(None);
        Tree::Var((self.tvs.len() - 1) as u32)
    }
    fn prune(&self, t: &Tree) -> Tree {
        let mut t = t.clone();
        while let Tree::Var(i) = &t {
            match &self.tvs[*i as usize] {
                Some(x) => t = x.clone(),
                None => break,
            }
        }
        t
    }
    fn is_tv(&self, t: &Tree) -> bool {
        matches!(self.prune(t), Tree::Var(_))
    }
    fn resolve(&self, t: &Tree) -> Tree {
        match self.prune(t) {
            Tree::List(v) => list(v.iter().map(|x| self.resolve(x)).collect()),
            Tree::Set(v) => mkset(v.iter().map(|x| self.resolve(x)).collect()),
            x => x,
        }
    }
    fn mentions(&self, t: &Tree, name: &str) -> bool {
        match self.prune(t) {
            Tree::List(v) | Tree::Set(v) => v.iter().any(|x| self.mentions(x, name)),
            x => x.is(name),
        }
    }
    fn has_tv(&self, t: &Tree) -> bool {
        match self.prune(t) {
            Tree::List(v) | Tree::Set(v) => v.iter().any(|x| self.has_tv(x)),
            x => matches!(x, Tree::Var(_)),
        }
    }
    /// Internal type or effect -> printable tree.
    pub fn untype(&self, t: &Tree) -> Tree {
        match self.prune(t) {
            Tree::Var(_) => s("?"),
            Tree::Set(v) => {
                let mut items: Vec<Tree> = v.iter().map(|x| self.untype(x)).collect();
                items.sort_by_key(|x| show(x, None, false));
                list(items)
            }
            Tree::List(v) => {
                if v.len() == 1 && v[0].rf().is_some() {
                    v[0].clone()
                } else if v.len() == 7 && v[0].is("->") {
                    // a function type with :pre, :post, as it is written
                    let ps: Vec<Tree> = v[1].items().iter().enumerate().map(|(i, x)| list(vec![s(&format!("%p{}", i)), self.untype(x)])).collect();
                    let mut o = vec![v[0].clone(), self.untype(&v[4]), list(ps), list(vec![s("%res"), self.untype(&v[2])]), self.untype(&v[3])];
                    if !v[5].is("-") {
                        o.push(crate::tree::kw(":pre"));
                        o.push(v[5].clone());
                    }
                    if !v[6].is("-") {
                        o.push(crate::tree::kw(":post"));
                        o.push(v[6].clone());
                    }
                    list(o)
                } else if v.len() == 5 && v[0].is("->") {
                    // a function type with region parameters of its own, as it is written
                    list(vec![v[0].clone(), self.untype(&v[4]), self.untype(&v[1]), self.untype(&v[2]), self.untype(&v[3])])
                } else {
                    list(v.iter().map(|x| self.untype(x)).collect())
                }
            }
            x => x,
        }
    }
    /// Spec view of a type: machine integers are int, borrows and boxes are transparent.
    fn sn(&self, t: &Tree) -> Tree {
        let t = self.prune(t);
        match &t {
            Tree::Sym(n) => {
                if is_int_ty(n) {
                    s("int")
                } else {
                    t
                }
            }
            Tree::List(v) if !v.is_empty() => match t.head() {
                Some("&") | Some("&!") => self.sn(&v[2]),
                Some("own") => self.sn(&v[1]),
                Some("->") => t.clone(),
                _ => list(v.iter().map(|x| self.sn(x)).collect()),
            },
            _ => t,
        }
    }
    fn fn_type(&self, params: &[Tree], ret: &Tree, effs: &[Tree]) -> Tree {
        list(vec![s("->"), list(params.to_vec()), ret.clone(), mkset(effs.to_vec())])
    }

    fn inst_sig(&mut self, sig: &Sig, target: Target) -> Callee {
        let rt: Vec<Tree> = sig.rgn.iter().map(|_| self.fresh()).collect();
        let gt: Vec<Tree> = sig.gen.iter().map(|_| self.fresh()).collect();
        let mut m: HashMap<String, Tree> = sig.rgn.iter().cloned().zip(rt.iter().cloned()).collect();
        m.extend(sig.gen.iter().map(|g| g.0.clone()).zip(gt.iter().cloned()));
        Callee {
            params: sig.params.iter().map(|p| subst(p, &m)).collect(),
            ret: subst(&sig.out, &m),
            effs: sig.eff.iter().map(|e| subst(e, &m)).collect(),
            rtvs: rt,
            gens: gt,
            gunivs: sig.gen.iter().map(|g| g.1.clone()).collect(),
            target,
        }
    }
    fn inst_decl(&mut self, d: &Decl) -> (HashMap<String, Tree>, Tree, Vec<Tree>) {
        let tvs: Vec<Tree> = d.gen.iter().map(|_| self.fresh()).collect();
        let m = d.gen_names().into_iter().zip(tvs.iter().cloned()).collect();
        let mut ret = vec![rf(&d.hash, None)];
        ret.extend(tvs.iter().cloned());
        (m, list(ret), tvs)
    }

    // ---- diagnostics ----
    fn at(&self, p: P) -> Tree {
        let mut v = vec![s("@"), rfx(&self.root)];
        v.extend(nice_path(&self.tree, p));
        list(v)
    }

    fn d(&mut self, code: &str, p: P, msg: &str, g: Dg) {
        let mut out = vec![s("diag"), kw(":code"), s(code), kw(":severity"), s(g.sev.unwrap_or("error")), kw(":at"), self.at(p), kw(":msg"), st(msg)];
        if let Some(e) = g.expected {
            out.push(kw(":expected"));
            out.push(e);
        }
        if let Some(e) = g.found {
            out.push(kw(":found"));
            out.push(e);
        }
        if !g.related.is_empty() {
            out.push(kw(":related"));
            out.push(list(g.related.iter().map(|r| self.at(r)).collect()));
        }
        for (k, v) in g.extra {
            out.push(kw(&format!(":{}", k)));
            out.push(v);
        }
        if !g.fixes.is_empty() {
            out.push(kw(":fixes"));
            out.push(list(g.fixes.into_iter().map(|(e, ops)| list(vec![s("fix"), kw(":effect"), st(&e), kw(":ops"), list(ops)])).collect()));
        }
        let out = list(out);
        if self.seen.insert(show(&out, None, true)) {
            self.diags.push(out);
        }
    }

    pub fn errors(&self) -> Vec<Tree> {
        self.diags.iter().filter(|x| x.at(4).is("error")).cloned().collect()
    }

    pub fn status(&self) -> &'static str {
        if self.holes > 0 || !self.errors().is_empty() {
            "draft"
        } else {
            "checked"
        }
    }

    fn mismatch(&mut self, p: P, expected: &Tree, found: &Tree, msg: &str) {
        let e = if matches!(expected, Tree::Str(_)) { expected.clone() } else { self.untype(expected) };
        let f = self.untype(found);
        self.d("E-TYPE-MISMATCH", p, msg, Dg::new().exp(e).found(f));
    }

    fn unbound(&mut self, sy: &Tree, p: P, env: &Env, what: &str) {
        let word = show(sy, None, false);
        let mut pool: Vec<String> = env.iter().map(|x| x.0.to_string()).collect();
        pool.extend(self.store.names.keys().cloned());
        let mut g = Dg::new().found(sy.clone());
        for c in close_matches(&word, &pool, 3) {
            g = g.fix(&format!("use {}", c), vec![list(vec![s("replace"), self.at(p), s(&c)])]);
        }
        self.d("E-NAME-UNBOUND", p, &format!("unknown {} {}", what, word), g);
    }

    pub fn ctx_tree(&self, env: &Env, state: &[St]) -> Tree {
        let mut out = vec![];
        for (name, b) in env.iter() {
            match b {
                Bind::Var(i) => {
                    let v = &self.vars[*i];
                    let stn = state.get(*i).map_or("live", |x| x.name());
                    out.push(list(vec![s(name), self.untype(&v.ty), s(&v.univ), s(stn)]));
                }
                Bind::Rgn(_) => out.push(list(vec![s(name), s("region")])),
                Bind::Ty => out.push(list(vec![s(name), s("type")])),
                Bind::SelfDef => {}
            }
        }
        list(out)
    }

    fn hole(&mut self, e: &Tree, p: P, env: &Env, hint: Option<&Tree>) -> Tree {
        self.holes += 1;
        let t = if e.len() == 2 {
            self.ty(e.at(1), &pj(p, &[1]), env)
        } else {
            match hint {
                Some(h) => h.clone(),
                None => self.fresh(),
            }
        };
        let (exp, ctx) = (self.untype(&t), self.ctx_tree(env, &self.state));
        self.d("I-HOLE", p, "hole", Dg::new().exp(exp).sev("info").extra("ctx", ctx));
        t
    }

    // ---- types ----
    fn decl(&self, h: &str) -> Option<Rc<Decl>> {
        decl_of(self.store, h)
    }

    fn user_type(&mut self, r: &Tree, args: Vec<Tree>, p: P) -> Tree {
        let h = r.rf().map(|x| x.hash.clone()).unwrap_or_default();
        let d = match self.decl(&h) {
            Some(d) => d,
            None => {
                self.d("E-TYPE-NOT-A-TYPE", p, "this definition is not a type", Dg::new().found(r.clone()));
                return self.fresh();
            }
        };
        if args.len() != d.gen.len() {
            self.d("E-TYPE-ARITY", p, "wrong number of type arguments", Dg::new().exp(int(d.gen.len())).found(int(args.len())));
            return self.fresh();
        }
        let mut v = vec![rf(&h, None)];
        v.extend(args);
        list(v)
    }

    fn rg(&mut self, r: &Tree, p: P, env: &Env) -> Tree {
        if r.is("static") {
            return s("static");
        }
        if let Some(Bind::Rgn(_)) = r.s().and_then(|n| env.get(n)) {
            return r.clone();
        }
        let regions = list(env.iter().filter(|x| matches!(x.1, Bind::Rgn(_))).map(|x| s(&x.0)).collect());
        self.d("E-RGN-UNKNOWN", p, &format!("unknown region {}", show(r, None, false)), Dg::new().exp(regions).found(r.clone()));
        r.clone()
    }

    fn ty(&mut self, t: &Tree, p: P, env: &Env) -> Tree {
        let is_deftype = self.kind == "deftype";
        if let Some(n) = t.s() {
            // in code a string is behind a borrow: no value of a bare str can be made (SPEC §3, "Types without values"); (arr str) and (& r str) do not come here
            if n == "str" && !self.spec {
                self.d("E-TYPE-NOT-A-TYPE", p, "str is not a type here: a string is behind a borrow, (& r str)", Dg::new());
                return t.clone();
            }
            if is_prim(n) {
                return t.clone();
            }
            match env.get(n) {
                Some(Bind::Ty) => return t.clone(),
                Some(Bind::SelfDef) if is_deftype => return self.user_type(&rf(&self.root.clone(), None), vec![], p),
                _ => {}
            }
            self.unbound(t, p, env, "type");
            return self.fresh();
        }
        if let Some(r) = t.rf() {
            // a constructor (vr.missing) is a value, not a type
            if let Some(m) = &r.member {
                // named as written, as for any unknown name
                let shown = match self.store.name_of(&r.hash) { Some(n) => sym(&format!("{}.{}", n, m)), None => t.clone() };
                self.unbound(&shown, p, env, "type");
                return self.fresh();
            }
            if let Some(a) = alias_of(self.store, &r.hash) {
                return a;
            }
            return self.user_type(t, vec![], p);
        }
        if is_hole(t) {
            self.holes += 1;
            let ctx = self.ctx_tree(env, &self.state);
            self.d("I-HOLE", p, "type hole", Dg::new().sev("info").extra("ctx", ctx));
            return self.fresh();
        }
        let h = t.at(0).clone();
        match t.head().unwrap_or("") {
            "arr" | "own" => {
                // in code, no value of these can be made: they are no types there (a condition only looks at a type)
                if !self.spec {
                    let inner = t.at(1);
                    if t.head() == Some("own") && inner.head() == Some("arr") {
                        self.d("E-TYPE-NOT-A-TYPE", p, "(own (arr T)) is not a type: an array lives in a region, (& r (arr T))", Dg::new());
                    } else if t.head() == Some("own") && (inner.is("never") || matches!(inner.head(), Some("own") | Some("&") | Some("&!"))) {
                        self.d("E-TYPE-NOT-A-TYPE", p, "(own T) is not a type when T is an own, a borrow or never: own the value itself", Dg::new());
                    } else if t.head() == Some("arr") && inner.is("never") {
                        self.d("E-TYPE-NOT-A-TYPE", p, "(arr never) is not a type: never has no values", Dg::new());
                    }
                }
                // (arr str): a pair {ptr, len} of strings behind borrows, as a field or behind a borrow
                if t.head() == Some("arr") && t.at(1).is("str") {
                    return list(vec![h, t.at(1).clone()]);
                }
                return list(vec![h, self.ty(t.at(1), &pj(p, &[1]), env)]);
            }
            "&" | "&!" => {
                let r = self.rg(t.at(1), &pj(p, &[1]), env);
                if !self.spec && matches!(t.at(2).head(), Some("&") | Some("&!")) {
                    self.d("E-TYPE-NOT-A-TYPE", p, "a borrow of a borrow is not a type: borrow the value itself", Dg::new());
                } else if !self.spec && t.at(2).head() == Some("own") {
                    // borrowing a variable of (own T) gives (& r T): a borrow of an own is never made
                    self.d("E-TYPE-NOT-A-TYPE", p, "a borrow of an own is not a type: borrow the value it holds, (& r T)", Dg::new());
                }
                if t.at(2).is("str") {
                    return list(vec![h, r, t.at(2).clone()]);
                }
                return list(vec![h, r, self.ty(t.at(2), &pj(p, &[2]), env)]);
            }
            "->" => {
                // (-> (r...) (T...) T eff): the function type has region parameters of its own, known inside it only
                let ctr = t.len() == 7 || t.len() == 9;
                let k = if t.len() == 5 || ctr { 1 } else { 0 };
                let names: Vec<String> = if k == 1 { t.at(1).items().iter().filter_map(|x| x.s().map(|n| n.to_string())).collect() } else { vec![] };
                let mut env2 = env.clone();
                for n in &names {
                    env2 = env2.with(n, Bind::Rgn("param"));
                }
                let ps: Vec<Tree> = if ctr {
                    t.at(2).items().iter().enumerate().map(|(i, x)| self.ty(x.at(1), &pj(p, &[2, i, 1]), &env2)).collect()
                } else {
                    t.at(1 + k).items().iter().enumerate().map(|(i, x)| self.ty(x, &pj(p, &[1 + k, i]), &env2)).collect()
                };
                let r = if ctr { self.ty(t.at(3).at(1), &pj(p, &[3, 1]), &env2) } else { self.ty(t.at(2 + k), &pj(p, &[2 + k]), &env2) };
                let es: Vec<Tree> = t.at(3 + k).items().iter().enumerate().map(|(i, x)| self.ef(x, &pj(p, &[3 + k, i]), env)).collect();
                // a type that names itself inside a function type lets a function reach itself through its own
                // argument and call itself, with no measure: only a function type with the effect div may do that
                if is_deftype && !es.iter().any(|e| e.s() == Some("div")) {
                    fn names(t: &Tree, root: &str) -> bool {
                        t.rf().map_or(false, |r| r.hash == root) || t.items().iter().any(|x| names(x, root))
                    }
                    let root = self.root.clone();
                    if ps.iter().any(|x| names(x, &root)) || names(&r, &root) {
                        self.d("E-TERM-FN-TYPE", p, "a type that names itself inside a function type must give that function type the effect div", Dg::new());
                    }
                }
                if k == 1 {
                    let made = if ctr { ctr_fn(&names, ps, r, mkset(es), surf_ctr(t)) } else { poly_fn(&names, ps, r, mkset(es)) };
                    return match made {
                        Some(x) => x,
                        None => {
                            self.d("E-RGN-UNUSED", &pj(p, &[1]), "a region parameter of a function type must be the region of one of its parameters", Dg::new());
                            self.fresh()
                        }
                    };
                }
                return list(vec![h, list(ps), r, mkset(es)]);
            }
            "refine" => {
                let base = self.ty(t.at(1).at(1), &pj(p, &[1, 1]), env);
                let old = std::mem::replace(&mut self.spec, true);
                let (env2, _) = self.declare(t.at(1).at(0), &base, &pj(p, &[1, 0]), env, false);
                self.check(t.at(2), &pj(p, &[2]), &env2, &s("bool"), false);
                self.spec = old;
                return base;
            }
            _ => {}
        }
        // the region parameters of the type are given regions
        let nrgn = match (h.rf(), is_deftype && env.is_self(&h)) {
            (Some(r), _) => self.decl(&r.hash).map_or(0, |d| d.gen.iter().filter(|g| g.1 == "rgn").count()),
            (None, true) => self.f.get(":rgn").map_or(0, |(v, _)| v.len()),
            _ => 0,
        };
        let args: Vec<Tree> = t.items().iter().enumerate().skip(1).map(|(i, x)| if i <= nrgn { self.rg(x, &pj(p, &[i]), env) } else { self.ty(x, &pj(p, &[i]), env) }).collect();
        if h.rf().is_some() {
            return self.user_type(&h, args, p);
        }
        if is_deftype && env.is_self(&h) {
            return self.user_type(&rf(&self.root.clone(), None), args, p);
        }
        self.unbound(&h, &pj(p, &[0]), env, "type");
        self.fresh()
    }

    fn ef(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        if !e.is_list() {
            if !e.s().map_or(false, |n| EFF_ATOMS.contains(&n)) {
                let mut names: Vec<&str> = EFF_ATOMS.to_vec();
                names.sort();
                let exp = list(names.iter().map(|x| s(x)).collect());
                self.d("E-EFF-UNKNOWN", p, &format!("unknown effect label {}", show(e, None, false)), Dg::new().exp(exp).found(e.clone()));
            }
            return e.clone();
        }
        if e.head() == Some("err") {
            return list(vec![e.at(0).clone(), self.ty(e.at(1), &pj(p, &[1]), env)]);
        }
        list(vec![e.at(0).clone(), self.rg(e.at(1), &pj(p, &[1]), env)])
    }

    pub fn univ(&self, t: &Tree) -> String {
        self.univ_in(t, &mut vec![])
    }

    fn univ_in(&self, t: &Tree, seen: &mut Vec<String>) -> String {
        let t = self.prune(t);
        match &t {
            Tree::Sym(n) => self.tyuniv.get(&**n).cloned().unwrap_or_else(|| "val".to_string()),
            Tree::List(v) if !v.is_empty() => {
                if let Some(r) = v[0].rf() {
                    let d = match self.decl(&r.hash) {
                        Some(d) => d,
                        None => return "val".to_string(),
                    };
                    if let Some(u) = &d.univ {
                        return u.clone();
                    }
                    if seen.contains(&r.hash) {
                        return "val".to_string();
                    }
                    let m: HashMap<String, Tree> = d.gen_names().into_iter().zip(v[1..].iter().cloned()).collect();
                    let mut u = "val".to_string();
                    seen.push(r.hash.clone());
                    for (_, tys) in &d.items {
                        for ft in tys {
                            // a struct with an array in it cannot be copied or dropped: it stays behind its reference
                            let x = if d.kind == "struct" && ft.head() == Some("arr") { "lin".to_string() } else { self.univ_in(&subst(ft, &m), seen) };
                            if ord(&x) > ord(&u) {
                                u = x;
                            }
                        }
                    }
                    seen.pop();
                    return u;
                }
                match t.head() {
                    Some("&!") => "aff".to_string(),
                    Some("own") => "lin".to_string(),
                    Some("arr") => self.univ_in(&v[1], seen),
                    _ => "val".to_string(),
                }
            }
            _ => "val".to_string(),
        }
    }

    /// Whether a value of type t holds a value of the type root in itself, not behind own, a borrow, an array or a
    /// function: through the fields and the constructors of the types it holds, their type parameters given.
    fn holds(&self, t: &Tree, root: &str, seen: &mut Vec<String>) -> bool {
        let t = self.prune(t);
        let v = match &t {
            Tree::List(v) if !v.is_empty() => v.clone(),
            _ => return false,
        };
        let h = match v[0].rf() {
            Some(r) => r.hash.clone(),
            None => return false,
        };
        if h == root {
            return true;
        }
        // the same type with the same arguments is not looked into twice; the types defined before root hold
        // themselves nowhere (each was checked so), so this ends
        let key = show(&t, None, false);
        if seen.contains(&key) {
            return false;
        }
        let d = match self.decl(&h) {
            Some(d) => d,
            None => return false,
        };
        let m: HashMap<String, Tree> = d.gen_names().into_iter().zip(v[1..].iter().cloned()).collect();
        seen.push(key);
        let mut found = false;
        for (_, tys) in &d.items {
            for ft in tys {
                if self.holds(&subst(ft, &m), root, seen) {
                    found = true;
                }
            }
        }
        seen.pop();
        found
    }

    fn unify(&mut self, a: &Tree, b: &Tree) -> bool {
        let (a, b) = (self.prune(a), self.prune(b));
        match (&a, &b) {
            (Tree::Var(x), Tree::Var(y)) if x == y => return true,
            (Tree::Var(x), _) => {
                self.tvs[*x as usize] = Some(b.clone());
                return true;
            }
            (_, Tree::Var(y)) => {
                self.tvs[*y as usize] = Some(a.clone());
                return true;
            }
            _ => {}
        }
        if a.is("never") || b.is("never") || a.is("?") || b.is("?") {
            return true;
        }
        match (&a, &b) {
            (Tree::List(x), Tree::List(y)) => x.len() == y.len() && x.iter().zip(y.iter()).all(|(p, q)| self.unify(p, q)),
            (Tree::Set(_), Tree::Set(_)) => self.resolve(&a) == self.resolve(&b),
            _ => a == b,
        }
    }

    fn same(&self, a: &Tree, b: &Tree) -> bool {
        self.resolve(a) == self.resolve(b)
    }

    // ---- state ----
    fn declare(&mut self, name: &Tree, t: &Tree, p: P, env: &Env, ghost: bool) -> (Env, usize) {
        let id = self.vars.len();
        let n = name.s().unwrap_or("").to_string();
        self.vars.push(Var {
            id,
            name: n.clone(),
            ty: t.clone(),
            univ: self.univ(t),
            path: p.to_vec(),
            lp: self.loops.len(),
            tryd: self.frames.len(),
            ghost: ghost || self.spec,
        });
        self.state.push(St::Live);
        self.vartys.insert(p.to_vec(), t.clone());
        (env.with(&n, Bind::Var(id)), id)
    }

    fn snap(&self) -> Snap {
        (self.state.clone(), self.dead)
    }
    fn restore(&mut self, sn: &Snap) {
        // variables declared after the snapshot stay known (live) so that ids keep indexing the state
        let mut st = sn.0.clone();
        while st.len() < self.vars.len() {
            st.push(St::Live);
        }
        self.state = st;
        self.dead = sn.1;
    }

    fn merge(&mut self, pre: &Snap, outs: Vec<Snap>, p: P) {
        let alive: Vec<&Snap> = outs.iter().filter(|x| !x.1).collect();
        if alive.is_empty() {
            let first = outs[0].clone();
            self.restore(&first);
            self.dead = true;
            return;
        }
        let mut base = alive[0].0.clone();
        let mut msgs = vec![];
        for sn in &alive[1..] {
            for vid in 0..pre.0.len() {
                let (a, b) = (base[vid].moved(), sn.0[vid].moved());
                if a != b {
                    // a unique borrow may be given up on one path and lent or left on another: after the branches it is gone
                    let vt = self.vars[vid].ty.clone();
                    if self.prune(&vt).head() != Some("&!") {
                        msgs.push(vid);
                    }
                    if b {
                        base[vid] = sn.0[vid].clone();
                    }
                }
            }
        }
        for vid in msgs {
            let (name, path) = (self.vars[vid].name.clone(), self.vars[vid].path.clone());
            self.d("E-LIN-BRANCH", p, &format!("{} is consumed on some paths but not on others", name),
                   Dg::new().exp(list(vec![s("consumed-on-every-path"), s(&name)])).rel(&path));
        }
        self.restore(&(base, false));
    }

    fn close(&mut self, ids: &[usize]) {
        if self.dead {
            return;
        }
        for &vid in ids {
            let v = &self.vars[vid];
            if v.univ == "lin" && !v.ghost && !self.state[vid].moved() {
                let (name, path) = (v.name.clone(), v.path.clone());
                self.d("E-LIN-UNUSED", &path, &format!("linear value {} is never consumed", name),
                       Dg::new().exp(list(vec![s("consumed-once"), s(&name)])).found(list(vec![s("uses"), int(0)])));
            }
        }
    }

    fn use_var(&mut self, vid: usize, p: P, place: bool) -> Tree {
        let (name, ty, univ, lp, tryd, vpath) = {
            let v = &self.vars[vid];
            (v.name.clone(), v.ty.clone(), v.univ.clone(), v.lp, v.tryd, v.path.clone())
        };
        if self.spec {
            return self.sn(&ty);
        }
        if let Some(u) = self.par_used.as_mut() {
            u.push((vid, true));
        }
        match self.state[vid].clone() {
            St::Moved(at) => {
                self.d("E-LIN-REUSE", p, &format!("{} was already consumed", name),
                       Dg::new().exp(list(vec![s("consumed-once"), s(&name)])).rel(&at));
                return ty;
            }
            St::Locked(excl) => {
                if !(place && !excl) {
                    self.d("E-LIN-BORROWED", p, &format!("{} is borrowed here and cannot be used", name), Dg::new());
                }
                return ty;
            }
            St::Live => {}
        }
        if place || univ == "val" {
            return ty;
        }
        if lp < self.loops.len() {
            self.d("E-LIN-LOOP", p, &format!("{} is declared outside the loop and cannot be consumed inside it", name), Dg::new().rel(&vpath));
            return ty;
        }
        if tryd < self.frames.len() {
            self.d("E-LIN-TRY-MOVE", p, &format!("{} is declared outside the try and may only be borrowed inside it", name), Dg::new().rel(&vpath));
            return ty;
        }
        self.state[vid] = St::Moved(p.to_vec());
        ty
    }

    fn eff(&mut self, e: Tree, p: P) {
        self.effs.push((e, p.to_vec()));
    }

    fn live_linear(&self, env: &Env, mark: usize) -> Vec<usize> {
        env.iter().filter_map(|x| match x.1 {
            Bind::Var(i) => Some(i),
            _ => None,
        }).filter(|&i| {
            let v = &self.vars[i];
            v.id >= mark && v.univ == "lin" && !v.ghost && !self.state[i].moved()
        }).collect()
    }

    /// An error of type E may leave from node p: no live linear value may be crossed.
    fn escape(&mut self, e: &Tree, p: P, env: &Env) {
        let mut mark = 0;
        for fr in self.frames.iter().rev() {
            if fr.catches.iter().any(|c| self.same(e, c)) {
                mark = fr.mark;
                break;
            }
        }
        for vid in self.live_linear(env, mark) {
            let (name, path) = (self.vars[vid].name.clone(), self.vars[vid].path.clone());
            let et = self.untype(e);
            let tmpl = list(vec![s("try"), s("_"), list(vec![s("catch"), list(vec![s("e"), et.clone()]),
                list(vec![s("do"), list(vec![s("hole")]), list(vec![s("raise"), s("e")])])])]);
            let at = self.at(p);
            self.d("E-LIN-ESCAPE", p, &format!("an error raised here would leak the live linear value {}", name),
                   Dg::new().exp(list(vec![s("consumed-before"), s(&name)])).found(list(vec![s("err"), et])).rel(&path)
                       .fix("catch, clean up, re-raise", vec![list(vec![s("wrap"), at, tmpl])]));
        }
    }

    // ---- expressions ----
    fn check(&mut self, e: &Tree, p: P, env: &Env, exp: &Tree, tail: bool) -> Tree {
        let t = self.infer(e, p, env, Some(exp), tail);
        if !self.unify(&t, exp) {
            self.mismatch(p, exp, &t, "type mismatch");
        }
        t
    }

    fn infer(&mut self, e: &Tree, p: P, env: &Env, hint: Option<&Tree>, tail: bool) -> Tree {
        let t = self.infer0(e, p, env, hint, tail);
        self.types.insert(p.to_vec(), t.clone());
        self.ctxs.insert(p.to_vec(), (env.clone(), self.state.clone()));
        t
    }

    fn infer0(&mut self, e: &Tree, p: P, env: &Env, hint: Option<&Tree>, tail: bool) -> Tree {
        match e {
            Tree::Int(i) => return self.lit_int(*i, p, hint),
            Tree::Float(_) => {
                if let Some(h) = hint.map(|h| self.prune(h)) {
                    if h.s().map_or(false, is_float_ty) {
                        return h;
                    }
                }
                let fx = list(vec![s("wrap"), self.at(p), list(vec![s("the"), s("f64"), s("_")])]);
                self.d("E-TYPE-LITERAL", p, "float literal needs a type annotation", Dg::new().fix("annotate", vec![fx]));
                return self.fresh();
            }
            Tree::Str(_) => {
                let t = list(vec![s("&"), s("static"), s("str")]);
                return if self.spec { self.sn(&t) } else { t };
            }
            Tree::Sym(_) => return self.symbol(e, p, env, hint),
            Tree::Ref(_) => return self.refval(e, p, hint),
            Tree::List(v) if v.is_empty() => return s("unit"),
            Tree::List(_) => {}
            _ => return self.fresh(),
        }
        if let Some(h) = e.head() {
            if h == "hole" {
                return self.hole(e, p, env, hint);
            }
            if h == "quasi" {
                return self.f_quasi(e, p, env);
            }
            if h == "quote" && e.len() == 2 {
                // (quote T): the tree T as written, made at expansion
                self.eff(s("expand"), p);
                return s("tree");
            }
            if TREE_WORDS.contains(&h) && self.expand_fn && !matches!(env.get(h), Some(Bind::Var(_))) {
                return self.f_tree(h, e, p, env);
            }
            if form_spec(h).is_some() || matches!(h, "match" | "loop" | "region" | "device" | "try") {
                if self.spec && CODE_ONLY.contains(&h) {
                    self.d("E-TYPE-CODE-IN-SPEC", p, &format!("{} is not allowed in specifications and proofs", h), Dg::new());
                    return self.fresh();
                }
                return self.form(h, e, p, env, hint, tail);
            }
            if op_arity(h).is_some() {
                return self.op(e, p, env, hint);
            }
        }
        self.call(e, p, env, hint, None, 0)
    }

    fn form(&mut self, h: &str, e: &Tree, p: P, env: &Env, hint: Option<&Tree>, tail: bool) -> Tree {
        match h {
            "let" => self.f_let(e, p, env, hint, tail),
            "do" => self.f_do(e, p, env, hint, tail),
            "if" => self.f_if(e, p, env, hint, tail),
            "the" => self.f_the(e, p, env, tail),
            "cast" | "cast%" => self.f_cast(e, p, env),
            "loop" => self.f_loop(e, p, env, hint),
            "recur" => self.f_recur(e, p, env, tail),
            "region" => self.f_region(e, p, env, hint),
            "device" => self.f_device(e, p, env, hint),
            "new" => self.f_new(e, p, env),
            "new-arr" => self.f_new_arr(e, p, env),
            "arr-of" => self.f_arr_of(e, p, env),
            "map-file" => self.f_map_file(e, p, env),
            "set-at" => self.f_set_at(e, p, env),
            "box" => self.f_box(e, p, env),
            "unbox" => self.f_unbox(e, p, env),
            "borrow" | "borrow!" => self.f_borrow(e, p, env, hint, tail),
            "slice" | "slice-as" => self.f_slice(e, p, env, hint),
            "deref" => self.f_deref(e, p, env),
            "set!" => self.f_set(e, p, env),
            "grow!" => self.f_grow(e, p, env),
            "." => self.f_dot(e, p, env),
            "get" => self.f_get(e, p, env),
            "len" => self.f_len(e, p, env),
            "dot" => self.f_dot_prod(e, p, env),
            "par" => self.f_par(e, p, env),
            "raise" => self.f_raise(e, p, env),
            "try" => self.f_try(e, p, env, hint),
            "match" => self.f_match(e, p, env, hint, tail),
            "assert" | "admit" => self.f_assert(e, p, env),
            "unfold" => self.f_unfold(e, p, env),
            "use" => self.f_use(e, p, env),
            "intro" => self.f_intro(e, p, env),
            "forall" | "exists" => self.f_quant(e, p, env),
            "obtain" => self.f_obtain(e, p, env, hint, tail),
            "inst" | "witness" => self.f_inst(e, p, env),
            "rgn" => self.f_rgn(e, p, env),
            _ => self.fresh(),
        }
    }

    fn lit_int(&mut self, e: i128, p: P, hint: Option<&Tree>) -> Tree {
        if self.spec {
            return s("int");
        }
        let h = hint.map(|h| self.prune(h));
        if let Some(n) = h.as_ref().and_then(|h| h.s()) {
            if let Some((lo, hi)) = int_range(n) {
                if !(lo <= e && e <= hi) {
                    self.d("E-TYPE-LITERAL-RANGE", p, "literal does not fit the type", Dg::new().exp(s(n)).found(Tree::Int(e)));
                }
                return s(n);
            }
            if n == "int" {
                return s("int");
            }
        }
        match h {
            None | Some(Tree::Var(_)) => {
                let fx = list(vec![s("wrap"), self.at(p), list(vec![s("the"), list(vec![s("hole")]), s("_")])]);
                self.d("E-TYPE-LITERAL", p, "integer literal needs a type annotation", Dg::new().fix("annotate", vec![fx]));
                self.fresh()
            }
            Some(h) => {
                self.mismatch(p, &h, &s("integer-literal"), "type mismatch");
                h
            }
        }
    }

    fn symbol(&mut self, e: &Tree, p: P, env: &Env, hint: Option<&Tree>) -> Tree {
        let n = e.s().unwrap_or("");
        if n == "true" || n == "false" {
            return s("bool");
        }
        match env.get(n).cloned() {
            None => {
                self.unbound(e, p, env, "name");
                self.fresh()
            }
            Some(Bind::Var(i)) => self.use_var(i, p, false),
            Some(Bind::SelfDef) if self.self_sig.is_some() && (self.kind == "defn" || self.kind == "extern") => {
                let sig = self.self_sig.clone().unwrap();
                let c = self.inst_sig(&sig, Target::SelfDef);
                // the definition as a value of its own body: whoever gets the value may call it again, and no
                // measure is checked through a value, so this may never end
                self.eff(s("div"), p);
                self.fvals.insert(p.to_vec(), CallRec { target: Target::SelfDef, params: c.params.clone(), ret: c.ret.clone(), effs: c.effs.clone(), rgns: c.rtvs.clone(), gens: c.gens.clone() });
                let root = self.root.clone();
                self.fn_pre(&root, p);
                let ft = self.fn_type(&c.params, &c.ret, &c.effs);
                self.fn_as(ft, hint, None)
            }
            _ => {
                self.d("E-TYPE-NOT-A-VALUE", p, &format!("{} is not a value", n), Dg::new());
                self.fresh()
            }
        }
    }

    fn obj_kind(&self, h: &str) -> Option<String> {
        self.store.objects.get(h).map(|o| o.head().unwrap_or("").to_string())
    }

    /// A definition used as a value, of type ft with its regions new: if the place asks for a function type with
    /// region parameters of its own, the definition fits when its regions can be those (they are names that stand
    /// for nothing else, so each must be met by a region of the definition, and two of them never by the same one).
    /// If the type says :pre or :post (def: the definition, None for the one being checked), each it says must be
    /// that of the definition, up to the names of the parameters.
    fn fn_as(&mut self, ft: Tree, hint: Option<&Tree>, def: Option<&str>) -> Tree {
        if let Some(h) = hint.map(|h| self.prune(h)) {
            if h.head() == Some("->") && (h.len() == 5 || h.len() == 7) {
                let body = list(vec![h.at(0).clone(), h.at(1).clone(), h.at(2).clone(), h.at(3).clone()]);
                let same = h.len() == 5 || {
                    let (pre, post) = self.def_ctr(def);
                    (h.at(5).is("-") || *h.at(5) == pre) && (h.at(6).is("-") || *h.at(6) == post)
                };
                if same && self.unify(&ft, &body) {
                    return h;
                }
            }
        }
        ft
    }

    /// :pre and :post of a definition as a function type says them.
    fn def_ctr(&self, def: Option<&str>) -> (Tree, Tree) {
        let get = |k: &str| -> Option<Tree> {
            match def {
                Some(h) => self.store.objects.get(h).and_then(|t| fields(t).get(k).map(|x| x.0.clone())),
                None => self.f.get(k).map(|x| x.0.clone()),
            }
        };
        let pn: Vec<String> = match def {
            Some(h) => sig_of(self.store, h).pnames.clone(),
            None => self.self_sig.as_ref().map(|x| x.pnames.clone()).unwrap_or_default(),
        };
        let res = get(":out").and_then(|o| o.at(0).s().map(|x| x.to_string()));
        let c = |k: &str| get(k).map(|e| cond_canon(&e, &pn, res.as_deref())).unwrap_or_else(|| s("-"));
        (c(":pre"), c(":post"))
    }

    /// The definition h is used as a value: its :pre is not proved where the value is called but computed there,
    /// so it must be one that can be computed.
    fn fn_pre(&mut self, h: &str, p: P) {
        let Some(t) = self.store.objects.get(h) else { return };
        if let Some((pre, _)) = fields(t).get(":pre") {
            let sig = sig_of(self.store, h);
            if crate::compile::pre_plan(self.store, &sig.pnames, &sig.params, pre).is_none() {
                self.d("E-FN-PRE", p, "a function used as a value must have a :pre that can be computed when the program runs: comparisons of numbers, unsigned parameters, (len a) and (deref (. p f))", Dg::new());
            }
        }
    }

    fn refval(&mut self, e: &Tree, p: P, hint: Option<&Tree>) -> Tree {
        let r = e.rf().unwrap();
        let k = match self.obj_kind(&r.hash) {
            Some(k) => k,
            None => {
                self.d("E-STORE-UNKNOWN", p, "no such definition", Dg::new().found(e.clone()));
                return self.fresh();
            }
        };
        if k == "deftype" && r.member.is_some() {
            let (params, ret, gens) = match self.ctor(e, p) {
                Some(c) => c,
                None => return self.fresh(),
            };
            if params.is_empty() {
                if let Some(h) = hint {
                    self.unify(&ret, h);
                }
                self.calls.insert(p.to_vec(), CallRec { target: Target::Ctor(r.hash.clone(), r.member.clone()), params: vec![], ret: ret.clone(), effs: vec![], rgns: vec![], gens });
                return if self.spec { self.sn(&ret) } else { ret };
            }
            return self.fn_type(&params, &ret, &[]);
        }
        if (k == "defn" || k == "extern") && !self.spec {
            // f.x names nothing: only a type has members, as for the head of a call
            if r.member.is_some() {
                self.d("E-NAME-UNBOUND", p, "only types have members", Dg::new().found(e.clone()));
                return self.fresh();
            }
            let sig = sig_of(self.store, &r.hash);
            let c = self.inst_sig(&sig, Target::Def(r.hash.clone()));
            self.fvals.insert(p.to_vec(), CallRec { target: Target::Def(r.hash.clone()), params: c.params.clone(), ret: c.ret.clone(), effs: c.effs.clone(), rgns: c.rtvs.clone(), gens: c.gens.clone() });
            self.fn_pre(&r.hash, p);
            let ft = self.fn_type(&c.params, &c.ret, &c.effs);
            return self.fn_as(ft, hint, Some(&r.hash));
        }
        self.d("E-TYPE-NOT-A-VALUE", p, &format!("a {} cannot be used as a value here", k), Dg::new().found(e.clone()));
        self.fresh()
    }

    /// -> (parameter types, result type, type arguments)
    fn ctor(&mut self, e: &Tree, p: P) -> Option<(Vec<Tree>, Tree, Vec<Tree>)> {
        let r = e.rf().unwrap();
        let d = self.decl(&r.hash)?;
        let (m, ret, tvs) = self.inst_decl(&d);
        let member = match &r.member {
            None => {
                if d.kind != "struct" {
                    let exp = list(d.items.iter().map(|x| s(&x.0)).collect());
                    self.d("E-TYPE-NOT-CALLABLE", p, "an enum needs a constructor: type.ctor", Dg::new().exp(exp));
                    return None;
                }
                // a field that is an array is given as a unique borrow of an array in the region of the struct itself;
                // such a struct is never a value: it is made by (new r (T ...)) and lives behind the reference
                let rg = self.arr_rgn.take();
                let mut params: Vec<Tree> = vec![];
                for x in &d.items {
                    let ft = subst(&x.1[0], &m);
                    if ft.head() == Some("arr") {
                        match &rg {
                            Some(r) => params.push(list(vec![s("&!"), r.clone(), ft])),
                            None => {
                                self.d("E-TYPE-UNSIZED", p, "a struct with an array in it is made in a region: (new r (T ...))", Dg::new());
                                params.push(self.fresh());
                            }
                        }
                    } else {
                        params.push(ft);
                    }
                }
                return Some((params, ret, tvs));
            }
            Some(m) => m.clone(),
        };
        if d.kind == "enum" {
            if let Some((_, ts)) = d.items.iter().find(|x| x.0 == member) {
                return Some((ts.iter().map(|x| subst(x, &m)).collect(), ret, tvs));
            }
        }
        let names: Vec<String> = if d.kind == "enum" { d.items.iter().map(|x| x.0.clone()).collect() } else { vec![] };
        let mut g = Dg::new().exp(list(names.iter().map(|n| s(n)).collect())).found(s(&member));
        for c in close_matches(&member, &names, 2) {
            g = g.fix(&format!("use {}", c), vec![list(vec![s("replace"), self.at(p), rf(&r.hash, Some(&c))])]);
        }
        self.d("E-NAME-UNBOUND", p, &format!("type has no constructor {}", member), g);
        None
    }

    fn callee(&mut self, h: &Tree, p: P, env: &Env) -> Option<Callee> {
        if h.head() == Some("rgn") {
            let c = self.callee(h.at(1), &pj(p, &[1]), env);
            if let Some(c) = &c {
                let rs = h.tail(2);
                if rs.len() != c.rtvs.len() {
                    self.d("E-RGN-ARITY", p, "wrong number of region arguments", Dg::new().exp(int(c.rtvs.len())).found(int(rs.len())));
                } else {
                    for (i, (r, tv)) in rs.iter().zip(c.rtvs.iter()).enumerate() {
                        if !r.is("_") {
                            let x = self.rg(r, &pj(p, &[2 + i]), env);
                            if let Tree::Var(id) = tv {
                                self.tvs[*id as usize] = Some(x);
                            }
                        }
                    }
                }
            }
            return c;
        }
        if let Some(r) = h.rf() {
            let k = match self.obj_kind(&r.hash) {
                Some(k) => k,
                None => {
                    self.d("E-STORE-UNKNOWN", p, "no such definition", Dg::new().found(h.clone()));
                    return None;
                }
            };
            if k == "deftype" {
                let (params, ret, gens) = self.ctor(h, p)?;
                return Some(Callee { params, ret, effs: vec![], rtvs: vec![], gens, gunivs: vec![], target: Target::Ctor(r.hash.clone(), r.member.clone()) });
            }
            if r.member.is_some() {
                self.d("E-NAME-UNBOUND", p, "only types have members", Dg::new().found(h.clone()));
                return None;
            }
            let sig = sig_of(self.store, &r.hash);
            return self.fn_callee(&k, &sig, p, Target::Def(r.hash.clone()));
        }
        if env.is_self(h) {
            let sig = match self.self_sig.clone() {
                Some(x) => x,
                None => {
                    self.d("E-TYPE-NOT-CALLABLE", p, "a type cannot be called inside its own definition", Dg::new());
                    return None;
                }
            };
            if !sig.dec {
                if self.kind == "defn" {
                    self.eff(s("div"), p);
                } else {
                    let fx = list(vec![s("set-field"), self.at(&[]), kw(":dec"), list(vec![list(vec![s("hole")])])]);
                    self.d("E-TERM-NO-DEC", p, &format!("recursion in a {} needs a :dec measure", self.kind), Dg::new().fix("add a measure", vec![fx]));
                }
            }
            let kind = self.kind.clone();
            return self.fn_callee(&kind, &sig, p, Target::SelfDef);
        }
        let t0 = self.infer(h, p, env, None, false);
        let t = self.prune(&t0);
        if t.head() == Some("->") {
            // region parameters of the function type itself: new for every call, as those of a definition
            let t = if t.len() >= 5 {
                let mut m: HashMap<String, Tree> = HashMap::new();
                for n in t.at(4).items() {
                    if let Some(n) = n.s() {
                        let v = self.fresh();
                        m.insert(n.to_string(), v);
                    }
                }
                list(vec![t.at(0).clone(), rgn_subst(t.at(1), &m), rgn_subst(t.at(2), &m), t.at(3).clone()])
            } else {
                t
            };
            let mut effs: Vec<Tree> = t.at(3).items().to_vec();
            effs.sort_by_key(|x| show(&self.untype(x), None, false));
            return Some(Callee { params: t.at(1).items().to_vec(), ret: t.at(2).clone(), effs, rtvs: vec![], gens: vec![], gunivs: vec![], target: Target::Value });
        }
        if !matches!(t, Tree::Var(_)) {
            let f = self.untype(&t);
            self.d("E-TYPE-NOT-CALLABLE", p, "not a function", Dg::new().found(f));
        }
        None
    }

    fn fn_callee(&mut self, kind: &str, sig: &Sig, p: P, target: Target) -> Option<Callee> {
        if kind == "deflemma" {
            self.d("E-PROOF-USE", p, "a lemma is applied with (use lemma args...)", Dg::new());
            return None;
        }
        if kind == "defspec" && !self.spec {
            self.d("E-TYPE-SPEC-IN-CODE", p, "a defspec function exists only in specifications and proofs", Dg::new());
            return None;
        }
        if (kind == "defn" || kind == "extern") && self.spec {
            self.d("E-TYPE-CODE-IN-SPEC", p, "executable functions cannot be called in specifications; use a defspec", Dg::new());
            return None;
        }
        Some(self.inst_sig(sig, target))
    }

    fn call(&mut self, e: &Tree, p: P, env: &Env, hint: Option<&Tree>, sig: Option<Callee>, off: usize) -> Tree {
        let proof = sig.is_some();
        let c = match sig {
            Some(c) => Some(c),
            None => self.callee(e.at(off), &pj(p, &[off]), env),
        };
        let args: Vec<(usize, Tree)> = e.items().iter().cloned().enumerate().skip(1 + off).collect();
        let c = match c {
            Some(c) => c,
            None => {
                self.loose(&args, p, env);
                return self.fresh();
            }
        };
        let (mut params, mut ret) = (c.params.clone(), c.ret.clone());
        if self.spec {
            params = params.iter().map(|x| self.sn(x)).collect();
            ret = self.sn(&ret);
        }
        if params.len() != args.len() {
            self.d("E-TYPE-ARITY", p, "wrong number of arguments", Dg::new().exp(int(params.len())).found(int(args.len())));
            self.loose(&args, p, env);
            return ret;
        }
        if let Some(h) = hint {
            if self.has_tv(&ret) && !self.has_tv(h) {
                self.unify(&ret, h);
            }
        }
        // a variable that is a unique borrow, given where a borrow is asked for, is lent for the call: it is not consumed
        // (as if the call were inside (borrow! v q ...), or (borrow v q ...) where a shared borrow is asked for); it is
        // checked after the other arguments, which may use it
        let mut lent: Vec<(usize, usize, bool)> = vec![];
        for ((i, a), pt) in args.iter().zip(params.iter()) {
            if !self.spec {
                let ph = self.prune(pt).head().map(|x| x.to_string());
                let shared = ph.as_deref() == Some("&");
                if let Some(vid) = env.var_of(a) {
                    let vt = self.vars[vid].ty.clone();
                    let vtp = self.prune(&vt);
                    if vtp.head() == Some("&!") && (shared || ph.as_deref() == Some("&!")) {
                        // its type now, in its place (it may tell the type parameters the other arguments need)
                        let ap = pj(p, &[*i]);
                        let lt = if shared { list(vec![s("&"), vtp.at(1).clone(), vtp.at(2).clone()]) } else { vt.clone() };
                        if !self.unify(&lt, pt) {
                            self.mismatch(&ap, pt, &lt, "type mismatch");
                        }
                        lent.push((*i, vid, shared));
                        continue;
                    }
                }
                // a field (of a field ...) of such a variable is lent the same way: the variable is
                let mut root = a;
                while root.head() == Some(".") {
                    root = root.at(1);
                }
                if a.head() == Some(".") {
                    if let Some(vid) = env.var_of(root) {
                        let vt = self.vars[vid].ty.clone();
                        if self.prune(&vt).head() == Some("&!") && (shared || ph.as_deref() == Some("&!")) {
                            let ap = pj(p, &[*i]);
                            self.dot_lend = true;
                            if shared {
                                let t = self.infer(a, &ap, env, None, false);
                                let t = self.prune(&t);
                                let lt = if t.head() == Some("&!") { list(vec![s("&"), t.at(1).clone(), t.at(2).clone()]) } else { t };
                                if !self.unify(&lt, pt) {
                                    self.mismatch(&ap, pt, &lt, "type mismatch");
                                }
                            } else {
                                self.check(a, &ap, env, pt, false);
                            }
                            self.dot_lend = false;
                            lent.push((*i, vid, shared));
                            continue;
                        }
                    }
                }
            }
            self.check(a, &pj(p, &[*i]), env, pt, false);
        }
        for (k, &(i, vid, sh)) in lent.iter().enumerate() {
            if let Some(u) = self.par_used.as_mut() {
                u.push((vid, !sh));
            }
            let ap = pj(p, &[i]);
            let (name, t) = (self.vars[vid].name.clone(), self.vars[vid].ty.clone());
            // lent shared more than once is fine; lent uniquely, only once
            if lent[..k].iter().any(|x| x.1 == vid && !(sh && x.2)) {
                self.d("E-LIN-BORROWED", &ap, &format!("{} is lent twice in one call", name), Dg::new());
                continue;
            }
            match self.state[vid].clone() {
                St::Moved(at) => {
                    self.d("E-LIN-REUSE", &ap, &format!("{} was already consumed", name),
                           Dg::new().exp(list(vec![s("consumed-once"), s(&name)])).rel(&at));
                    continue;
                }
                St::Locked(_) => {
                    self.d("E-LIN-BORROWED", &ap, &format!("{} is borrowed here and cannot be used", name), Dg::new());
                    continue;
                }
                St::Live => {}
            }
            self.types.insert(ap.clone(), t.clone());
            self.ctxs.insert(ap.clone(), (env.clone(), self.state.clone()));
        }
        // a type parameter stands only for types of its universe: the body was checked for those
        if !self.spec {
            for (tv, u) in c.gens.iter().zip(c.gunivs.iter()) {
                if self.is_tv(tv) {
                    continue;
                }
                let t = self.resolve(tv);
                let got = self.univ(&t);
                if ord(&got) > ord(u) {
                    let f = self.untype(&t);
                    self.d("E-LIN-UNIVERSE", p, &format!("a type parameter declared {} cannot stand for a {} type", u, got), Dg::new().exp(s(u)).found(f));
                }
            }
        }
        if c.rtvs.iter().any(|tv| self.is_tv(tv)) {
            self.d("E-RGN-AMBIGUOUS", p, "a region parameter cannot be inferred from the arguments",
                   Dg::new().exp(st("(rgn f region...) in the head position")));
        }
        for ef in &c.effs {
            self.eff(ef.clone(), p);
            if ef.head() == Some("err") {
                self.escape(ef.at(1), p, env);
            }
        }
        if !proof && !self.spec {
            self.calls.insert(p.to_vec(), CallRec { target: c.target, params: c.params, ret: c.ret, effs: c.effs, rgns: c.rtvs, gens: c.gens });
        }
        // a result that may hold a borrow of the region lent: the borrow is not given back, it is consumed (as before lending)
        for &(i, vid, _) in &lent {
            let vt = self.prune(&self.vars[vid].ty.clone());
            let r = self.prune(vt.at(1));
            let rr = self.resolve(&ret);
            if r.s().map_or(true, |n| self.mentions(&rr, n)) && self.state[vid] == St::Live {
                self.use_var(vid, &pj(p, &[i]), false);
            }
        }
        ret
    }

    /// Check arguments whose expected types are unknown, without cascading literal errors.
    fn loose(&mut self, args: &[(usize, Tree)], p: P, env: &Env) {
        for (i, a) in args {
            if !matches!(a, Tree::Int(_) | Tree::Float(_)) {
                self.infer(a, &pj(p, &[*i]), env, None, false);
            }
        }
    }

    /// Operand that is read in place: a variable here is not consumed.
    fn place(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        if let Some(i) = env.var_of(e) {
            let t = self.use_var(i, p, true);
            self.types.insert(p.to_vec(), t.clone());
            self.ctxs.insert(p.to_vec(), (env.clone(), self.state.clone()));
            return t;
        }
        self.dot_in_place = e.head() == Some(".");
        let t = self.infer(e, p, env, None, false);
        self.dot_in_place = false;
        t
    }

    fn operands(&mut self, e: &Tree, p: P, env: &Env, hint: Option<&Tree>) -> Tree {
        let n = e.len();
        let first = (1..n).find(|&i| !matches!(e.at(i), Tree::Int(_) | Tree::Float(_)));
        let first = match first {
            Some(i) => i,
            None => {
                if !self.spec && hint.map_or(true, |h| self.is_tv(h)) {
                    let fx = list(vec![s("wrap"), self.at(&pj(p, &[1])), list(vec![s("the"), list(vec![s("hole")]), s("_")])]);
                    self.d("E-TYPE-LITERAL", &pj(p, &[1]), "the operands are all literals: annotate one of them", Dg::new().fix("annotate", vec![fx]));
                    return self.fresh();
                }
                1
            }
        };
        let t = self.infer(e.at(first), &pj(p, &[first]), env, hint, false);
        for i in 1..n {
            if i != first {
                self.check(e.at(i), &pj(p, &[i]), env, &t, false);
            }
        }
        t
    }

    fn op(&mut self, e: &Tree, p: P, env: &Env, hint: Option<&Tree>) -> Tree {
        let h = e.head().unwrap_or("");
        let n = op_arity(h).unwrap_or(0);
        let argc = e.len() - 1;
        if (n != 0 && argc != n) || (n == 0 && e.len() < 2) {
            let exp = if n != 0 { int(n) } else { st("1 or more") };
            self.d("E-TYPE-ARITY", p, &format!("wrong number of operands for {}", h), Dg::new().exp(exp).found(int(argc)));
            for i in 1..e.len() {
                self.infer(e.at(i), &pj(p, &[i]), env, None, false);
            }
            return self.fresh();
        }
        if matches!(h, "and" | "or" | "not") {
            for i in 1..e.len() {
                self.check(e.at(i), &pj(p, &[i]), env, &s("bool"), false);
            }
            return s("bool");
        }
        if h == "mmio-load" || h == "mmio-store" {
            let t0 = self.place(e.at(1), &pj(p, &[1]), env);
            let t = self.prune(&t0);
            let ok = t.head() == Some("&!") || (t.head() == Some("&") && h == "mmio-load");
            let inner = if !ok {
                if !matches!(t, Tree::Var(_)) {
                    let exp = st(if h == "mmio-store" { "(&! region T)" } else { "(& region T)" });
                    self.mismatch(&pj(p, &[1]), &exp, &t, "type mismatch");
                }
                self.fresh()
            } else {
                self.eff(list(vec![s("mmio"), t.at(1).clone()]), p);
                t.at(2).clone()
            };
            if h == "mmio-store" {
                self.check(e.at(2), &pj(p, &[2]), env, &inner, false);
                return s("unit");
            }
            return inner;
        }
        let numeric = h != "=" && h != "!=";
        let arith = ARITH.contains(&h);
        let t0 = self.operands(e, p, env, if arith { hint } else { None });
        let t = self.prune(&t0);
        if !numeric && t.is("tree") {
            self.mismatch(p, &st("a number"), &t, "type mismatch");
        }
        if numeric && matches!(t, Tree::Sym(_) | Tree::List(_)) {
            let ints_only = INTS_ONLY.contains(&h);
            let ok = t.s().map_or(false, |n| is_int_ty(n) || n == "int" || (is_float_ty(n) && !ints_only));
            if !ok {
                let exp = st(if ints_only { "integer type" } else { "numeric type" });
                self.mismatch(p, &exp, &t, &format!("operator {} needs numbers", h));
            }
        }
        if arith {
            t
        } else {
            s("bool")
        }
    }

    // ---- forms ----
    fn f_let(&mut self, e: &Tree, p: P, env: &Env, hint: Option<&Tree>, tail: bool) -> Tree {
        let mut env = env.clone();
        let mut ids = vec![];
        for (i, b) in e.at(1).items().iter().enumerate() {
            let t = self.infer(b.at(1), &pj(p, &[1, i, 1]), &env, None, false);
            let (e2, vid) = self.declare(b.at(0), &t, &pj(p, &[1, i, 0]), &env, false);
            env = e2;
            ids.push(vid);
        }
        let t = self.infer(e.at(2), &pj(p, &[2]), &env, hint, tail);
        self.close(&ids);
        t
    }

    fn f_do(&mut self, e: &Tree, p: P, env: &Env, hint: Option<&Tree>, tail: bool) -> Tree {
        let n = e.len();
        for i in 1..n - 1 {
            let t = self.infer(e.at(i), &pj(p, &[i]), env, None, false);
            if !self.unify(&t, &s("unit")) {
                let f = self.untype(&t);
                self.d("E-TYPE-DISCARD", &pj(p, &[i]), "the value of a non-final expression in do would be discarded", Dg::new().exp(s("unit")).found(f));
            }
        }
        self.infer(e.at(n - 1), &pj(p, &[n - 1]), env, hint, tail)
    }

    fn f_if(&mut self, e: &Tree, p: P, env: &Env, hint: Option<&Tree>, tail: bool) -> Tree {
        self.check(e.at(1), &pj(p, &[1]), env, &s("bool"), false);
        let pre = self.snap();
        // (if c 0 x) where nothing asks for a type: the integer written out takes the type of the other branch, if that is an
        // integer type (as an operand of + does)
        let free = hint.map_or(true, |h| self.is_tv(h));
        if free && matches!(e.at(2), Tree::Int(_)) && !matches!(e.at(3), Tree::Int(_) | Tree::Float(_)) {
            let b = self.infer(e.at(3), &pj(p, &[3]), env, hint, tail);
            let sb = self.snap();
            self.restore(&pre);
            let pb = self.prune(&b);
            let int_b = pb.s().map_or(false, |n| int_range(n).is_some());
            let a = self.infer(e.at(2), &pj(p, &[2]), env, if int_b { Some(&pb) } else { hint }, tail);
            let sa = self.snap();
            self.merge(&pre, vec![sa, sb], p);
            if !self.unify(&a, &b) {
                self.mismatch(&pj(p, &[3]), &a, &b, "branches of if have different types");
            }
            return if self.prune(&a).is("never") { b } else { a };
        }
        let a = self.infer(e.at(2), &pj(p, &[2]), env, hint, tail);
        let sa = self.snap();
        self.restore(&pre);
        let b = self.infer(e.at(3), &pj(p, &[3]), env, Some(hint.unwrap_or(&a)), tail);
        let sb = self.snap();
        self.merge(&pre, vec![sa, sb], p);
        if !self.unify(&a, &b) {
            self.mismatch(&pj(p, &[3]), &a, &b, "branches of if have different types");
        }
        if self.prune(&a).is("never") {
            b
        } else {
            a
        }
    }

    fn f_the(&mut self, e: &Tree, p: P, env: &Env, tail: bool) -> Tree {
        let mut t = self.ty(e.at(1), &pj(p, &[1]), env);
        if self.spec {
            t = self.sn(&t);
        }
        self.check(e.at(2), &pj(p, &[2]), env, &t, tail);
        t
    }

    fn f_cast(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        let t = self.ty(e.at(1), &pj(p, &[1]), env);
        let s0 = self.infer(e.at(2), &pj(p, &[2]), env, None, false);
        for (x, q) in [(self.prune(&t), 1), (self.prune(&s0), 2)] {
            let ok = matches!(x, Tree::Var(_)) || x.s().map_or(false, |n| is_int_ty(n) || is_float_ty(n));
            if !ok {
                self.mismatch(&pj(p, &[q]), &st("numeric type"), &x, "cast works on numbers only");
            }
        }
        t
    }

    fn f_loop(&mut self, e: &Tree, p: P, env: &Env, hint: Option<&Tree>) -> Tree {
        let binds = e.at(1).items().to_vec();
        let inits: Vec<Tree> = binds.iter().enumerate().map(|(i, b)| self.infer(b.at(1), &pj(p, &[1, i, 1]), env, None, false)).collect();
        self.loops.push(Loop { mark: self.vars.len(), types: inits.clone(), recur: false });
        let mut env2 = env.clone();
        let mut ids = vec![];
        for (i, (b, t)) in binds.iter().zip(inits.iter()).enumerate() {
            let (e2, vid) = self.declare(b.at(0), t, &pj(p, &[1, i, 0]), &env2, false);
            env2 = e2;
            ids.push(vid);
        }
        let n = e.len();
        let (mut i, mut has_dec) = (2, false);
        while i < n - 1 {
            let old = std::mem::replace(&mut self.spec, true);
            if e.at(i).is_kw(":inv") {
                self.check(e.at(i + 1), &pj(p, &[i + 1]), &env2, &s("bool"), false);
            } else {
                has_dec = true;
                for (j, m) in e.at(i + 1).items().iter().enumerate() {
                    self.check(m, &pj(p, &[i + 1, j]), &env2, &s("int"), false);
                }
            }
            self.spec = old;
            i += 2;
        }
        let t = self.infer(e.at(n - 1), &pj(p, &[n - 1]), &env2, hint, true);
        let lp = self.loops.pop().unwrap();
        if lp.recur && !has_dec {
            self.eff(s("div"), p);
        }
        self.close(&ids);
        t
    }

    fn f_recur(&mut self, e: &Tree, p: P, env: &Env, tail: bool) -> Tree {
        if self.loops.is_empty() || !tail {
            self.d("E-TYPE-RECUR", p, "recur is only allowed in tail position of a loop body", Dg::new());
            for i in 1..e.len() {
                self.infer(e.at(i), &pj(p, &[i]), env, None, false);
            }
            self.dead = true;
            return s("never");
        }
        let (types, mark) = {
            let l = self.loops.last().unwrap();
            (l.types.clone(), l.mark)
        };
        if e.len() - 1 != types.len() {
            self.d("E-TYPE-ARITY", p, "recur must pass every loop variable", Dg::new().exp(int(types.len())).found(int(e.len() - 1)));
        }
        for (i, t) in types.iter().enumerate() {
            if i + 1 < e.len() {
                self.check(e.at(i + 1), &pj(p, &[i + 1]), env, t, false);
            }
        }
        self.loops.last_mut().unwrap().recur = true;
        for vid in self.live_linear(env, mark) {
            let (name, path) = (self.vars[vid].name.clone(), self.vars[vid].path.clone());
            self.d("E-LIN-UNUSED", &path, &format!("linear value {} is still live at recur", name),
                   Dg::new().exp(list(vec![s("consumed-once"), s(&name)])).rel(p));
        }
        self.dead = true;
        s("never")
    }

    fn f_region(&mut self, e: &Tree, p: P, env: &Env, hint: Option<&Tree>) -> Tree {
        let r = e.at(1).s().unwrap_or("").to_string();
        if env.get(&r).is_some() {
            self.d("E-NAME-SHADOW", &pj(p, &[1]), &format!("region name {} shadows another name", r), Dg::new());
        }
        let n = e.len();
        let buf = n == 5;
        if buf {
            let bt = self.infer(e.at(3), &pj(p, &[3]), env, None, false);
            let want = list(vec![s("&!"), self.fresh(), list(vec![s("arr"), s("u8")])]);
            if !self.unify(&bt, &want) {
                self.mismatch(&pj(p, &[3]), &st("(&! region (arr u8))"), &bt, "type mismatch");
            }
        }
        let env2 = env.with(&r, Bind::Rgn("arena"));
        let mark = self.effs.len();
        let t = self.infer(e.at(n - 1), &pj(p, &[n - 1]), &env2, hint, false);
        let alloc = list(vec![s("alloc"), s(&r)]);
        let tailv: Vec<(Tree, Path)> = self.effs.split_off(mark);
        for (ef, o) in tailv {
            if self.resolve(&ef) != alloc {
                self.effs.push((ef, o));
            }
        }
        if !buf {
            self.eff(s("heap"), p);
        }
        if self.mentions(&t, &r) {
            let f = self.untype(&t);
            self.d("E-RGN-ESCAPE", &pj(p, &[n - 1]), &format!("the result refers to region {}, which ends here", r), Dg::new().found(f));
            return self.fresh();
        }
        t
    }

    /// (device d (u T address) body): the registers of a device, a value of type T at the address, as u : (&! d T) in
    /// body, read and written with mmio-load and mmio-store. The effect dev: the function reaches the machine itself.
    /// (mmio d) inside does not leave the form, nor may the result refer to d; nothing can be allocated in d.
    fn f_device(&mut self, e: &Tree, p: P, env: &Env, hint: Option<&Tree>) -> Tree {
        let r = e.at(1).s().unwrap_or("").to_string();
        if env.get(&r).is_some() {
            self.d("E-NAME-SHADOW", &pj(p, &[1]), &format!("region name {} shadows another name", r), Dg::new());
        }
        let b = e.at(2);
        self.check(b.at(2), &pj(p, &[2, 2]), env, &s("u64"), false);
        let env2 = env.with(&r, Bind::Rgn("device"));
        let t = self.ty(b.at(1), &pj(p, &[2, 1]), &env2);
        if self.univ(&t) != "val" || self.mentions(&t, &r) || t.head_in(&["&", "&!", "arr", "own"]) {
            let f = self.untype(&t);
            self.d("E-TYPE-MISMATCH", &pj(p, &[2, 1]), "the registers of a device are a number or a struct of numbers", Dg::new().exp(st("a number or a struct of numbers")).found(f));
        }
        let ut = list(vec![s("&!"), s(&r), t]);
        let (env3, uid) = self.declare(b.at(0), &ut, &pj(p, &[2, 0]), &env2, false);
        let mark = self.effs.len();
        let rt = self.infer(e.at(3), &pj(p, &[3]), &env3, hint, false);
        self.close(&[uid]);
        let mm = list(vec![s("mmio"), s(&r)]);
        let tailv: Vec<(Tree, Path)> = self.effs.split_off(mark);
        for (ef, o) in tailv {
            if self.resolve(&ef) != mm {
                self.effs.push((ef, o));
            }
        }
        self.eff(s("dev"), p);
        if self.mentions(&rt, &r) {
            let f = self.untype(&rt);
            self.d("E-RGN-ESCAPE", &pj(p, &[3]), &format!("the result refers to device {}, which ends here", r), Dg::new().found(f));
            return self.fresh();
        }
        rt
    }

    /// (new-arr region count init): an array of count copies of init, uniquely borrowed
    fn f_new_arr(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        let r = self.rg(e.at(1), &pj(p, &[1]), env);
        if let Some(Bind::Rgn(k @ ("borrow" | "device"))) = r.s().and_then(|n| env.get(n)) {
            let m = if *k == "device" { "cannot allocate in the registers of a device" } else { "cannot allocate in a borrow region" };
            self.d("E-RGN-NOT-ARENA", &pj(p, &[1]), m, Dg::new());
        }
        self.check(e.at(2), &pj(p, &[2]), env, &s("u64"), false);
        let t = self.infer(e.at(3), &pj(p, &[3]), env, None, false);
        if self.univ(&t) != "val" {
            let f = self.untype(&t);
            self.d("E-LIN-DEREF", &pj(p, &[3]), "the initial element is copied, so it must be copyable", Dg::new().found(f));
        }
        self.eff(list(vec![s("alloc"), r.clone()]), p);
        self.eff(list(vec![s("err"), s("oom")]), p);
        self.escape(&s("oom"), p, env);
        list(vec![s("&!"), r, list(vec![s("arr"), t])])
    }

    /// (map-file r fd off n): a new array of u8 in r holding the n bytes of the open file fd from off, read as they are
    /// needed (mmap; what is written to it stays in memory); of length 0 if the file is shorter or cannot be mapped
    fn f_map_file(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        let r = self.rg(e.at(1), &pj(p, &[1]), env);
        if let Some(Bind::Rgn(k @ ("borrow" | "device"))) = r.s().and_then(|n| env.get(n)) {
            let m = if *k == "device" { "cannot allocate in the registers of a device" } else { "cannot allocate in a borrow region" };
            self.d("E-RGN-NOT-ARENA", &pj(p, &[1]), m, Dg::new());
        }
        for i in 2..5 {
            self.check(e.at(i), &pj(p, &[i]), env, &s("u64"), false);
        }
        self.eff(list(vec![s("alloc"), r.clone()]), p);
        self.eff(s("fs"), p);
        list(vec![s("&!"), r, list(vec![s("arr"), s("u8")])])
    }

    /// (arr-of T e...): an array of numbers (or bools) written out, kept in the program and never changed: (& static (arr T))
    fn f_arr_of(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        let t = self.ty(e.at(1), &pj(p, &[1]), env);
        let ok_t = t.s().map_or(false, |n| is_int_ty(n) || is_float_ty(n) || n == "bool");
        if !ok_t {
            self.d("E-TYPE", &pj(p, &[1]), "arr-of holds numbers or bools", Dg::new().found(t.clone()));
        }
        for i in 2..e.len() {
            let x = e.at(i);
            let lit = matches!(x, Tree::Int(_) | Tree::Float(_)) || x.is("true") || x.is("false");
            if !lit {
                self.d("E-TYPE", &pj(p, &[i]), "an element of arr-of is a number or a bool written out", Dg::new().found(x.clone()));
            } else if ok_t {
                self.check(x, &pj(p, &[i]), env, &t, false);
            }
        }
        list(vec![s("&"), s("static"), list(vec![s("arr"), t])])
    }

    /// (set-at array index value)
    fn f_set_at(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        // a shared borrow of the array is a promise that it does not change meanwhile
        if let Some(vid) = env.var_of(e.at(1)) {
            if matches!(self.state[vid], St::Locked(false)) {
                let name = self.vars[vid].name.clone();
                self.d("E-LIN-BORROWED", &pj(p, &[1]), &format!("{} is borrowed here and cannot be changed", name), Dg::new());
            }
        }
        let (k, _, inner) = self.borrowed(e.at(1), &pj(p, &[1]), env, "set-at");
        self.check(e.at(2), &pj(p, &[2]), env, &s("u64"), false);
        let elem = match inner {
            Some(x) if x.head() == Some("arr") => x.at(1).clone(),
            Some(x) if !matches!(x, Tree::Var(_)) => {
                self.mismatch(&pj(p, &[1]), &st("(&! region (arr T))"), &x, "set-at needs an array");
                self.infer(e.at(3), &pj(p, &[3]), env, None, false);
                return s("unit");
            }
            _ => {
                self.infer(e.at(3), &pj(p, &[3]), env, None, false);
                return s("unit");
            }
        };
        if k.as_deref() != Some("&!") {
            self.d("E-TYPE-MISMATCH", &pj(p, &[1]), "set-at needs a unique borrow", Dg::new().exp(st("(&! region (arr T))")));
        }
        if self.univ(&elem) != "val" {
            let f = self.untype(&elem);
            self.d("E-LIN-DEREF", p, "set-at would silently drop the old non-copyable element", Dg::new().found(f));
        }
        self.check(e.at(3), &pj(p, &[3]), env, &elem, false);
        s("unit")
    }

    fn f_new(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        let r = self.rg(e.at(1), &pj(p, &[1]), env);
        if let Some(Bind::Rgn(k @ ("borrow" | "device"))) = r.s().and_then(|n| env.get(n)) {
            let m = if *k == "device" { "cannot allocate in the registers of a device" } else { "cannot allocate in a borrow region" };
            self.d("E-RGN-NOT-ARENA", &pj(p, &[1]), m, Dg::new());
        }
        // (new r (T a ...)) where T has arrays in it: they must be arrays of this region
        let direct = e.at(2).is_list() && e.at(2).at(0).rf().map_or(false, |x| x.member.is_none() && self.decl(&x.hash).map_or(false, |d| d.kind == "struct"));
        self.arr_rgn = if direct { Some(r.clone()) } else { None };
        let t = self.infer(e.at(2), &pj(p, &[2]), env, None, false);
        self.arr_rgn = None;
        self.eff(list(vec![s("alloc"), r.clone()]), p);
        self.eff(list(vec![s("err"), s("oom")]), p);
        self.escape(&s("oom"), p, env);
        list(vec![s("&!"), r, t])
    }

    fn f_box(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        let t = self.infer(e.at(1), &pj(p, &[1]), env, None, false);
        self.eff(s("heap"), p);
        list(vec![s("own"), t])
    }

    fn f_unbox(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        let t0 = self.infer(e.at(1), &pj(p, &[1]), env, None, false);
        let t = self.prune(&t0);
        self.eff(s("heap"), p);
        if t.head() == Some("own") {
            return t.at(1).clone();
        }
        if !matches!(t, Tree::Var(_)) {
            self.mismatch(&pj(p, &[1]), &st("(own T)"), &t, "type mismatch");
        }
        self.fresh()
    }

    fn f_borrow(&mut self, e: &Tree, p: P, env: &Env, hint: Option<&Tree>, tail: bool) -> Tree {
        let excl = e.head() == Some("borrow!");
        let vid = match env.var_of(e.at(1)) {
            Some(i) => i,
            None => {
                self.unbound(e.at(1), &pj(p, &[1]), env, "variable");
                return self.fresh();
            }
        };
        let (name, vty) = (self.vars[vid].name.clone(), self.vars[vid].ty.clone());
        let stt = self.state[vid].clone();
        match &stt {
            St::Moved(at) => self.d("E-LIN-REUSE", &pj(p, &[1]), &format!("{} was already consumed", name), Dg::new().rel(at)),
            St::Locked(x) if excl || *x => self.d("E-LIN-BORROWED", &pj(p, &[1]), &format!("{} is already borrowed", name), Dg::new()),
            _ => {}
        }
        let mut t = self.prune(&vty);
        if t.head() == Some("own") {
            t = t.at(1).clone();
        } else if t.head_in(&["&", "&!"]) {
            // reborrow: a shorter borrow of the same place, not a borrow of the borrow
            if excl && t.head() == Some("&") {
                self.d("E-TYPE-MISMATCH", &pj(p, &[1]), "a shared borrow cannot be reborrowed uniquely", Dg::new().exp(st("(&! region T)")));
            }
            t = self.prune(t.at(2));
        }
        self.nrho += 1;
        let rho = format!("ρ{}", self.nrho);
        self.state[vid] = St::Locked(excl);
        let env2 = env.with(&rho, Bind::Rgn("borrow"));
        let bty = list(vec![s(if excl { "&!" } else { "&" }), s(&rho), t]);
        let (env2, bid) = self.declare(e.at(2), &bty, &pj(p, &[2]), &env2, false);
        let rt = self.infer(e.at(3), &pj(p, &[3]), &env2, hint, tail);
        self.close(&[bid]);
        if matches!(self.state[vid], St::Locked(_)) {
            self.state[vid] = stt;
        }
        if self.mentions(&rt, &rho) {
            let f = self.untype(&rt);
            self.d("E-RGN-ESCAPE", &pj(p, &[3]), &format!("the result refers to the borrow of {}, which ends here", name), Dg::new().found(f));
            return self.fresh();
        }
        rt
    }

    /// (slice a off n s body): s is the part of the array a from off, n elements long, a unique borrow of it while body
    /// runs; a is not usable in body. body cannot raise errors (kic puts back what it wrote beside the part when body ends)
    /// (slice-as T a off n s body): the same of bytes, a an array of u8, off counted in bytes, s n numbers of type T
    /// that lie there (as the machine lays them out, little-endian)
    fn f_slice(&mut self, e: &Tree, p: P, env: &Env, hint: Option<&Tree>) -> Tree {
        let k = (e.head() == Some("slice-as")) as usize;
        let view = if k == 1 {
            let t = self.ty(e.at(1), &pj(p, &[1]), env);
            if !t.s().map_or(false, |n| is_int_ty(n) || is_float_ty(n)) {
                self.d("E-TYPE", &pj(p, &[1]), "slice-as sees bytes as numbers: an integer or a float type", Dg::new().found(t.clone()));
            }
            Some(t)
        } else {
            None
        };
        self.check(e.at(2 + k), &pj(p, &[2 + k]), env, &s("u64"), false);
        self.check(e.at(3 + k), &pj(p, &[3 + k]), env, &s("u64"), false);
        let vid = match env.var_of(e.at(1 + k)) {
            Some(i) => i,
            None => {
                self.unbound(e.at(1 + k), &pj(p, &[1 + k]), env, "variable");
                return self.fresh();
            }
        };
        let (name, vty) = (self.vars[vid].name.clone(), self.vars[vid].ty.clone());
        let stt = self.state[vid].clone();
        match &stt {
            St::Moved(at) => self.d("E-LIN-REUSE", &pj(p, &[1 + k]), &format!("{} was already consumed", name), Dg::new().rel(at)),
            St::Locked(_) => self.d("E-LIN-BORROWED", &pj(p, &[1 + k]), &format!("{} is already borrowed", name), Dg::new()),
            _ => {}
        }
        let t = self.prune(&vty);
        let inner = if t.head_in(&["&", "&!"]) { Some(self.prune(t.at(2))) } else { None };
        let el = match &inner {
            Some(a) if a.head() == Some("arr") && t.head() == Some("&!") && (k == 0 || self.prune(a.at(1)).is("u8")) => match &view {
                Some(v) => v.clone(),
                None => a.at(1).clone(),
            },
            Some(a) if a.head() == Some("arr") && k == 1 && t.head() == Some("&!") => {
                self.mismatch(&pj(p, &[1 + k]), &st("(&! region (arr u8))"), &t, "slice-as needs an array of bytes");
                return self.fresh();
            }
            Some(a) if a.head() == Some("arr") => {
                self.d("E-TYPE-MISMATCH", &pj(p, &[1 + k]), "slice needs a unique borrow", Dg::new().exp(st("(&! region (arr T))")));
                return self.fresh();
            }
            _ => {
                if !matches!(t, Tree::Var(_)) {
                    self.mismatch(&pj(p, &[1 + k]), &st("(&! region (arr T))"), &t, "slice needs an array");
                }
                return self.fresh();
            }
        };
        self.nrho += 1;
        let rho = format!("ρ{}", self.nrho);
        self.state[vid] = St::Locked(true);
        let env2 = env.with(&rho, Bind::Rgn("borrow"));
        let bty = list(vec![s("&!"), s(&rho), list(vec![s("arr"), el])]);
        let (env2, bid) = self.declare(e.at(4 + k), &bty, &pj(p, &[4 + k]), &env2, false);
        let mark = self.effs.len();
        let rt = self.infer(e.at(5 + k), &pj(p, &[5 + k]), &env2, hint, false);
        self.close(&[bid]);
        if matches!(self.state[vid], St::Locked(_)) {
            self.state[vid] = stt;
        }
        if self.effs[mark..].iter().any(|(ef, _)| ef.head() == Some("err")) {
            self.d("E-SLICE-ERR", &pj(p, &[5 + k]), "the body of slice cannot raise errors; catch them in it with try", Dg::new());
        }
        if self.mentions(&rt, &rho) {
            let f = self.untype(&rt);
            self.d("E-RGN-ESCAPE", &pj(p, &[5 + k]), &format!("the result refers to the borrow of {}, which ends here", name), Dg::new().found(f));
            return self.fresh();
        }
        rt
    }

    /// Type behind a borrow operand -> (kind, region, inner); kind is None in spec mode.
    fn borrowed(&mut self, e: &Tree, p: P, env: &Env, what: &str) -> (Option<String>, Option<Tree>, Option<Tree>) {
        let t0 = self.place(e, p, env);
        self.borrowed_t(&t0, p, what)
    }

    fn borrowed_t(&mut self, t0: &Tree, p: P, what: &str) -> (Option<String>, Option<Tree>, Option<Tree>) {
        let t = self.prune(t0);
        if self.spec {
            return (None, None, Some(t));
        }
        if t.head_in(&["&", "&!"]) {
            return (t.head().map(|x| x.to_string()), Some(t.at(1).clone()), Some(self.prune(t.at(2))));
        }
        if !matches!(t, Tree::Var(_)) {
            self.mismatch(p, &st("a borrow: (& region T) or (&! region T)"), &t, &format!("{} needs a borrow", what));
        }
        (None, None, None)
    }

    fn f_deref(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        let (k, _, inner) = self.borrowed(e.at(1), &pj(p, &[1]), env, "deref");
        let inner = match inner {
            Some(x) => x,
            None => return self.fresh(),
        };
        if k.is_some() && self.univ(&inner) != "val" {
            let f = self.untype(&inner);
            self.d("E-LIN-DEREF", p, "cannot copy a non-copyable value out of a borrow", Dg::new().found(f));
        }
        inner
    }

    fn f_set(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        let (k, r0, inner) = self.borrowed(e.at(1), &pj(p, &[1]), env, "set!");
        let inner = match inner {
            Some(x) => x,
            None => {
                self.infer(e.at(2), &pj(p, &[2]), env, None, false);
                return s("unit");
            }
        };
        if k.as_deref() != Some("&!") {
            self.d("E-TYPE-MISMATCH", &pj(p, &[1]), "set! needs a unique borrow", Dg::new().exp(st("(&! region T)")));
        }
        // a field that is an array takes another array of the region of the struct: the old one stays in the region,
        // unused, until the region ends (this is how an array in a struct grows)
        let inner = self.prune(&inner);
        if e.at(1).head() == Some(".") && inner.head() == Some("arr") && k.as_deref() == Some("&!") {
            let want = list(vec![s("&!"), r0.unwrap_or_else(|| self.fresh()), inner.clone()]);
            self.check(e.at(2), &pj(p, &[2]), env, &want, false);
            return s("unit");
        }
        if self.univ(&inner) != "val" {
            let f = self.untype(&inner);
            self.d("E-LIN-DEREF", p, "set! would silently drop the old non-copyable value", Dg::new().found(f));
        }
        self.check(e.at(2), &pj(p, &[2]), env, &inner, false);
        s("unit")
    }

    /// (grow! (. c f) n x): the array in the field f of the unique borrow c gets n elements if it has fewer, the new
    /// ones x; it is allocated in the region of c (in place when it is the last thing allocated there)
    fn f_grow(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        let (k, r0, inner) = self.borrowed(e.at(1), &pj(p, &[1]), env, "grow!");
        self.check(e.at(2), &pj(p, &[2]), env, &s("u64"), false);
        let inner = inner.map(|x| self.prune(&x));
        let elem = match &inner {
            Some(x) if e.at(1).head() == Some(".") && x.head() == Some("arr") && k.as_deref() == Some("&!") => x.at(1).clone(),
            _ => {
                self.d("E-TYPE-MISMATCH", &pj(p, &[1]), "grow! needs an array field of a unique borrow", Dg::new().exp(st("(. (&! region S) f), f an array")));
                self.infer(e.at(3), &pj(p, &[3]), env, None, false);
                return s("unit");
            }
        };
        self.check(e.at(3), &pj(p, &[3]), env, &elem, false);
        if self.univ(&elem) != "val" {
            let f = self.untype(&elem);
            self.d("E-LIN-DEREF", &pj(p, &[3]), "the new elements are copies, so they must be copyable", Dg::new().found(f));
        }
        // in the region of a borrow (borrow! c q ...) it cannot be declared: E-EFF-UNDECLARED, as for a call that allocates
        let r = r0.unwrap_or_else(|| self.fresh());
        self.eff(list(vec![s("alloc"), r]), p);
        self.eff(list(vec![s("err"), s("oom")]), p);
        self.escape(&s("oom"), p, env);
        s("unit")
    }

    fn f_dot(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        let in_place = std::mem::replace(&mut self.dot_in_place, false);
        let (k, r, inner) = self.borrowed(e.at(1), &pj(p, &[1]), env, "field access");
        // a unique borrow of a field taken as a value uses up the borrow it was taken from: otherwise the same
        // field could be borrowed uniquely twice
        if !in_place && !self.dot_lend && !self.spec && k.as_deref() == Some("&!") {
            // the variable the chain of fields starts from: (. (. q p) y) borrows q as (. q p) does
            let mut root = e.at(1);
            while root.head() == Some(".") {
                root = root.at(1);
            }
            if let Some(vid) = env.var_of(root) {
                if matches!(self.state[vid], St::Live) {
                    self.use_var(vid, &pj(p, &[1]), false);
                }
            }
        }
        let inner = match inner {
            Some(x) if !matches!(x, Tree::Var(_)) => x,
            _ => return self.fresh(),
        };
        let d = inner.at(0).rf().and_then(|r| if inner.is_list() { self.decl(&r.hash) } else { None });
        let d = match d {
            Some(d) if d.kind == "struct" => d,
            _ => {
                self.mismatch(&pj(p, &[1]), &st("a struct"), &inner, "field access needs a struct");
                return self.fresh();
            }
        };
        let m: HashMap<String, Tree> = d.gen_names().into_iter().zip(inner.tail(1).iter().cloned()).collect();
        let fname = show(e.at(2), None, false);
        if let Some((_, ts)) = d.items.iter().find(|x| x.0 == fname) {
            let ft = subst(&ts[0], &m);
            return match k {
                None => self.sn(&ft),
                Some(k) => list(vec![s(&k), r.unwrap(), ft]),
            };
        }
        let names: Vec<String> = d.items.iter().map(|x| x.0.clone()).collect();
        let mut g = Dg::new().exp(list(names.iter().map(|n| s(n)).collect())).found(e.at(2).clone());
        for c in close_matches(&fname, &names, 2) {
            g = g.fix(&format!("use {}", c), vec![list(vec![s("replace"), self.at(&pj(p, &[2])), s(&c)])]);
        }
        self.d("E-NAME-FIELD", &pj(p, &[2]), &format!("no field {}", fname), g);
        self.fresh()
    }

    fn elems(&mut self, e: &Tree, p: P, env: &Env, what: &str) -> Option<Tree> {
        let t0 = self.place(e.at(1), &pj(p, &[1]), env);
        self.elems_of(&t0, p, what)
    }

    /// The type of the elements of an array of type t0, the operand at p.1.
    fn elems_of(&mut self, t0: &Tree, p: P, what: &str) -> Option<Tree> {
        let (_, _, inner) = self.borrowed_t(t0, &pj(p, &[1]), what);
        let inner = match inner {
            Some(x) if !matches!(x, Tree::Var(_)) => x,
            _ => return None,
        };
        if inner.is("str") {
            return Some(s("u8"));
        }
        if inner.head() == Some("arr") {
            return Some(inner.at(1).clone());
        }
        self.mismatch(&pj(p, &[1]), &st("(arr T) or str"), &inner, &format!("{} needs an array", what));
        None
    }

    fn f_get(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        let t = self.elems(e, p, env, "get");
        let idx = s(if self.spec { "int" } else { "u64" });
        self.check(e.at(2), &pj(p, &[2]), env, &idx, false);
        let t = match t {
            Some(t) => t,
            None => return self.fresh(),
        };
        if !self.spec && self.univ(&t) != "val" {
            let f = self.untype(&t);
            self.d("E-LIN-DEREF", p, "cannot copy a non-copyable element out of an array", Dg::new().found(f));
        }
        if self.spec {
            self.sn(&t)
        } else {
            t
        }
    }

    /// (par a b): a and b (of type unit) at the same time, b in a thread of its own. Neither takes memory nor raises
    /// errors (E-PAR); a variable that is not a value (a unique borrow, an owned array) is used by one of them only.
    fn f_par(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        let mark = self.effs.len();
        let outer = self.par_used.take();
        let mut used = vec![];
        for i in 1..3 {
            self.par_used = Some(vec![]);
            self.check(e.at(i), &pj(p, &[i]), env, &s("unit"), false);
            used.push(self.par_used.take().unwrap_or_default());
        }
        self.par_used = outer;
        if let Some(u) = self.par_used.as_mut() {
            u.extend(used[0].iter().chain(used[1].iter()).cloned());
        }
        let mut said = vec![];
        for &(v, u1) in &used[1] {
            let t = self.prune(&self.vars[v].ty.clone());
            let u0 = used[0].iter().filter(|x| x.0 == v).map(|x| x.1).reduce(|a, b| a || b);
            if u0.map_or(false, |u0| u0 || u1) && !said.contains(&v) && (t.head() == Some("&!") || self.univ(&t) != "val") {
                said.push(v);
                let name = self.vars[v].name.clone();
                self.d("E-LIN-REUSE", &pj(p, &[2]), &format!("{} is used by both branches of par", name), Dg::new());
            }
        }
        let bad = self.effs[mark..].iter().map(|(ef, _)| ef.clone()).find(|ef| ef.is("heap") || ef.head_in(&["alloc", "err"]));
        if let Some(ef) = bad {
            self.d("E-PAR", p, "a branch of par cannot take memory or raise errors (catch them in it with try)", Dg::new().found(ef));
        }
        s("unit")
    }

    /// (dot a b): the sum of a[i] b[i] over two arrays of f32 as long as each other, in four lanes (SPEC)
    fn f_dot_prod(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        for i in 1..3 {
            let t0 = self.place(e.at(i), &pj(p, &[i]), env);
            let (_, _, inner) = self.borrowed_t(&t0, &pj(p, &[i]), "dot");
            if let Some(x) = inner {
                let x = self.prune(&x);
                if !matches!(x, Tree::Var(_)) && !(x.head() == Some("arr") && x.at(1).is("f32")) {
                    self.mismatch(&pj(p, &[i]), &st("(arr f32)"), &x, "dot needs an array of f32");
                }
            }
        }
        s("f32")
    }

    fn f_len(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        let t0 = self.place(e.at(1), &pj(p, &[1]), env);
        if self.prune(&t0).is("tree") {
            // the number of children of a tree (a list), at expansion
            self.eff(s("expand"), p);
        } else {
            self.elems_of(&t0, p, "len");
        }
        s(if self.spec { "int" } else { "u64" })
    }

    /// (quasi T): a tree made at expansion from the template T, with (unq e) the value of e (a tree, a number or a
    /// truth value) and (unq* e) the children of the tree e put in its place.
    fn f_quasi(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        self.eff(s("expand"), p);
        self.template(e.at(1), &pj(p, &[1]), env);
        s("tree")
    }

    fn template(&mut self, t: &Tree, p: P, env: &Env) {
        match t.head() {
            Some("unq") if t.len() == 2 => {
                let u = s(if self.spec { "int" } else { "u64" });
                let t0 = self.infer(t.at(1), &pj(p, &[1]), env, Some(&u), false);
                let ty = self.prune(&t0);
                if matches!(ty, Tree::Var(_)) {
                    self.unify(&ty, &s("tree"));
                } else if !(ty.is("tree") || ty.is("u64") || ty.is("int") || ty.is("bool") || ty.is("never")) {
                    self.mismatch(&pj(p, &[1]), &st("tree, u64 or bool"), &ty, "unq takes a tree, a number or a truth value");
                }
            }
            Some("unq*") if t.len() == 2 => {
                self.check(t.at(1), &pj(p, &[1]), env, &s("tree"), false);
            }
            _ => {
                for (i, c) in t.items().iter().enumerate() {
                    self.template(c, &pj(p, &[i]), env);
                }
            }
        }
    }

    /// (at t i), (drop t i): the i-th child of the tree t, the children from the i-th on; (num t): the number t is;
    /// (is-word t w), (is-name t), (is-list t); (fail) and (fail s): the expansion stops, with s said.
    fn f_tree(&mut self, h: &str, e: &Tree, p: P, env: &Env) -> Tree {
        self.eff(s("expand"), p);
        let argc = e.len() - 1;
        let want = match h {
            "at" | "drop" | "is-word" => 2,
            "fail" => argc.min(1),
            _ => 1,
        };
        if argc != want {
            self.d("E-TYPE-ARITY", p, &format!("wrong number of arguments to {}", h), Dg::new().exp(int(want)).found(int(argc)));
            for i in 1..e.len() {
                self.infer(e.at(i), &pj(p, &[i]), env, None, false);
            }
            return self.fresh();
        }
        let (tree, u) = (s("tree"), s(if self.spec { "int" } else { "u64" }));
        if h == "fail" {
            if argc == 1 {
                self.check(e.at(1), &pj(p, &[1]), env, &list(vec![s("&"), s("static"), s("str")]), false);
            }
            return s("never");
        }
        self.check(e.at(1), &pj(p, &[1]), env, &tree, false);
        match h {
            "at" | "drop" => {
                self.check(e.at(2), &pj(p, &[2]), env, &u, false);
                tree
            }
            "num" => u,
            _ => {
                if h == "is-word" && !matches!(e.at(2), Tree::Sym(_) | Tree::Kw(_)) {
                    self.d("E-TYPE-MISMATCH", &pj(p, &[2]), "is-word compares with a word written out", Dg::new().exp(st("a word")));
                }
                s("bool")
            }
        }
    }

    fn f_raise(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        let t = self.infer(e.at(1), &pj(p, &[1]), env, None, false);
        self.eff(list(vec![s("err"), t.clone()]), p);
        self.escape(&t, p, env);
        self.dead = true;
        s("never")
    }

    fn f_try(&mut self, e: &Tree, p: P, env: &Env, hint: Option<&Tree>) -> Tree {
        let catches = e.tail(2).to_vec();
        let ctys: Vec<Tree> = catches.iter().enumerate().map(|(i, c)| self.ty(c.at(1).at(1), &pj(p, &[2 + i, 1, 1]), env)).collect();
        let pre = self.snap();
        let mark = self.effs.len();
        self.frames.push(Frame { mark: self.vars.len(), catches: ctys.clone() });
        let bt = self.infer(e.at(1), &pj(p, &[1]), env, hint, false);
        self.frames.pop();
        let body: Vec<(Tree, Path)> = self.effs.split_off(mark);
        let raised: Vec<Tree> = body.iter().filter(|(ef, _)| ef.head() == Some("err")).map(|(ef, _)| self.resolve(ef.at(1))).collect();
        for (ef, o) in body {
            if !(ef.head() == Some("err") && ctys.iter().any(|c| self.same(ef.at(1), c))) {
                self.effs.push((ef, o));
            }
        }
        let mut outs = vec![self.snap()];
        for (i, c) in catches.iter().enumerate() {
            if !raised.contains(&self.resolve(&ctys[i])) && !self.has_tv(&ctys[i]) {
                let (f, at) = (self.untype(&ctys[i]), self.at(&pj(p, &[2 + i])));
                self.d("W-TRY-UNUSED", &pj(p, &[2 + i]), "the body never raises this error",
                       Dg::new().sev("warning").found(f).fix("remove the handler", vec![list(vec![s("delete"), at])]));
            }
            self.restore(&pre);
            let (env2, vid) = self.declare(c.at(1).at(0), &ctys[i], &pj(p, &[2 + i, 1, 0]), env, false);
            self.check(c.at(2), &pj(p, &[2 + i, 2]), &env2, &bt, false);
            self.close(&[vid]);
            outs.push(self.snap());
        }
        self.merge(&pre, outs, p);
        bt
    }

    fn f_match(&mut self, e: &Tree, p: P, env: &Env, hint: Option<&Tree>, tail: bool) -> Tree {
        let stt = self.infer(e.at(1), &pj(p, &[1]), env, None, false);
        let pre = self.snap();
        let mut outs = vec![];
        let mut rt: Option<Tree> = None;
        let mut covered: Vec<String> = vec![];
        let mut catchall = false;
        for (i, arm) in e.items().iter().enumerate().skip(2) {
            self.restore(&pre);
            let (env2, ids, cov) = self.pat(arm.at(0), &pj(p, &[i, 0]), &stt, env);
            let h = hint.cloned().or_else(|| rt.clone());
            let t = self.infer(arm.at(1), &pj(p, &[i, 1]), &env2, h.as_ref(), tail);
            match &rt {
                Some(r) if !self.prune(r).is("never") => {
                    let r = r.clone();
                    if !self.unify(&t, &r) {
                        self.mismatch(&pj(p, &[i, 1]), &r, &t, "match arms have different types");
                    }
                }
                _ => rt = Some(t),
            }
            self.close(&ids);
            outs.push(self.snap());
            match cov {
                Cov::All => catchall = true,
                Cov::Name(n) => covered.push(n),
                Cov::Partial => {}
            }
        }
        self.merge(&pre, outs, p);
        if !catchall {
            let t = self.prune(&stt);
            let d = if t.is_list() { t.at(0).rf().and_then(|r| self.decl(&r.hash)) } else { None };
            let hole = || list(vec![s("hole")]);
            let (missing, arms): (Vec<String>, Vec<Tree>) = match &d {
                Some(d) if d.kind == "enum" => {
                    let miss: Vec<&(String, Vec<Tree>)> = d.items.iter().filter(|x| !covered.contains(&x.0)).collect();
                    let arms = miss.iter().map(|(n, ts)| {
                        let c = rf(&d.hash, Some(n));
                        let pat = if ts.is_empty() {
                            c
                        } else {
                            let mut v = vec![c];
                            v.extend(ts.iter().map(|_| s("_")));
                            list(v)
                        };
                        list(vec![pat, hole()])
                    }).collect();
                    (miss.iter().map(|x| x.0.clone()).collect(), arms)
                }
                Some(_) => {
                    if covered.iter().any(|c| c == "*") {
                        (vec![], vec![])
                    } else {
                        (vec!["*".to_string()], vec![list(vec![s("_"), hole()])])
                    }
                }
                None if t.is("bool") => {
                    let miss: Vec<String> = ["true", "false"].iter().filter(|n| !covered.iter().any(|c| c == *n)).map(|n| n.to_string()).collect();
                    let arms = miss.iter().map(|n| list(vec![s(n), hole()])).collect();
                    (miss, arms)
                }
                None if matches!(t, Tree::Var(_)) => (vec![], vec![]),
                None => (vec!["_".to_string()], vec![list(vec![s("_"), hole()])]),
            };
            if !missing.is_empty() {
                let at = self.at(p);
                let ops = arms.into_iter().enumerate().map(|(j, a)| list(vec![s("insert"), at.clone(), int(e.len() + j), a])).collect();
                self.d("E-TYPE-MATCH-MISSING", p, "match is not exhaustive",
                       Dg::new().found(list(missing.iter().map(|n| s(n)).collect())).fix("add the missing arms", ops));
            }
        }
        rt.unwrap_or_else(|| s("never"))
    }

    fn pat(&mut self, pt: &Tree, p: P, t: &Tree, env: &Env) -> (Env, Vec<usize>, Cov) {
        if let Some(n) = pt.s().filter(|n| !n.contains('.')) {
            if n == "_" {
                if !self.spec && self.univ(t) == "lin" {
                    let f = self.untype(t);
                    self.d("E-LIN-UNUSED", p, "a wildcard would discard a linear value", Dg::new().found(f));
                }
                return (env.clone(), vec![], Cov::All);
            }
            if n == "true" || n == "false" {
                if !self.unify(t, &s("bool")) {
                    self.mismatch(p, t, &s("bool"), "type mismatch");
                }
                return (env.clone(), vec![], Cov::Name(n.to_string()));
            }
            let (env2, vid) = self.declare(pt, t, p, env, false);
            return (env2, vec![vid], Cov::All);
        }
        if matches!(pt, Tree::Int(_)) {
            let x = self.prune(t);
            let ok = matches!(x, Tree::Var(_)) || x.s().map_or(false, |n| is_int_ty(n) || n == "int");
            if !ok {
                self.mismatch(p, t, &s("integer-literal"), "type mismatch");
            }
            return (env.clone(), vec![], Cov::Partial);
        }
        let (head, subs, hp): (Tree, Vec<(usize, Tree)>, Path) = if pt.is_list() {
            (pt.at(0).clone(), pt.items().iter().cloned().enumerate().skip(1).collect(), pj(p, &[0]))
        } else {
            (pt.clone(), vec![], p.to_vec())
        };
        let known = head.rf().map(|r| self.decl(&r.hash).is_some());
        let c = match known {
            None => {
                self.unbound(&head, &hp, env, "constructor");
                None
            }
            Some(false) => {
                self.d("E-TYPE-NOT-A-TYPE", &hp, "a pattern needs a type constructor", Dg::new().found(head.clone()));
                None
            }
            Some(true) => self.ctor(&head, &hp),
        };
        let (mut params, mut ret) = match c {
            Some((params, ret, _)) => (params, ret),
            None => {
                // bind the variables of the sub-patterns so that the arm body does not cascade
                let (mut env, mut ids) = (env.clone(), vec![]);
                for (i, sp) in &subs {
                    let tv = self.fresh();
                    let (e2, more, _) = self.pat(sp, &pj(p, &[*i]), &tv, &env);
                    env = e2;
                    ids.extend(more);
                }
                return (env, ids, Cov::Partial);
            }
        };
        if self.spec {
            params = params.iter().map(|x| self.sn(x)).collect();
            ret = self.sn(&ret);
        }
        if !self.unify(t, &ret) {
            self.mismatch(p, t, &ret, "pattern does not match the type of the scrutinee");
        }
        if params.len() != subs.len() {
            self.d("E-TYPE-ARITY", p, "wrong number of sub-patterns", Dg::new().exp(int(params.len())).found(int(subs.len())));
            return (env.clone(), vec![], Cov::Partial);
        }
        let (mut env, mut ids, mut total) = (env.clone(), vec![], true);
        for ((i, sp), ft) in subs.iter().zip(params.iter()) {
            let (e2, more, cov) = self.pat(sp, &pj(p, &[*i]), ft, &env);
            env = e2;
            ids.extend(more);
            total = total && cov == Cov::All;
        }
        let member = head.rf().and_then(|r| r.member.clone()).filter(|m| !m.is_empty()).unwrap_or_else(|| "*".to_string());
        (env, ids, if total { Cov::Name(member) } else { Cov::Partial })
    }

    // ---- proof forms (typed, not verified) ----
    fn f_assert(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        let old = std::mem::replace(&mut self.spec, true);
        self.check(e.at(1), &pj(p, &[1]), env, &s("bool"), false);
        self.spec = old;
        if e.head() == Some("admit") {
            self.eff(s("admit"), p);
        }
        s("unit")
    }

    fn f_unfold(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        let c = e.at(1);
        let h = if c.is_list() && c.len() > 0 { Some(c.at(0)) } else { None };
        let ok = match h {
            Some(Tree::Ref(r)) if r.member.is_none() => self.obj_kind(&r.hash).as_deref() == Some("defspec"),
            Some(x) if env.is_self(x) => self.kind == "defspec",
            _ => false,
        };
        if !ok {
            self.d("E-PROOF-UNFOLD", &pj(p, &[1]), "unfold needs a call of a defspec function", Dg::new().exp(st("(unfold (spec-function args...))")));
        }
        let old = std::mem::replace(&mut self.spec, true);
        self.infer(c, &pj(p, &[1]), env, None, false);
        self.spec = old;
        s("unit")
    }

    fn f_use(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        let h = e.at(1);
        let mut sig: Option<Rc<Sig>> = None;
        match h {
            Tree::Ref(r) if r.member.is_none() => {
                if self.obj_kind(&r.hash).as_deref() == Some("deflemma") {
                    sig = Some(sig_of(self.store, &r.hash));
                }
            }
            x if env.is_self(x) && self.kind == "deflemma" => {
                sig = self.self_sig.clone();
                if !sig.as_ref().map_or(true, |x| x.dec) {
                    let fx = list(vec![s("set-field"), self.at(&[]), kw(":dec"), list(vec![list(vec![s("hole")])])]);
                    self.d("E-TERM-NO-DEC", p, "a lemma that uses itself needs a :dec measure", Dg::new().fix("add a measure", vec![fx]));
                }
            }
            _ => {}
        }
        let old = std::mem::replace(&mut self.spec, true);
        match sig {
            None => {
                self.d("E-PROOF-USE", &pj(p, &[1]), "use needs a lemma", Dg::new().exp(st("(use lemma args...)")));
                for i in 2..e.len() {
                    self.infer(e.at(i), &pj(p, &[i]), env, None, false);
                }
            }
            Some(sig) => {
                let c = self.inst_sig(&sig, Target::Value);
                self.call(e, p, env, None, Some(c), 1);
            }
        }
        self.spec = old;
        s("unit")
    }

    fn binders(&mut self, bs: &Tree, p: P, env: &Env) -> Env {
        let mut env = env.clone();
        for (i, b) in bs.items().iter().enumerate() {
            let t0 = self.ty(b.at(1), &pj(p, &[i, 1]), &env);
            let t = self.sn(&t0);
            let (e2, _) = self.declare(b.at(0), &t, &pj(p, &[i, 0]), &env, true);
            env = e2;
        }
        env
    }

    fn f_intro(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        let old = std::mem::replace(&mut self.spec, true);
        let env2 = self.binders(e.at(1), &pj(p, &[1]), env);
        self.check(e.at(2), &pj(p, &[2]), &env2, &s("unit"), false);
        self.spec = old;
        s("unit")
    }

    fn f_quant(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        if !self.spec {
            self.d("E-TYPE-SPEC-IN-CODE", p, &format!("{} is only allowed in specifications", e.head().unwrap_or("")), Dg::new());
        }
        let old = std::mem::replace(&mut self.spec, true);
        let env2 = self.binders(e.at(1), &pj(p, &[1]), env);
        self.check(e.at(2), &pj(p, &[2]), &env2, &s("bool"), false);
        self.spec = old;
        s("bool")
    }

    fn f_obtain(&mut self, e: &Tree, p: P, env: &Env, hint: Option<&Tree>, tail: bool) -> Tree {
        let old = std::mem::replace(&mut self.spec, true);
        let env2 = self.binders(e.at(1), &pj(p, &[1]), env);
        self.check(e.at(2), &pj(p, &[2]), env, &s("bool"), false);
        self.spec = old;
        self.infer(e.at(3), &pj(p, &[3]), &env2, hint, tail)
    }

    fn f_inst(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        let old = std::mem::replace(&mut self.spec, true);
        for i in 1..e.len() {
            self.infer(e.at(i), &pj(p, &[i]), env, None, false);
        }
        self.spec = old;
        s("unit")
    }

    fn f_rgn(&mut self, e: &Tree, p: P, env: &Env) -> Tree {
        match self.callee(e, p, env) {
            Some(c) => self.fn_type(&c.params, &c.ret, &c.effs),
            None => self.fresh(),
        }
    }

    // ---- definitions ----
    pub fn run(mut self) -> Checker<'a> {
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.definition()));
        if let Err(e) = r {
            let msg = e.downcast_ref::<String>().cloned().or_else(|| e.downcast_ref::<&str>().map(|x| x.to_string())).unwrap_or_default();
            self.d("E-INTERNAL", &[], &format!("checker failure: {}", msg), Dg::new());
        }
        let types: HashMap<Path, Tree> = self.types.iter().map(|(p, t)| (p.clone(), self.untype(t))).collect();
        self.types = types;
        let vt: HashMap<Path, Tree> = self.vartys.iter().map(|(p, t)| (p.clone(), self.untype(t))).collect();
        self.vartys = vt;
        let calls: HashMap<Path, CallRec> = self.calls.iter().map(|(p, c)| {
            (p.clone(), CallRec {
                target: c.target.clone(),
                params: c.params.iter().map(|x| self.untype(x)).collect(),
                ret: self.untype(&c.ret),
                effs: c.effs.iter().map(|x| self.untype(x)).collect(),
                rgns: c.rgns.iter().map(|x| self.untype(x)).collect(),
                gens: c.gens.iter().map(|x| self.untype(x)).collect(),
            })
        }).collect();
        self.calls = calls;
        let fvals: HashMap<Path, CallRec> = self.fvals.iter().map(|(p, c)| {
            (p.clone(), CallRec {
                target: c.target.clone(),
                params: c.params.iter().map(|x| self.untype(x)).collect(),
                ret: self.untype(&c.ret),
                effs: c.effs.iter().map(|x| self.untype(x)).collect(),
                rgns: c.rgns.iter().map(|x| self.untype(x)).collect(),
                gens: c.gens.iter().map(|x| self.untype(x)).collect(),
            })
        }).collect();
        self.fvals = fvals;
        self
    }

    pub fn finish(self) -> Checked {
        Checked {
            status: self.status(),
            vars: self.vars.iter().map(|v| (v.name.clone(), v.univ.clone(), self.untype(&v.ty))).collect(),
            diags: self.diags,
            types: self.types,
            ctxs: self.ctxs,
            calls: self.calls,
            fvals: self.fvals,
            vartys: self.vartys,
        }
    }

    fn definition(&mut self) {
        let mut env = Env::default().with(&self.name.clone(), Bind::SelfDef);
        let fld = |f: &Fields, k: &str| f.get(k).map(|(v, i)| (v.clone(), i));
        if let Some((v, _)) = fld(&self.f, ":rgn") {
            for r in v.items() {
                env = env.with(r.s().unwrap_or(""), Bind::Rgn("param"));
            }
        }
        if let Some((v, _)) = fld(&self.f, ":gen") {
            for g in v.items() {
                let n = g.at(0).s().unwrap_or("").to_string();
                env = env.with(&n, Bind::Ty);
                self.tyuniv.insert(n, g.at(1).s().unwrap_or("val").to_string());
            }
        }
        if self.kind == "deftype" {
            return self.deftype(&env);
        }
        self.self_sig = Some(sig_of(self.store, &self.root));
        let speckind = self.kind == "defspec" || self.kind == "deflemma";
        self.spec = speckind;
        let mut penv = env.clone();
        let mut pids = vec![];
        if let Some((v, i)) = fld(&self.f, ":in") {
            for (j, prm) in v.items().iter().enumerate() {
                let t = self.ty(prm.at(1), &[i, j, 1], &env);
                let (e2, vid) = self.declare(prm.at(0), &t, &[i, j, 0], &penv, false);
                penv = e2;
                pids.push(vid);
            }
        }
        let out_f = fld(&self.f, ":out");
        let mut out = s("unit");
        if let Some((v, i)) = &out_f {
            out = self.ty(v.at(1), &[*i, 1], &env);
        }
        let mut declared = vec![];
        if let Some((v, i)) = fld(&self.f, ":eff") {
            for (j, x) in v.items().iter().enumerate() {
                declared.push(self.ef(x, &[i, j], &env));
            }
        }
        let old = std::mem::replace(&mut self.spec, true);
        if let Some((v, i)) = fld(&self.f, ":pre") {
            self.check(&v, &[i], &penv, &s("bool"), false);
        }
        if let Some((v, i)) = fld(&self.f, ":dec") {
            for (j, m) in v.items().iter().enumerate() {
                self.check(m, &[i, j], &penv, &s("int"), false);
            }
        }
        self.spec = old;
        if let Some((v, i)) = fld(&self.f, ":body") {
            let want = if speckind { self.sn(&out) } else { out.clone() };
            let got = self.check(&v, &[i], &penv, &want, false);
            // never meets every type in unify; but a function of type never must not come back
            let got = self.prune(&got);
            if want.is("never") && !got.is("never") && !matches!(got, Tree::Var(_)) {
                self.mismatch(&[i], &want, &got, "type mismatch");
            }
            self.close(&pids);
        }
        if let Some((v, i)) = fld(&self.f, ":post") {
            let old = std::mem::replace(&mut self.spec, true);
            let mut oenv = penv.clone();
            if let Some((o, oi)) = &out_f {
                oenv = self.declare(o.at(0), &out, &[*oi, 0], &penv, false).0;
            }
            self.check(&v, &[i], &oenv, &s("bool"), false);
            self.spec = old;
        }
        if speckind {
            for (ef, o) in self.effs.clone() {
                let f = self.untype(&ef);
                self.d("E-EFF-SPEC", &o, &format!("a {} must be pure and total", self.kind), Dg::new().found(f));
            }
        } else if self.kind == "defn" {
            self.effects(declared);
        }
    }

    fn effects(&mut self, declared: Vec<Tree>) {
        let mut actual: Vec<(Tree, Path)> = vec![];
        for (ef, o) in &self.effs {
            let r = self.resolve(ef);
            if !actual.iter().any(|x| x.0 == r) {
                actual.push((r, o.clone()));
            }
        }
        let dset: Vec<Tree> = declared.iter().map(|x| self.resolve(x)).collect();
        let epath = vec![self.f.get(":eff").map_or(0, |x| x.1)];
        let missing: Vec<(Tree, Path)> = actual.iter().filter(|x| !dset.contains(&x.0)).cloned().collect();
        if !missing.is_empty() {
            let mut all = dset.clone();
            all.extend(actual.iter().map(|x| x.0.clone()));
            let full = self.untype(&mkset(all));
            let dtree = self.untype(&mkset(dset.clone()));
            for (x, o) in missing {
                let (f, at) = (self.untype(&x), self.at(&[]));
                self.d("E-EFF-UNDECLARED", &o, "effect is not declared in :eff",
                       Dg::new().exp(dtree.clone()).found(f).rel(&epath).fix("declare the effect", vec![list(vec![s("set-field"), at, kw(":eff"), full.clone()])]));
            }
        }
        let unused: Vec<Tree> = dset.iter().filter(|x| !actual.iter().any(|a| a.0 == **x)).cloned().collect();
        if !unused.is_empty() && self.holes == 0 && self.errors().is_empty() {
            let keep = list(dset.iter().filter(|x| actual.iter().any(|a| a.0 == **x)).map(|x| self.untype(x)).collect());
            let (f, at) = (list(unused.iter().map(|x| self.untype(x)).collect()), self.at(&[]));
            self.d("W-EFF-UNUSED", &epath, "declared effects never happen",
                   Dg::new().sev("warning").found(f).fix("remove them", vec![list(vec![s("set-field"), at, kw(":eff"), keep])]));
        }
    }

    fn deftype(&mut self, env: &Env) {
        let (body, i) = match self.f.get(":body") {
            Some((b, i)) => (b.clone(), i),
            None => return,
        };
        if body.head() == Some("->") {
            // a name for a function type: the type must be whole without the name
            let ty = self.ty(&body, &[i], env);
            fn names(t: &Tree, root: &str) -> bool {
                t.rf().map_or(false, |r| r.hash == root) || t.items().iter().any(|x| names(x, root))
            }
            if names(&ty, &self.root.clone()) {
                self.d("E-TYPE-CYCLE", &[i], "a name for a function type cannot be used in that type", Dg::new());
            }
            return;
        }
        let mut worst = "val".to_string();
        for (j, item) in body.items().iter().enumerate().skip(1) {
            for (k, t) in item.items().iter().enumerate().skip(1) {
                let ty = self.ty(t, &[i, j, k], env);
                // a value of the type inside a value of the type, with no reference between: its size would be infinite
                if self.holds(&ty, &self.root.clone(), &mut vec![]) {
                    let fx = list(vec![s("wrap"), self.at(&[i, j, k]), list(vec![s("own"), s("_")])]);
                    self.d("E-TYPE-INFINITE", &[i, j, k], "the type holds itself with no reference between: its size would be infinite",
                           Dg::new().found(t.clone()).fix("put it behind own", vec![fx]));
                }
                let u = self.univ_in(&ty, &mut vec![self.root.clone()]);
                if ord(&u) > ord(&worst) {
                    worst = u;
                }
            }
        }
        if let Some((u, ui)) = self.f.get(":univ").map(|(u, i)| (u.clone(), i)) {
            if ord(u.s().unwrap_or("")) < ord(&worst) {
                let at = self.at(&[ui]);
                self.d("E-LIN-UNIVERSE", &[ui], &format!("the type contains {} fields", worst),
                       Dg::new().exp(s(&worst)).found(u).fix(&format!("declare it {}", worst), vec![list(vec![s("replace"), at, s(&worst)])]));
            }
        }
    }
}
