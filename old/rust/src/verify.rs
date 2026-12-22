//! Proof checking: obligations are generated from a checked definition and discharged in the
//! decidable fragment (linear integer arithmetic, equality with uninterpreted functions,
//! boolean structure, if).
//!
//! Trusted: the obligation generator (Vc), the case-splitting driver (Solver::refute and what it
//! calls directly) and the certificate checkers (check_farkas, check_leaf).
//! Not trusted: the search for certificates (fm, leaf). Every certificate found is re-checked.
use crate::check::{decl_of, Checked, Target};
use crate::ops::Session;
use crate::schema::int_range;
use crate::store::Store;
use crate::tree::*;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

// ---- terms and formulas ----------------------------------------------------------

/// k + sum(coeff * atom), atoms sorted, coefficients non-zero
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Lin {
    k: i128,
    t: Vec<(usize, i128)>,
}

impl Lin {
    fn c(k: i128) -> Lin {
        Lin { k, t: vec![] }
    }
    fn atom(a: usize) -> Lin {
        Lin { k: 0, t: vec![(a, 1)] }
    }
    fn konst(&self) -> Option<i128> {
        if self.t.is_empty() { Some(self.k) } else { None }
    }
    /// self + m * o
    fn add(&self, o: &Lin, m: i128) -> Option<Lin> {
        let mut t = Vec::with_capacity(self.t.len() + o.t.len());
        let (mut i, mut j) = (0, 0);
        while i < self.t.len() || j < o.t.len() {
            let (a, c) = if j == o.t.len() || (i < self.t.len() && self.t[i].0 < o.t[j].0) {
                i += 1;
                self.t[i - 1]
            } else if i == self.t.len() || o.t[j].0 < self.t[i].0 {
                j += 1;
                (o.t[j - 1].0, o.t[j - 1].1.checked_mul(m)?)
            } else {
                i += 1;
                j += 1;
                (self.t[i - 1].0, self.t[i - 1].1.checked_add(o.t[j - 1].1.checked_mul(m)?)?)
            };
            if c != 0 {
                t.push((a, c));
            }
        }
        Some(Lin { k: self.k.checked_add(o.k.checked_mul(m)?)?, t })
    }
    fn scale(&self, m: i128) -> Option<Lin> {
        Lin::c(0).add(self, m)
    }
    fn plus(&self, k: i128) -> Lin {
        Lin { k: self.k.checked_add(k).expect("integer too large for the prover"), t: self.t.clone() }
    }
    fn sub(&self, o: &Lin) -> Lin {
        self.add(o, -1).expect("integer too large for the prover")
    }
    fn neg(&self) -> Lin {
        self.scale(-1).expect("integer too large for the prover")
    }
    fn coef(&self, a: usize) -> i128 {
        self.t.iter().find(|x| x.0 == a).map_or(0, |x| x.1)
    }
}

#[derive(Clone, PartialEq, Debug)]
pub enum F {
    T,
    False,
    /// lin <= 0
    Le(Lin),
    /// lin = 0
    Eq(Lin),
    And(Vec<F>),
    Or(Vec<F>),
}

fn le(l: Lin) -> F {
    match l.konst() {
        Some(k) => if k <= 0 { F::T } else { F::False },
        None => F::Le(l),
    }
}
fn eq(l: Lin) -> F {
    match l.konst() {
        Some(k) => if k == 0 { F::T } else { F::False },
        None => F::Eq(l),
    }
}
fn and(v: Vec<F>) -> F {
    let mut out = vec![];
    for f in v {
        match f {
            F::T => {}
            F::False => return F::False,
            F::And(w) => out.extend(w),
            f => out.push(f),
        }
    }
    if out.len() == 1 { out.pop().unwrap() } else if out.is_empty() { F::T } else { F::And(out) }
}
fn or(v: Vec<F>) -> F {
    let mut out = vec![];
    for f in v {
        match f {
            F::False => {}
            F::T => return F::T,
            F::Or(w) => out.extend(w),
            f => out.push(f),
        }
    }
    if out.len() == 1 { out.pop().unwrap() } else if out.is_empty() { F::False } else { F::Or(out) }
}
/// Negation, pushed down to the atoms (integers: not (l <= 0) is 1 - l <= 0).
fn neg(f: &F) -> F {
    match f {
        F::T => F::False,
        F::False => F::T,
        F::Le(l) => le(l.neg().plus(1)),
        F::Eq(l) => or(vec![le(l.plus(1)), le(l.neg().plus(1))]),
        F::And(v) => or(v.iter().map(neg).collect()),
        F::Or(v) => and(v.iter().map(neg).collect()),
    }
}
fn lt(a: &Lin, b: &Lin) -> F {
    le(a.sub(b).plus(1))
}
fn leq(a: &Lin, b: &Lin) -> F {
    le(a.sub(b))
}
fn iff(a: &F, b: &F) -> F {
    or(vec![and(vec![a.clone(), b.clone()]), and(vec![neg(a), neg(b)])])
}
fn f_atoms(f: &F, out: &mut HashSet<usize>) {
    match f {
        F::Le(l) | F::Eq(l) => out.extend(l.t.iter().map(|x| x.0)),
        F::And(v) | F::Or(v) => v.iter().for_each(|x| f_atoms(x, out)),
        _ => {}
    }
}

/// Atoms are variables (no arguments) and applications of uninterpreted functions.
#[derive(Default)]
struct Atoms {
    apps: Vec<(String, Vec<Lin>)>,
    disp: Vec<Tree>,
    index: HashMap<(String, Vec<Lin>), usize>,
}

impl Atoms {
    fn app(&mut self, key: &str, args: Vec<Lin>, disp: Tree) -> usize {
        let k = (key.to_string(), args);
        if let Some(i) = self.index.get(&k) {
            return *i;
        }
        self.apps.push(k.clone());
        self.disp.push(disp);
        self.index.insert(k, self.apps.len() - 1);
        self.apps.len() - 1
    }
    fn fresh(&mut self, disp: Tree) -> usize {
        let key = format!("?{}", self.apps.len());
        self.app(&key, vec![], disp)
    }
    /// add the atoms that occur in arguments, transitively
    fn close(&self, set: &mut HashSet<usize>) {
        let mut todo: Vec<usize> = set.iter().cloned().collect();
        while let Some(a) = todo.pop() {
            for l in &self.apps[a].1 {
                for (b, _) in &l.t {
                    if set.insert(*b) {
                        todo.push(*b);
                    }
                }
            }
        }
    }
    fn show_lin(&self, l: &Lin) -> Tree {
        let mut v: Vec<Tree> = l.t.iter().map(|(a, c)| if *c == 1 { self.disp[*a].clone() } else { list(vec![sym("*"), Tree::Int(*c), self.disp[*a].clone()]) }).collect();
        if l.k != 0 || v.is_empty() {
            v.push(Tree::Int(l.k));
        }
        if v.len() == 1 { v.pop().unwrap() } else { let mut o = vec![sym("+")]; o.extend(v); list(o) }
    }
    fn show_rel(&self, op: &str, l: &Lin) -> Tree {
        // positive terms on the left, negative on the right
        let (mut a, mut b) = (Lin::c(0), Lin::c(0));
        for (x, c) in &l.t {
            if *c > 0 { a.t.push((*x, *c)) } else { b.t.push((*x, -*c)) }
        }
        if l.k > 0 { a.k = l.k } else { b.k = -l.k }
        list(vec![sym(op), self.show_lin(&a), self.show_lin(&b)])
    }
    fn show(&self, f: &F) -> Tree {
        match f {
            F::T => sym("true"),
            F::False => sym("false"),
            F::Le(l) => self.show_rel("<=", l),
            F::Eq(l) => self.show_rel("=", l),
            F::And(v) | F::Or(v) => {
                let mut o = vec![sym(if matches!(f, F::And(_)) { "and" } else { "or" })];
                o.extend(v.iter().map(|x| self.show(x)));
                list(o)
            }
        }
    }
}

// ---- certificates and their checkers (trusted) -------------------------------------

#[derive(Clone, Debug)]
struct Con {
    l: Lin,
    eq: bool,
}
/// multipliers for the constraints: their weighted sum is "positive constant <= 0"
type Farkas = Vec<(usize, i128)>;
/// atoms a and b are applications of one function with provably equal arguments
struct Cong {
    a: usize,
    b: usize,
    /// per argument: None if syntactically equal, else refutations of "less" and "greater"
    args: Vec<Option<(Farkas, Farkas)>>,
}
struct LeafCert {
    steps: Vec<Cong>,
    fin: Farkas,
}

fn check_farkas(cons: &[Con], f: &Farkas) -> bool {
    let mut sum = Lin::c(0);
    for (i, m) in f {
        let c = match cons.get(*i) {
            Some(c) => c,
            None => return false,
        };
        if !c.eq && *m < 0 {
            return false;
        }
        sum = match sum.add(&c.l, *m) {
            Some(s) => s,
            None => return false,
        };
    }
    sum.t.is_empty() && sum.k > 0
}

fn with(cons: &[Con], l: Lin) -> Vec<Con> {
    let mut v = cons.to_vec();
    v.push(Con { l, eq: false });
    v
}

fn check_leaf(atoms: &Atoms, cons: &[Con], cert: &LeafCert) -> bool {
    let mut cons = cons.to_vec();
    for st in &cert.steps {
        let (fa, fb) = match (atoms.apps.get(st.a), atoms.apps.get(st.b)) {
            (Some(x), Some(y)) => (x, y),
            _ => return false,
        };
        if fa.0 != fb.0 || fa.1.len() != fb.1.len() || fa.1.len() != st.args.len() || fa.1.is_empty() {
            return false;
        }
        for ((x, y), c) in fa.1.iter().zip(fb.1.iter()).zip(st.args.iter()) {
            let d = match x.add(y, -1) {
                Some(d) => d,
                None => return false,
            };
            match c {
                None => {
                    if d != Lin::c(0) {
                        return false;
                    }
                }
                Some((less, greater)) => {
                    // x < y is d + 1 <= 0; x > y is 1 - d <= 0
                    if !check_farkas(&with(&cons, d.plus(1)), less) || !check_farkas(&with(&cons, d.neg().plus(1)), greater) {
                        return false;
                    }
                }
            }
        }
        cons.push(Con { l: Lin::atom(st.a).sub(&Lin::atom(st.b)), eq: true });
    }
    check_farkas(&cons, &cert.fin)
}

// ---- search for certificates (not trusted) -----------------------------------------

struct Row {
    l: Lin,
    eq: bool,
    /// combination of the input constraints that gives this row
    why: Lin,
}

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn comb(a: &Row, ma: i128, b: &Row, mb: i128) -> Option<Row> {
    let mut l = a.l.scale(ma)?.add(&b.l, mb)?;
    let mut why = a.why.scale(ma)?.add(&b.why, mb)?;
    let mut g = l.k;
    for (_, c) in l.t.iter().chain(why.t.iter()) {
        g = gcd(g, *c);
    }
    if g > 1 {
        l.k /= g;
        l.t.iter_mut().for_each(|x| x.1 /= g);
        why.t.iter_mut().for_each(|x| x.1 /= g);
    }
    Some(Row { l, eq: a.eq && b.eq, why })
}

const MAX_ROWS: usize = 1500;

/// Fourier-Motzkin elimination over the rationals; Some(multipliers) if the constraints contradict.
fn fm(cons: &[Con]) -> Option<Farkas> {
    let mut rows: Vec<Row> = cons.iter().enumerate().map(|(i, c)| Row { l: c.l.clone(), eq: c.eq, why: Lin { k: 0, t: vec![(i, 1)] } }).collect();
    loop {
        // constant rows: contradiction or nothing
        let mut i = 0;
        while i < rows.len() {
            if rows[i].l.t.is_empty() {
                let r = rows.swap_remove(i);
                if r.eq && r.l.k != 0 {
                    return Some(if r.l.k > 0 { r.why.t } else { r.why.neg().t });
                }
                if !r.eq && r.l.k > 0 {
                    return Some(r.why.t);
                }
            } else {
                i += 1;
            }
        }
        if rows.is_empty() {
            return None;
        }
        if let Some(i) = rows.iter().position(|r| r.eq) {
            // substitute an equality away
            let e = rows.swap_remove(i);
            let (x, a) = e.l.t[0];
            for r in rows.iter_mut() {
                let b = r.l.coef(x);
                if b != 0 {
                    *r = comb(r, a.abs(), &e, (-b).checked_mul(a.signum())?)?;
                }
            }
            continue;
        }
        // eliminate the variable that creates the fewest rows
        let mut count: HashMap<usize, (usize, usize)> = HashMap::new();
        for r in &rows {
            for (x, c) in &r.l.t {
                let e = count.entry(*x).or_insert((0, 0));
                if *c > 0 { e.0 += 1 } else { e.1 += 1 }
            }
        }
        let (x, _) = count.iter().min_by_key(|(x, (p, n))| (p * n, **x))?;
        let x = *x;
        let (with_x, mut rest): (Vec<Row>, Vec<Row>) = rows.into_iter().partition(|r| r.l.coef(x) != 0);
        let mut seen: HashSet<Lin> = rest.iter().map(|r| r.l.clone()).collect();
        for p in with_x.iter().filter(|r| r.l.coef(x) > 0) {
            for n in with_x.iter().filter(|r| r.l.coef(x) < 0) {
                let r = comb(p, -n.l.coef(x), n, p.l.coef(x))?;
                if seen.insert(r.l.clone()) {
                    rest.push(r);
                }
            }
        }
        if rest.len() > MAX_ROWS {
            return None;
        }
        rows = rest;
    }
}

/// Contradiction of a conjunction, using congruence of function applications where needed.
fn leaf(atoms: &Atoms, cons: &[Con]) -> Option<LeafCert> {
    let mut cons = cons.to_vec();
    let mut steps: Vec<Cong> = vec![];
    let mut merged: HashSet<(usize, usize)> = HashSet::new();
    loop {
        if let Some(fin) = fm(&cons) {
            return Some(LeafCert { steps, fin });
        }
        let mut set = HashSet::new();
        for c in &cons {
            set.extend(c.l.t.iter().map(|x| x.0));
        }
        atoms.close(&mut set);
        let mut apps: Vec<usize> = set.into_iter().filter(|a| !atoms.apps[*a].1.is_empty()).collect();
        apps.sort();
        let mut found = None;
        'pairs: for (i, a) in apps.iter().enumerate() {
            for b in &apps[i + 1..] {
                let (fa, fb) = (&atoms.apps[*a], &atoms.apps[*b]);
                if fa.0 != fb.0 || fa.1.len() != fb.1.len() || merged.contains(&(*a, *b)) {
                    continue;
                }
                let mut args = vec![];
                for (x, y) in fa.1.iter().zip(fb.1.iter()) {
                    let d = match x.add(y, -1) {
                        Some(d) => d,
                        None => continue 'pairs,
                    };
                    if d == Lin::c(0) {
                        args.push(None);
                        continue;
                    }
                    let less = match fm(&with(&cons, d.plus(1))) {
                        Some(f) => f,
                        None => continue 'pairs,
                    };
                    match fm(&with(&cons, d.neg().plus(1))) {
                        Some(greater) => args.push(Some((less, greater))),
                        None => continue 'pairs,
                    }
                }
                found = Some(Cong { a: *a, b: *b, args });
                break 'pairs;
            }
        }
        let st = found?;
        merged.insert((st.a, st.b));
        cons.push(Con { l: Lin::atom(st.a).sub(&Lin::atom(st.b)), eq: true });
        steps.push(st);
    }
}

// ---- the driver: case splitting (trusted) -------------------------------------------

struct Solver<'a> {
    atoms: &'a Atoms,
    budget: usize,
}

impl<'a> Solver<'a> {
    /// true: a trivial contradiction
    fn absorb(&mut self, f: F, cons: &mut Vec<Con>, ors: &mut Vec<Vec<F>>) -> bool {
        match f {
            F::T => false,
            F::False => true,
            F::Le(l) => {
                cons.push(Con { l, eq: false });
                false
            }
            F::Eq(l) => {
                cons.push(Con { l, eq: true });
                false
            }
            F::And(v) => {
                for x in v {
                    if self.absorb(x, cons, ors) {
                        return true;
                    }
                }
                false
            }
            F::Or(v) => {
                ors.push(v);
                false
            }
        }
    }
    fn contradiction(&self, cons: &[Con]) -> bool {
        fm(cons).map_or(false, |f| check_farkas(cons, &f))
    }
    /// the literals at the top of a disjunct already contradict the constraints
    fn dead(&self, d: &F, cons: &[Con]) -> bool {
        let mut c2 = cons.to_vec();
        let n = c2.len();
        let lits: Vec<&F> = match d {
            F::And(v) => v.iter().collect(),
            x => vec![x],
        };
        for x in lits {
            match x {
                F::False => return true,
                F::Le(l) => c2.push(Con { l: l.clone(), eq: false }),
                F::Eq(l) => c2.push(Con { l: l.clone(), eq: true }),
                _ => {}
            }
        }
        c2.len() > n && self.contradiction(&c2)
    }
    /// Are the formulas together unsatisfiable?
    fn refute(&mut self, todo: Vec<F>, mut cons: Vec<Con>, mut ors: Vec<Vec<F>>) -> bool {
        for f in todo {
            if self.absorb(f, &mut cons, &mut ors) {
                return true;
            }
        }
        loop {
            if self.contradiction(&cons) {
                return true;
            }
            let (mut changed, mut i) = (false, 0);
            while i < ors.len() {
                let before = ors[i].len();
                let keep: Vec<F> = std::mem::take(&mut ors[i]).into_iter().filter(|d| !self.dead(d, &cons)).collect();
                if keep.is_empty() {
                    return true;
                }
                if keep.len() == 1 {
                    ors.swap_remove(i);
                    if self.absorb(keep.into_iter().next().unwrap(), &mut cons, &mut ors) {
                        return true;
                    }
                    changed = true;
                    continue;
                }
                changed = changed || keep.len() < before;
                ors[i] = keep;
                i += 1;
            }
            if !changed {
                break;
            }
        }
        if self.budget == 0 {
            return false;
        }
        self.budget -= 1;
        if let Some(cert) = leaf(self.atoms, &cons) {
            if check_leaf(self.atoms, &cons, &cert) {
                return true;
            }
        }
        if ors.is_empty() {
            return false;
        }
        let i = (0..ors.len()).min_by_key(|i| ors[*i].len()).unwrap();
        let ds = ors.swap_remove(i);
        for d in ds {
            if !self.refute(vec![d], cons.clone(), ors.clone()) {
                return false;
            }
        }
        true
    }
}

// ---- obligations ---------------------------------------------------------------------

pub struct Proof {
    pub verified: bool,
    pub total: usize,
    pub proved_n: usize,
    pub diags: Vec<Tree>,
    /// run-time check sites and call sites whose obligation is proved, assuming :pre
    /// (empty when something they rest on is not proved)
    pub proved: HashSet<Path>,
}

#[derive(Clone, Debug)]
enum V {
    I(Lin),
    B(F),
    /// a value the prover does not reason about (floating point)
    X(Lin),
}

#[derive(Clone)]
enum Slot {
    Val(V),
    /// a borrow: the value behind it, if it cannot change
    Ptr(Option<V>),
    /// a uniquely borrowed array: its identity (and so its length) is fixed, its elements are not
    Arr(V),
}

struct LoopCx {
    vars: Vec<String>,
    inv: Option<Tree>,
    dec: Option<Tree>,
    dec0: Vec<Lin>,
}

const SITES: &[&str] = &["overflow", "bounds", "div", "cast", "pre"];
const U64MAX: i128 = 18446744073709551615;

struct Vc<'a> {
    store: &'a Store,
    ck: Rc<Checked>,
    hash: String,
    tree: Tree,
    /// direct dependencies: can their contracts be relied on
    deps: HashMap<String, bool>,
    atoms: Atoms,
    hyps: Vec<F>,
    env: Vec<(String, Slot)>,
    spec: bool,
    /// evaluating this definition (paths are valid), not a contract of another one
    own: bool,
    in_body: bool,
    cur: (String, String),
    loops: Vec<LoopCx>,
    dec0: Option<Vec<Lin>>,
    total: usize,
    proved_n: usize,
    diags: Vec<Tree>,
    proved: HashSet<Path>,
    admits: bool,
    shaky: bool,
    /// the products of two unknowns made so far: the atom and its two factors
    prods: Vec<(usize, Lin, Lin)>,
}

fn mut_arr(t: &Tree) -> bool {
    t.head() == Some("&!") && t.at(2).head() == Some("arr")
}

fn unit() -> V {
    V::I(Lin::c(0))
}

impl<'a> Vc<'a> {
    // ---- facts and goals ----
    /// What holds of products of two unknowns, whatever they are (multiplication is not linear, so the solver
    /// does not know it): x·y ≥ 0 for x, y ≥ 0, and for two products with a factor y ≥ 0 in common, x·y ≤ z·y if x ≤ z,
    /// and x·y + y ≤ z·y if x < z (integers). Enough for an index i·n + j below m·n.
    fn prod_lemmas(&self) -> Vec<F> {
        let mut out = vec![];
        let negv = |x: &Lin| le(x.plus(1));
        for (i, (p, a, b)) in self.prods.iter().enumerate() {
            let pl = Lin::atom(*p);
            out.push(or(vec![negv(a), negv(b), le(pl.neg())]));
            for (q, c, d) in self.prods.iter().skip(i + 1) {
                let ql = Lin::atom(*q);
                // the common factor y, the others x (of p) and z (of q)
                let pairs = [(a, b, c, d), (a, b, d, c), (b, a, c, d), (b, a, d, c)];
                for (y, x, y2, z) in pairs {
                    if y != y2 {
                        continue;
                    }
                    for (u, v, pu, pv) in [(x, z, &pl, &ql), (z, x, &ql, &pl)] {
                        // y < 0, or u > v, or u·y <= v·y
                        out.push(or(vec![negv(y), lt(v, u), leq(pu, pv)]));
                        // y < 0, or u + 1 > v, or u·y + y <= v·y
                        if let Some(lhs) = pu.add(y, 1) {
                            out.push(or(vec![negv(y), lt(v, &u.plus(1)), leq(&lhs, pv)]));
                        }
                    }
                }
            }
        }
        out
    }

    fn entails(&mut self, goal: &F) -> (bool, Vec<F>) {
        let mut set = HashSet::new();
        f_atoms(goal, &mut set);
        self.atoms.close(&mut set);
        let extra = self.prod_lemmas();
        let n0 = self.hyps.len();
        self.hyps.extend(extra);
        let r = self.entails_in(goal, set, n0);
        self.hyps.truncate(n0);
        r
    }

    /// (shown: the facts below n0 are those reported as known; the lemmas after them are not)
    fn entails_in(&mut self, goal: &F, mut set: HashSet<usize>, n0: usize) -> (bool, Vec<F>) {
        let mut used = vec![false; self.hyps.len()];
        let mut sets: Vec<HashSet<usize>> = self.hyps.iter().map(|h| {
            let mut s = HashSet::new();
            f_atoms(h, &mut s);
            self.atoms.close(&mut s);
            s
        }).collect();
        loop {
            let mut changed = false;
            for i in 0..used.len() {
                if !used[i] && (sets[i].is_empty() || sets[i].iter().any(|a| set.contains(a))) {
                    used[i] = true;
                    set.extend(std::mem::take(&mut sets[i]));
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let rel: Vec<F> = self.hyps.iter().zip(used.iter()).filter(|x| *x.1).map(|x| x.0.clone()).collect();
        let mut todo = rel.clone();
        todo.push(neg(goal));
        let mut s = Solver { atoms: &self.atoms, budget: 400 };
        let shown: Vec<F> = self.hyps.iter().zip(used.iter()).take(n0).filter(|x| *x.1).map(|x| x.0.clone()).collect();
        (s.refute(todo, vec![], vec![]), shown)
    }

    /// A proof obligation; true if it is discharged.
    fn oblige(&mut self, kind: &str, p: &[usize], goal: F, msg: &str) -> bool {
        if !self.own {
            return true;
        }
        self.total += 1;
        let (ok, rel) = self.entails(&goal);
        if ok {
            self.proved_n += 1;
            if SITES.contains(&kind) {
                self.proved.insert(p.to_vec());
            }
            return true;
        }
        if matches!(kind, "inv-init" | "inv-step" | "post") {
            self.shaky = true;
        }
        let mut at = vec![sym("@"), rfx(&self.hash)];
        at.extend(nice_path(&self.tree, p));
        // at most 16 facts: the latest, those nearest the goal (the conditions of the branches it is in)
        let mut known: Vec<Tree> = rel.iter().map(|h| self.atoms.show(h)).filter(|t| show(t, None, false).len() <= 160).collect();
        if known.len() > 16 {
            known.drain(..known.len() - 16);
        }
        let runtime = matches!(kind, "overflow" | "bounds" | "div" | "cast");
        let mut d = vec![sym("diag"), kw(":code"), sym("W-PROOF-UNPROVED"), kw(":severity"), sym("warning"), kw(":at"), list(at),
                         kw(":msg"), st(&format!("cannot prove: {}", msg)), kw(":kind"), sym(kind), kw(":goal"), self.atoms.show(&goal),
                         kw(":known"), list(known)];
        if runtime {
            d.extend([kw(":checked-at-run-time"), sym("true")]);
        }
        self.diags.push(list(d));
        false
    }
    fn fail(&mut self, kind: &str, p: &[usize], msg: &str) {
        self.oblige(kind, p, F::False, msg);
    }

    // ---- values ----
    fn fresh_atom(&mut self, name: &str) -> usize {
        let d = sym(&format!("{}'{}", name, self.atoms.apps.len()));
        self.atoms.fresh(d)
    }
    fn range(&mut self, l: &Lin, lo: i128, hi: i128) {
        self.hyps.push(le(Lin::c(lo).sub(l)));
        self.hyps.push(le(l.plus(-hi)));
    }
    fn obool(&mut self, a: usize) -> V {
        let l = Lin::atom(a);
        self.range(&l, 0, 1);
        V::B(eq(l.plus(-1)))
    }
    /// facts that follow from the type of a value
    fn typed(&mut self, a: usize, ty: Option<&Tree>) -> V {
        let l = Lin::atom(a);
        let ty = match ty {
            Some(t) => t,
            None => return V::I(l),
        };
        if let Some(n) = ty.s() {
            if let Some((lo, hi)) = int_range(n) {
                self.range(&l, lo, hi);
            } else if n == "bool" {
                return self.obool(a);
            } else if n == "f32" || n == "f64" {
                return V::X(l);
            }
        } else if ty.head_in(&["&", "&!"]) && (ty.at(2).is("str") || ty.at(2).head() == Some("arr")) {
            let n = self.len_of(&l);
            self.range(&n, 0, U64MAX);
        }
        V::I(l)
    }
    fn fresh(&mut self, name: &str, ty: Option<&Tree>) -> V {
        let a = self.fresh_atom(name);
        self.typed(a, ty)
    }
    fn len_of(&mut self, a: &Lin) -> Lin {
        let d = list(vec![sym("len"), self.atoms.show_lin(a)]);
        let n = Lin::atom(self.atoms.app("len", vec![a.clone()], d));
        self.hyps.push(le(n.neg()));
        n
    }
    fn app(&mut self, key: &str, nice: &str, args: Vec<Lin>) -> usize {
        let mut d = vec![sym(nice)];
        d.extend(args.iter().map(|a| self.atoms.show_lin(a)));
        let d = if args.is_empty() { sym(nice) } else { list(d) };
        self.atoms.app(key, args, d)
    }
    fn truth(&self, v: &V) -> F {
        match v {
            V::B(f) => f.clone(),
            V::I(l) | V::X(l) => eq(l.plus(-1)),
        }
    }
    fn lin(&mut self, v: &V) -> Lin {
        match v {
            V::I(l) | V::X(l) => l.clone(),
            V::B(F::T) => Lin::c(1),
            V::B(F::False) => Lin::c(0),
            V::B(F::Eq(l)) if l.k == -1 && l.t.len() == 1 && l.t[0].1 == 1 => Lin::atom(l.t[0].0),
            V::B(f) => {
                let a = Lin::atom(self.fresh_atom("b"));
                self.hyps.push(or(vec![and(vec![f.clone(), eq(a.plus(-1))]), and(vec![neg(f), eq(a.clone())])]));
                a
            }
        }
    }
    fn ty_at(&self, p: &[usize]) -> Option<Tree> {
        if self.own && !self.spec { self.ck.types.get(p).cloned() } else { None }
    }
    fn var_ty(&self, p: &[usize]) -> Option<Tree> {
        if self.own { self.ck.vartys.get(p).cloned() } else { None }
    }
    fn bind(&mut self, name: &str, v: V, ty: Option<&Tree>) {
        let slot = match ty {
            Some(t) if mut_arr(t) => Slot::Arr(v),
            Some(t) if t.head() == Some("&!") => Slot::Ptr(None),
            _ => Slot::Val(v),
        };
        self.env.push((name.to_string(), slot));
    }
    /// a parameter or a quantified variable of the declared type
    fn declare(&mut self, name: &str, ty: &Tree) {
        if mut_arr(ty) {
            let a = self.atoms.fresh(sym(name));
            let v = self.typed(a, Some(ty));
            self.env.push((name.to_string(), Slot::Arr(v)));
            return;
        }
        if ty.head() == Some("&!") {
            self.env.push((name.to_string(), Slot::Ptr(None)));
            return;
        }
        let core = match ty.head() {
            Some("&") if !(ty.at(2).is("str") || ty.at(2).head() == Some("arr")) => ty.at(2).clone(),
            Some("own") => ty.at(1).clone(),
            _ => ty.clone(),
        };
        let a = self.atoms.fresh(sym(name));
        let v = self.typed(a, Some(&core));
        self.env.push((name.to_string(), Slot::Val(v)));
    }
    fn lookup(&mut self, name: &str) -> Option<V> {
        match self.env.iter().rev().find(|x| x.0 == name).map(|x| x.1.clone()) {
            Some(Slot::Val(v)) | Some(Slot::Ptr(Some(v))) | Some(Slot::Arr(v)) => Some(v),
            Some(Slot::Ptr(None)) => Some(self.fresh(name, None)),
            None => None,
        }
    }
    /// the value behind a borrow, when it is known not to change
    fn pointee(&mut self, e: &Tree) -> Option<V> {
        if let Some(n) = e.s() {
            return match self.env.iter().rev().find(|x| x.0 == n).map(|x| x.1.clone()) {
                Some(Slot::Val(v)) | Some(Slot::Ptr(Some(v))) => Some(v),
                _ => None,
            };
        }
        if e.head() == Some(".") {
            let v = self.pointee(e.at(1))?;
            let l = self.lin(&v);
            let f = e.at(2).s().unwrap_or("");
            return Some(V::I(Lin::atom(self.app(&format!(".{}", f), &format!(".{}", f), vec![l]))));
        }
        None
    }
    fn havoc(&mut self, name: &str, ty: Option<&Tree>) {
        let v = self.fresh(name, ty);
        if let Some(x) = self.env.iter_mut().rev().find(|x| x.0 == name) {
            if matches!(x.1, Slot::Val(_)) {
                x.1 = Slot::Val(v);
            }
        }
    }

    /// An array that can be written to has been, or may have been: from here on it is another array of
    /// the same length, so that nothing said of its elements before is taken to hold of them now.
    fn renew_arr(&mut self, name: &str) {
        let old = match self.env.iter().rev().find(|x| x.0 == name).map(|x| x.1.clone()) {
            Some(Slot::Arr(v)) => v,
            _ => return,
        };
        let new = self.fresh(name, None);
        let (a, b) = (self.lin(&old), self.lin(&new));
        let (la, lb) = (self.len_of(&a), self.len_of(&b));
        self.hyps.push(eq(la.sub(&lb)));
        self.range(&lb, 0, U64MAX);
        if let Some(x) = self.env.iter_mut().rev().find(|x| x.0 == name) {
            x.1 = Slot::Arr(new);
        }
    }
    /// The arrays in scope that e may write to: by set-at, through borrow!, or handed to a call.
    fn arr_writes(&self, e: &Tree, out: &mut Vec<String>) {
        let h = e.head().unwrap_or("");
        for i in 1..e.len() {
            if let Some(n) = e.at(i).s() {
                let reads = matches!(h, "get" | "len" | "borrow") || (h == "set-at" && i != 1) || (h == "borrow!" && i != 1);
                if !reads && !out.iter().any(|x| x == n) && matches!(self.env.iter().rev().find(|x| x.0 == n).map(|x| &x.1), Some(Slot::Arr(_))) {
                    out.push(n.to_string());
                }
            }
        }
        for i in 0..e.len() {
            self.arr_writes(e.at(i), out);
        }
    }
    fn arr_snap(&self, names: &[String]) -> Vec<(String, Slot)> {
        names.iter().filter_map(|n| self.env.iter().rev().find(|x| &x.0 == n).map(|x| (n.clone(), x.1.clone()))).collect()
    }
    fn arr_restore(&mut self, snap: &[(String, Slot)]) {
        for (n, s) in snap {
            if let Some(x) = self.env.iter_mut().rev().find(|x| &x.0 == n) {
                x.1 = s.clone();
            }
        }
    }
    /// After alternatives that may have written to arrays: if one alternative alone continues, the arrays
    /// are as it left them; otherwise each is another array again.
    fn arr_join(&mut self, before: &[(String, Slot)], after: Vec<Option<Vec<(String, Slot)>>>) {
        let live: Vec<&Vec<(String, Slot)>> = after.iter().flatten().collect();
        if live.len() == 1 {
            let one = live[0].clone();
            self.arr_restore(&one);
            return;
        }
        self.arr_restore(before);
        for (n, _) in before {
            self.renew_arr(n);
        }
    }

    /// Join of alternative continuations: (facts, value) per alternative that continues.
    fn join(&mut self, arms: Vec<(Vec<F>, Option<V>)>) -> Option<V> {
        let mut live: Vec<(Vec<F>, V)> = arms.into_iter().filter_map(|(h, v)| v.map(|v| (h, v))).collect();
        if live.is_empty() {
            return None;
        }
        if live.len() == 1 {
            let (h, v) = live.pop().unwrap();
            self.hyps.extend(h);
            return Some(v);
        }
        let (is_b, is_x) = (live.iter().all(|x| matches!(x.1, V::B(_))), live.iter().any(|x| matches!(x.1, V::X(_))));
        let r = Lin::atom(self.fresh_atom("v"));
        let mut alts = vec![];
        for (mut h, v) in live {
            let mark = self.hyps.len();
            let l = self.lin(&v);
            h.extend(self.hyps.split_off(mark));
            h.push(eq(r.sub(&l)));
            alts.push(and(h));
        }
        self.hyps.push(or(alts));
        Some(if is_b { V::B(eq(r.plus(-1))) } else if is_x { V::X(r) } else { V::I(r) })
    }

    /// Evaluate a specification expression of this definition in the current environment.
    fn formula(&mut self, e: &Tree) -> F {
        let old = std::mem::replace(&mut self.spec, true);
        let v = self.eval(e, &[]);
        self.spec = old;
        v.map_or(F::T, |v| self.truth(&v))
    }
    /// Evaluate a part of another definition's contract with its parameters bound.
    fn contract(&mut self, h: &str, e: &Tree, bind: Vec<(String, Slot)>) -> Option<V> {
        let name = self.store.objects[h].at(1).s().unwrap_or("").to_string();
        let env = std::mem::replace(&mut self.env, bind);
        let cur = std::mem::replace(&mut self.cur, (name, h.to_string()));
        let (spec, own) = (std::mem::replace(&mut self.spec, true), std::mem::replace(&mut self.own, false));
        let v = self.eval(e, &[]);
        self.env = env;
        self.cur = cur;
        self.spec = spec;
        self.own = own;
        v
    }
    fn params_of(&self, h: &str) -> Vec<(String, Tree)> {
        let f = fields(&self.store.objects[h]);
        f.get(":in").map(|x| x.0.items().iter().map(|p| (p.at(0).s().unwrap_or("").to_string(), p.at(1).clone())).collect()).unwrap_or_default()
    }
    fn bindings(&self, h: &str, args: &[V]) -> Vec<(String, Slot)> {
        self.params_of(h).into_iter().zip(args.iter()).map(|((n, t), v)| (n, if mut_arr(&t) { Slot::Arr(v.clone()) } else if t.head() == Some("&!") { Slot::Ptr(None) } else { Slot::Val(v.clone()) })).collect()
    }
    fn trusted(&self, h: &str) -> bool {
        h == self.hash || self.deps.get(h).cloned().unwrap_or(false)
    }
    fn def_name(&self, h: &str) -> String {
        self.store.objects[h].at(1).s().unwrap_or("?").to_string()
    }
    /// the measure decreases lexicographically and is bounded below
    fn decreases(&self, old: &[Lin], new: &[Lin]) -> F {
        let mut alts = vec![];
        for i in 0..old.len().min(new.len()) {
            let mut c: Vec<F> = (0..i).map(|j| eq(new[j].sub(&old[j]))).collect();
            c.push(lt(&new[i], &old[i]));
            c.push(le(old[i].neg()));
            alts.push(and(c));
        }
        or(alts)
    }
    fn measure(&mut self, dec: &Tree) -> Vec<Lin> {
        let old = std::mem::replace(&mut self.spec, true);
        let mut out = vec![];
        for d in dec.items() {
            let v = self.eval(d, &[]).unwrap_or_else(unit);
            out.push(self.lin(&v));
        }
        self.spec = old;
        out
    }
    /// the hash a call head refers to
    fn callee(&self, head: &Tree) -> Option<(String, Option<String>)> {
        match head {
            Tree::Ref(r) => Some((r.hash.clone(), r.member.clone())),
            Tree::Sym(n) if **n == *self.cur.0 && !self.env.iter().any(|x| *x.0 == **n) => Some((self.cur.1.clone(), None)),
            _ => None,
        }
    }
    fn kind_of(&self, h: &str) -> &str {
        self.store.objects.get(h).and_then(|t| t.head()).unwrap_or("")
    }

    /// Call of a function with a contract: prove :pre, get :post.
    fn call_def(&mut self, h: &str, args: Vec<V>, p: &[usize], ret_ty: Option<Tree>, names: &[Option<String>]) -> Option<V> {
        let h = h.to_string();
        let f = fields(&self.store.objects[&h]);
        let (pre, post) = (f.get(":pre").map(|x| x.0.clone()), f.get(":post").map(|x| x.0.clone()));
        let out = f.get(":out").map(|x| x.0.at(0).s().unwrap_or("").to_string());
        let name = self.def_name(&h);
        let bind = self.bindings(&h, &args);
        let mut ok = true;
        if let Some(pre) = pre {
            let g = self.contract(&h, &pre, bind.clone()).map_or(F::T, |v| self.truth(&v));
            ok = self.oblige("pre", p, g, &format!("the precondition of {}", name));
        }
        if h == self.hash && self.own {
            if let (Some(old), Some((dec, _))) = (self.dec0.clone(), fields(&self.tree).get(":dec")) {
                let dec = dec.clone();
                let env = std::mem::replace(&mut self.env, bind.clone());
                let new = self.measure(&dec);
                self.env = env;
                let g = self.decreases(&old, &new);
                self.oblige("dec", p, g, "the measure decreases on the recursive call");
            }
        }
        let r = self.fresh(&name, ret_ty.as_ref());
        // an array handed over to be written to is another array when the call returns: :post speaks of that one
        let mut args = args;
        let pts = self.params_of(&h);
        for (i, n) in names.iter().enumerate() {
            if let (Some(n), Some((_, t))) = (n, pts.get(i)) {
                if mut_arr(t) && i < args.len() {
                    self.renew_arr(n);
                    if let Some(Slot::Arr(v)) = self.env.iter().rev().find(|x| &x.0 == n).map(|x| x.1.clone()) {
                        args[i] = v;
                    }
                }
            }
        }
        let bind = self.bindings(&h, &args);
        if ok && self.trusted(&h) {
            if let Some(post) = post {
                let mut b = bind;
                if let Some(o) = out {
                    b.push((o, Slot::Val(r.clone())));
                }
                if let Some(v) = self.contract(&h, &post, b) {
                    let g = self.truth(&v);
                    self.hyps.push(g);
                }
            }
        }
        Some(r)
    }

    fn quant(&mut self, e: &Tree) -> usize {
        let bound: Vec<&str> = e.at(1).items().iter().filter_map(|b| b.at(0).s()).collect();
        let mut free: Vec<String> = vec![];
        for (_, n) in subtrees(e.at(2)) {
            if let Some(x) = n.s() {
                if !bound.contains(&x) && !free.iter().any(|f| f == x) && self.env.iter().any(|v| v.0 == x) {
                    free.push(x.to_string());
                }
            }
        }
        let mut args = vec![];
        for n in &free {
            let v = self.lookup(n).unwrap_or_else(unit);
            args.push(self.lin(&v));
        }
        // the same formula written in two definitions is the same fact: name the current definition by hash
        // and free variables by position, so that only their values matter
        fn norm(t: &Tree, name: &str, hash: &str, bound: &[&str], free: &[String]) -> Tree {
            match t {
                Tree::Sym(n) if bound.contains(&&**n) => t.clone(),
                Tree::Sym(n) if free.iter().any(|f| **f == **n) => sym(&format!("%{}", free.iter().position(|f| **f == **n).unwrap())),
                Tree::Sym(n) if **n == *name => rfx(hash),
                Tree::List(v) => list(v.iter().map(|x| norm(x, name, hash, bound, free)).collect()),
                _ => t.clone(),
            }
        }
        let body = norm(e.at(2), &self.cur.0, &self.cur.1, &bound, &free);
        let key = format!("Q:{}", show(&list(vec![e.at(0).clone(), e.at(1).clone(), body]), None, true));
        let a = self.atoms.app(&key, args, e.clone());
        self.range(&Lin::atom(a), 0, 1);
        a
    }
    /// body of a quantified formula with the variables bound to the given values
    fn inst_body(&mut self, q: &Tree, vals: &[V]) -> F {
        let mark = self.env.len();
        for (b, v) in q.at(1).items().iter().zip(vals.iter()) {
            self.env.push((b.at(0).s().unwrap_or("").to_string(), Slot::Val(v.clone())));
        }
        let f = self.formula(q.at(2));
        self.env.truncate(mark);
        f
    }

    // ---- expressions ----
    fn eval(&mut self, e: &Tree, p: &[usize]) -> Option<V> {
        match e {
            Tree::Int(i) => return Some(V::I(Lin::c(*i))),
            Tree::Float(x) => {
                let k = format!("float:{}", x);
                return Some(V::X(Lin::atom(self.app(&k, &k, vec![]))));
            }
            Tree::Str(text) => {
                let a = Lin::atom(self.fresh_atom("str"));
                let n = self.len_of(&a);
                self.hyps.push(eq(n.plus(-(text.len() as i128))));
                return Some(V::I(a));
            }
            Tree::Sym(n) => {
                if &**n == "true" || &**n == "false" {
                    return Some(V::B(if &**n == "true" { F::T } else { F::False }));
                }
                return Some(self.lookup(n).unwrap_or_else(|| self.fresh(n, None)));
            }
            Tree::Ref(r) => {
                let nice = format!("{}{}", self.def_name(&r.hash), r.member.as_ref().map(|m| format!(".{}", m)).unwrap_or_default());
                return Some(V::I(Lin::atom(self.app(&format!("ctor:{}:{}", r.hash, r.member.as_deref().unwrap_or("")), &nice, vec![]))));
            }
            Tree::List(v) if v.is_empty() => return Some(unit()),
            _ => {}
        }
        let h = e.head().unwrap_or("");
        let c = |i: usize| pj(p, &[i]);
        match h {
            "hole" => Some(self.fresh("hole", None)),
            "let" => {
                let mark = self.env.len();
                for (i, b) in e.at(1).items().iter().enumerate() {
                    let v = self.eval(b.at(1), &pj(p, &[1, i, 1]));
                    let v = match v {
                        Some(v) => v,
                        None => {
                            self.env.truncate(mark);
                            return None;
                        }
                    };
                    let ty = self.var_ty(&pj(p, &[1, i, 0]));
                    self.bind(b.at(0).s().unwrap_or(""), v, ty.as_ref());
                }
                let v = self.eval(e.at(2), &c(2));
                self.env.truncate(mark);
                v
            }
            "par" => {
                self.eval(e.at(1), &c(1))?;
                self.eval(e.at(2), &c(2))?;
                Some(unit())
            }
            "do" => {
                let mut v = Some(unit());
                for i in 1..e.len() {
                    v = self.eval(e.at(i), &c(i));
                    if v.is_none() {
                        return None;
                    }
                }
                v
            }
            "if" => {
                let cv = self.eval(e.at(1), &c(1))?;
                let cond = self.truth(&cv);
                let (hm, em) = (self.hyps.len(), self.env.len());
                let mut wr = vec![];
                self.arr_writes(e, &mut wr);
                let before = self.arr_snap(&wr);
                self.hyps.push(cond.clone());
                let tv = self.eval(e.at(2), &c(2));
                let th = self.hyps.split_off(hm);
                self.env.truncate(em);
                let ta = tv.as_ref().map(|_| self.arr_snap(&wr));
                self.arr_restore(&before);
                self.hyps.push(neg(&cond));
                let ev = self.eval(e.at(3), &c(3));
                let eh = self.hyps.split_off(hm);
                self.env.truncate(em);
                let ea = ev.as_ref().map(|_| self.arr_snap(&wr));
                self.arr_join(&before, vec![ta, ea]);
                if let (Some(V::B(a)), Some(V::B(b)), 1, 1) = (&tv, &ev, th.len(), eh.len()) {
                    return Some(V::B(or(vec![and(vec![cond.clone(), a.clone()]), and(vec![neg(&cond), b.clone()])])));
                }
                self.join(vec![(th, tv), (eh, ev)])
            }
            "the" => self.eval(e.at(2), &c(2)),
            "cast" | "cast%" => {
                let v = self.eval(e.at(2), &c(2))?;
                let to = e.at(1).s().unwrap_or("");
                let l = match (&v, int_range(to)) {
                    (V::I(l), Some(_)) => l.clone(),
                    (V::I(l), None) if to == "int" => return Some(V::I(l.clone())),
                    _ => return Some(self.fresh("cast", Some(e.at(1)))),
                };
                let (lo, hi) = int_range(to).unwrap();
                let fits = and(vec![le(Lin::c(lo).sub(&l)), le(l.plus(-hi))]);
                if self.spec {
                    return Some(V::I(l));
                }
                if h == "cast" {
                    self.oblige("cast", p, fits.clone(), &format!("the value fits {}", to));
                    self.hyps.push(fits);
                    return Some(V::I(l));
                }
                let r = self.fresh("cast", Some(e.at(1)));
                let rl = self.lin(&r);
                self.hyps.push(or(vec![neg(&fits), eq(rl.sub(&l))]));
                Some(r)
            }
            "loop" => self.f_loop(e, p),
            "recur" => {
                let mut vals = vec![];
                for i in 1..e.len() {
                    vals.push(self.eval(e.at(i), &c(i))?);
                }
                let lp = self.loops.last()?;
                let (vars, inv, dec, dec0) = (lp.vars.clone(), lp.inv.clone(), lp.dec.clone(), lp.dec0.clone());
                let mark = self.env.len();
                for (n, v) in vars.iter().zip(vals) {
                    self.env.push((n.clone(), Slot::Val(v)));
                }
                if let Some(inv) = inv {
                    let g = self.formula(&inv);
                    self.oblige("inv-step", p, g, "the loop invariant holds for the next iteration");
                }
                if let Some(dec) = dec {
                    let new = self.measure(&dec);
                    let g = self.decreases(&dec0, &new);
                    self.oblige("dec", p, g, "the loop measure decreases");
                }
                self.env.truncate(mark);
                None
            }
            "region" => self.eval(e.at(2), &c(2)),
            "device" => {
                self.eval(e.at(2).at(2), &pj(p, &[2, 2]))?;
                self.eval(e.at(3), &c(3))
            }
            "new" => {
                self.eval(e.at(2), &c(2))?;
                Some(self.fresh("new", None))
            }
            "box" | "unbox" => self.eval(e.at(1), &c(1)),
            "slice" | "slice-as" => {
                let k = (h == "slice-as") as usize;
                let size = if k == 1 { e.at(1).s().map_or(1, |t| match t { "u16" | "i16" => 2, "u32" | "i32" | "f32" => 4, "u8" | "i8" => 1, _ => 8 }) } else { 1 };
                let ov = self.eval(e.at(2 + k), &c(2 + k))?;
                let nv = self.eval(e.at(3 + k), &c(3 + k))?;
                let av = self.eval(e.at(1 + k), &c(1 + k))?;
                let (o, n, a) = (self.lin(&ov), self.lin(&nv), self.lin(&av));
                let la = self.len_of(&a);
                let g = and(vec![le(o.neg()), le(n.neg()), le(o.add(&n, size)?.sub(&la))]);
                self.oblige("bounds", p, g.clone(), "the part is within the array");
                self.hyps.push(g);
                let sv = self.fresh("slice", None);
                let sl = self.lin(&sv);
                let ls = self.len_of(&sl);
                self.hyps.push(eq(ls.sub(&n)));
                let mark = self.env.len();
                self.env.push((e.at(4 + k).s().unwrap_or("").to_string(), Slot::Arr(sv)));
                let v = self.eval(e.at(5 + k), &c(5 + k));
                self.env.truncate(mark);
                if let Some(name) = e.at(1 + k).s() {
                    self.renew_arr(name);
                }
                v
            }
            "borrow" | "borrow!" => {
                let name = e.at(1).s().unwrap_or("");
                if let Some(Slot::Arr(v)) = self.env.iter().rev().find(|x| x.0 == name).map(|x| x.1.clone()) {
                    let slot = if h == "borrow!" {
                        Slot::Arr(v)
                    } else {
                        // a frozen view: elements are stable while it lasts, and it is a new array
                        // as far as facts about elements go
                        let view = self.fresh(name, None);
                        let (a, b) = (self.lin(&v), self.lin(&view));
                        let (la, lb) = (self.len_of(&a), self.len_of(&b));
                        self.hyps.push(eq(la.sub(&lb)));
                        self.range(&lb, 0, U64MAX);
                        Slot::Val(view)
                    };
                    let mark = self.env.len();
                    self.env.push((e.at(2).s().unwrap_or("").to_string(), slot));
                    let v = self.eval(e.at(3), &c(3));
                    self.env.truncate(mark);
                    if h == "borrow!" {
                        self.renew_arr(name);
                    }
                    return v;
                }
                let cur = match self.env.iter().rev().find(|x| x.0 == name).map(|x| x.1.clone()) {
                    Some(Slot::Val(v)) if h == "borrow" => Some(v),
                    Some(Slot::Ptr(Some(v))) if h == "borrow" => Some(v),
                    _ => None,
                };
                let mark = self.env.len();
                self.env.push((e.at(2).s().unwrap_or("").to_string(), Slot::Ptr(cur)));
                let v = self.eval(e.at(3), &c(3));
                self.env.truncate(mark);
                if h == "borrow!" {
                    let ty = self.var_ty(&c(2)).map(|t| t.at(2).clone());
                    self.havoc(name, ty.as_ref());
                }
                v
            }
            "deref" => {
                if let Some(v) = self.pointee(e.at(1)) {
                    return Some(v);
                }
                self.eval(e.at(1), &c(1))?;
                let ty = self.ty_at(p);
                Some(self.fresh("deref", ty.as_ref()))
            }
            "set!" => {
                self.eval(e.at(2), &c(2))?;
                Some(unit())
            }
            "grow!" => {
                self.eval(e.at(2), &c(2))?;
                self.eval(e.at(3), &c(3))?;
                Some(unit())
            }
            "." => Some(match self.pointee(e) {
                Some(v) => v,
                None => self.fresh("field", None),
            }),
            "map-file" => {
                for i in 2..4 {
                    self.eval(e.at(i), &c(i))?;
                }
                let nv = self.eval(e.at(4), &c(4))?;
                let a = self.fresh("arr", None);
                let (al, n) = (self.lin(&a), self.lin(&nv));
                let len = self.len_of(&al);
                self.hyps.push(le(len.sub(&n)));
                self.range(&len, 0, U64MAX);
                Some(a)
            }
            "arr-of" => {
                let a = self.fresh("arr", None);
                let al = self.lin(&a);
                let len = self.len_of(&al);
                self.hyps.push(eq(len.sub(&Lin::c(e.len() as i128 - 2))));
                Some(a)
            }
            "new-arr" => {
                let nv = self.eval(e.at(2), &c(2))?;
                self.eval(e.at(3), &c(3))?;
                let a = self.fresh("arr", None);
                let (al, n) = (self.lin(&a), self.lin(&nv));
                let len = self.len_of(&al);
                self.hyps.push(eq(len.sub(&n)));
                self.range(&len, 0, U64MAX);
                Some(a)
            }
            "set-at" => {
                let av = self.eval(e.at(1), &c(1))?;
                let a = self.lin(&av);
                let n = self.len_of(&a);
                let iv = self.eval(e.at(2), &c(2))?;
                let i = self.lin(&iv);
                self.eval(e.at(3), &c(3))?;
                let g = and(vec![le(i.neg()), lt(&i, &n)]);
                self.oblige("bounds", p, g.clone(), "the index is within the array");
                self.hyps.push(g);
                if let Some(n) = e.at(1).s() {
                    self.renew_arr(n);
                }
                Some(unit())
            }
            "dot" => {
                let av = self.eval(e.at(1), &c(1))?;
                let bv = self.eval(e.at(2), &c(2))?;
                let (a, b) = (self.lin(&av), self.lin(&bv));
                let (na, nb) = (self.len_of(&a), self.len_of(&b));
                if self.own && !self.spec {
                    let g = and(vec![leq(&na, &nb), leq(&nb, &na)]);
                    self.oblige("bounds", p, g.clone(), "the arrays are as long");
                    self.hyps.push(g);
                }
                let ty = self.ty_at(p);
                Some(self.fresh("dot", ty.as_ref()))
            }
            "get" | "len" => {
                let mutable = e.at(1).s().map_or(false, |n| matches!(self.env.iter().rev().find(|x| x.0 == n).map(|x| &x.1), Some(Slot::Arr(_))));
                let av = self.eval(e.at(1), &c(1))?;
                let a = self.lin(&av);
                let n = self.len_of(&a);
                if h == "len" {
                    return Some(V::I(n));
                }
                let iv = self.eval(e.at(2), &c(2))?;
                let i = self.lin(&iv);
                if self.own && !self.spec {
                    let g = and(vec![le(i.neg()), lt(&i, &n)]);
                    self.oblige("bounds", p, g.clone(), "the index is within the array");
                    self.hyps.push(g);
                }
                let ty = self.ty_at(p);
                if mutable {
                    // elements of a uniquely borrowed array may change between reads
                    return Some(self.fresh("elem", ty.as_ref()));
                }
                let at = self.app("get", "get", vec![a, i]);
                Some(self.typed(at, ty.as_ref()))
            }
            "raise" => {
                self.eval(e.at(1), &c(1));
                None
            }
            "try" => {
                let hm = self.hyps.len();
                let mut wr = vec![];
                self.arr_writes(e, &mut wr);
                let before = self.arr_snap(&wr);
                let v = self.eval(e.at(1), &c(1));
                let mut after = vec![v.as_ref().map(|_| self.arr_snap(&wr))];
                let mut arms = vec![(self.hyps.split_off(hm), v)];
                for i in 2..e.len() {
                    let em = self.env.len();
                    let ty = self.var_ty(&pj(p, &[i, 1, 0]));
                    let ev = self.fresh("error", None);
                    self.bind(e.at(i).at(1).at(0).s().unwrap_or(""), ev, ty.as_ref());
                    // a handler begins with the arrays as the body may have left them at any point
                    self.arr_restore(&before);
                    for (n, _) in &before {
                        self.renew_arr(n);
                    }
                    let v = self.eval(e.at(i).at(2), &pj(p, &[i, 2]));
                    self.env.truncate(em);
                    after.push(v.as_ref().map(|_| self.arr_snap(&wr)));
                    arms.push((self.hyps.split_off(hm), v));
                }
                self.arr_join(&before, after);
                self.join(arms)
            }
            "match" => self.f_match(e, p),
            "assert" => {
                let g = self.formula(e.at(1));
                if self.oblige("assert", p, g.clone(), "the assertion") {
                    self.hyps.push(g);
                }
                Some(unit())
            }
            "admit" => {
                let g = self.formula(e.at(1));
                if self.own {
                    self.admits = true;
                }
                self.hyps.push(g);
                Some(unit())
            }
            "unfold" => {
                let call = e.at(1);
                let (fh, _) = match self.callee(call.at(0)) {
                    Some(x) if self.kind_of(&x.0) == "defspec" => x,
                    _ => return Some(unit()),
                };
                let mut args = vec![];
                for i in 1..call.len() {
                    let v = self.formula_val(call.at(i));
                    args.push(v);
                }
                if !self.trusted(&fh) {
                    self.fail("unfold", p, &format!("{} is not verified, so its definition cannot be relied on", self.def_name(&fh)));
                    return Some(unit());
                }
                let f = fields(&self.store.objects[&fh]);
                let (pre, body) = (f.get(":pre").map(|x| x.0.clone()), f.get(":body").map(|x| x.0.clone()));
                let bind = self.bindings(&fh, &args);
                if let Some(pre) = pre {
                    let g = self.contract(&fh, &pre, bind.clone()).map_or(F::T, |v| self.truth(&v));
                    if !self.oblige("unfold-pre", p, g, &format!("the precondition of {}", self.def_name(&fh))) {
                        return Some(unit());
                    }
                }
                let lhs = self.spec_app(&fh, &args);
                if let Some(rhs) = body.and_then(|b| self.contract(&fh, &b, bind)) {
                    let g = self.equal(&lhs, &rhs);
                    self.hyps.push(g);
                }
                Some(unit())
            }
            "use" => {
                let (lh, _) = match self.callee(e.at(1)) {
                    Some(x) if self.kind_of(&x.0) == "deflemma" => x,
                    _ => return Some(unit()),
                };
                let mut args = vec![];
                for i in 2..e.len() {
                    args.push(self.formula_val(e.at(i)));
                }
                let name = self.def_name(&lh);
                if !self.trusted(&lh) {
                    self.fail("use", p, &format!("the lemma {} is not verified", name));
                    return Some(unit());
                }
                let f = fields(&self.store.objects[&lh]);
                let (pre, post) = (f.get(":pre").map(|x| x.0.clone()), f.get(":post").map(|x| x.0.clone()));
                let bind = self.bindings(&lh, &args);
                let mut ok = true;
                if let Some(pre) = pre {
                    let g = self.contract(&lh, &pre, bind.clone()).map_or(F::T, |v| self.truth(&v));
                    ok = self.oblige("lemma-pre", p, g, &format!("the precondition of the lemma {}", name));
                }
                if lh == self.hash && self.own {
                    // induction: the hypothesis is used for a smaller measure only
                    match (self.dec0.clone(), fields(&self.tree).get(":dec").map(|x| x.0.clone())) {
                        (Some(old), Some(dec)) => {
                            let env = std::mem::replace(&mut self.env, bind.clone());
                            let new = self.measure(&dec);
                            self.env = env;
                            let g = self.decreases(&old, &new);
                            ok = self.oblige("dec", p, g, "the measure decreases in the inductive step") && ok;
                        }
                        _ => {
                            self.fail("dec", p, "a lemma that uses itself needs a :dec measure");
                            ok = false;
                        }
                    }
                }
                if ok {
                    if let Some(v) = post.and_then(|post| self.contract(&lh, &post, bind)) {
                        let g = self.truth(&v);
                        self.hyps.push(g);
                    }
                }
                Some(unit())
            }
            "forall" | "exists" => {
                let a = self.quant(e);
                Some(V::B(eq(Lin::atom(a).plus(-1))))
            }
            "intro" => {
                let (hm, em) = (self.hyps.len(), self.env.len());
                for b in e.at(1).items() {
                    self.declare(b.at(0).s().unwrap_or(""), b.at(1));
                }
                self.eval(e.at(2), &c(2));
                let mut last = e.at(2);
                while last.head() == Some("do") {
                    last = last.at(last.len() - 1);
                }
                let mut fact = None;
                if last.head() == Some("assert") {
                    let g = self.formula(last.at(1));
                    if self.entails(&g).0 {
                        fact = Some(list(vec![sym("forall"), e.at(1).clone(), last.at(1).clone()]));
                    }
                } else {
                    self.fail("intro", p, "the body of intro must end with (assert p); it proves (forall (...) p)");
                }
                self.hyps.truncate(hm);
                self.env.truncate(em);
                if let Some(q) = fact {
                    let a = self.quant(&q);
                    self.hyps.push(eq(Lin::atom(a).plus(-1)));
                }
                Some(unit())
            }
            "inst" | "witness" => {
                let q = e.at(1);
                let want = if h == "inst" { "forall" } else { "exists" };
                if q.head() != Some(want) || q.at(1).len() != e.len() - 2 {
                    self.fail(h, p, &format!("usage: ({} ({} ((x T)...) p) value...)", h, want));
                    return Some(unit());
                }
                let a = self.quant(q);
                let holds = eq(Lin::atom(a).plus(-1));
                let mut vals = vec![];
                for i in 2..e.len() {
                    vals.push(self.formula_val(e.at(i)));
                }
                let body = self.inst_body(q, &vals);
                // forall => body[values];  body[values] => exists
                self.hyps.push(if h == "inst" { or(vec![neg(&holds), body]) } else { or(vec![neg(&body), holds]) });
                Some(unit())
            }
            "obtain" => {
                let q = e.at(2);
                if q.head() != Some("exists") || q.at(1).len() != e.at(1).len() {
                    self.fail("obtain", p, "usage: (obtain ((x T)...) (exists ((y T)...) p) body)");
                    return self.eval(e.at(3), &c(3));
                }
                let a = self.quant(q);
                let ok = self.oblige("obtain", p, eq(Lin::atom(a).plus(-1)), "the existential fact is known");
                let em = self.env.len();
                for b in e.at(1).items() {
                    self.declare(b.at(0).s().unwrap_or(""), b.at(1));
                }
                if ok {
                    let vals: Vec<V> = self.env[em..].iter().map(|x| match &x.1 {
                        Slot::Val(v) => v.clone(),
                        _ => unit(),
                    }).collect();
                    let body = self.inst_body(q, &vals);
                    self.hyps.push(body);
                }
                let v = self.eval(e.at(3), &c(3));
                self.env.truncate(em);
                v
            }
            "rgn" => Some(self.fresh("fn", None)),
            _ if crate::schema::op_arity(h).is_some() => self.op(h, e, p),
            _ => self.call(e, p),
        }
    }

    fn formula_val(&mut self, e: &Tree) -> V {
        let old = std::mem::replace(&mut self.spec, true);
        let v = self.eval(e, &[]).unwrap_or_else(unit);
        self.spec = old;
        v
    }
    fn equal(&mut self, a: &V, b: &V) -> F {
        match (a, b) {
            (V::B(x), V::B(y)) => iff(x, y),
            _ => {
                let (x, y) = (self.lin(a), self.lin(b));
                eq(x.sub(&y))
            }
        }
    }
    /// application of a specification function: a term, equal for equal arguments
    fn spec_app(&mut self, h: &str, args: &[V]) -> V {
        let mut ls = vec![];
        for a in args {
            ls.push(self.lin(a));
        }
        let name = self.def_name(h);
        let a = self.app(&format!("spec:{}", h), &name, ls);
        let out = fields(&self.store.objects[h]).get(":out").map(|x| x.0.at(1).clone());
        match out {
            Some(t) if t.is("bool") => self.obool(a),
            Some(t) if t.is("f32") || t.is("f64") => V::X(Lin::atom(a)),
            _ => V::I(Lin::atom(a)),
        }
    }

    fn call(&mut self, e: &Tree, p: &[usize]) -> Option<V> {
        let mut args = vec![];
        for i in 1..e.len() {
            args.push(self.eval(e.at(i), &pj(p, &[i]))?);
        }
        let rec = if self.own && !self.spec { self.ck.calls.get(p).cloned() } else { None };
        let target = match &rec {
            Some(r) => match &r.target {
                Target::Def(h) => Some((h.clone(), None)),
                Target::SelfDef => Some((self.hash.clone(), None)),
                Target::Ctor(h, m) => Some((h.clone(), Some(m.clone().unwrap_or_default()))),
                Target::Value => None,
            },
            None => self.callee(e.at(0)).map(|(h, m)| {
                let ctor = m.is_some() || self.kind_of(&h) == "deftype";
                (h, if ctor { Some(m.unwrap_or_default()) } else { None })
            }),
        };
        let (h, member) = match target {
            Some(t) => t,
            None => return Some(self.fresh("call", self.ty_at(p).as_ref())),
        };
        if let Some(m) = member {
            let mut ls = vec![];
            for a in &args {
                ls.push(self.lin(a));
            }
            let nice = format!("{}{}", self.def_name(&h), if m.is_empty() { String::new() } else { format!(".{}", m) });
            return Some(V::I(Lin::atom(self.app(&format!("ctor:{}:{}", h, m), &nice, ls))));
        }
        match self.kind_of(&h) {
            "defspec" => {
                let v = self.spec_app(&h, &args);
                if h == self.hash && self.own && self.in_body {
                    // recursion in a specification function must be well-founded
                    match (self.dec0.clone(), fields(&self.tree).get(":dec").map(|x| x.0.clone())) {
                        (Some(old), Some(dec)) => {
                            let bind = self.bindings(&h, &args);
                            let env = std::mem::replace(&mut self.env, bind);
                            let new = self.measure(&dec);
                            self.env = env;
                            let g = self.decreases(&old, &new);
                            self.oblige("dec", p, g, "the measure decreases on the recursive call");
                        }
                        _ => self.fail("dec", p, "a recursive specification function needs a :dec measure"),
                    }
                }
                Some(v)
            }
            "defn" | "extern" if rec.is_some() => {
                let ty = self.ty_at(p);
                {
                let names: Vec<Option<String>> = (1..e.len()).map(|i| e.at(i).s().filter(|n| matches!(self.env.iter().rev().find(|x| x.0 == *n).map(|x| &x.1), Some(Slot::Arr(_)))).map(|n| n.to_string())).collect();
                self.call_def(&h, args, p, ty, &names)
                }
            }
            _ => Some(self.fresh("call", None)),
        }
    }

    /// The variables borrowed with borrow! somewhere in e (at path p), with the type of what they hold.
    fn loop_muts(&self, e: &Tree, p: &[usize], out: &mut Vec<(String, Option<Tree>)>) {
        if e.head() == Some("borrow!") {
            if let Some(n) = e.at(1).s() {
                out.push((n.to_string(), self.var_ty(&pj(p, &[2])).map(|t| t.at(2).clone())));
            }
        }
        for i in 0..e.len() {
            self.loop_muts(e.at(i), &pj(p, &[i]), out);
        }
    }

    fn f_loop(&mut self, e: &Tree, p: &[usize]) -> Option<V> {
        let mark = self.env.len();
        let mut inits = vec![];
        for (i, b) in e.at(1).items().iter().enumerate() {
            let v = self.eval(b.at(1), &pj(p, &[1, i, 1]))?;
            inits.push((b.at(0).s().unwrap_or("").to_string(), v, self.var_ty(&pj(p, &[1, i, 0])).or_else(|| self.ty_at(&pj(p, &[1, i, 1])))));
        }
        let (mut inv, mut dec, mut i) = (None, None, 2);
        while i + 1 < e.len() {
            if e.at(i).is_kw(":inv") {
                inv = Some(e.at(i + 1).clone());
            } else if e.at(i).is_kw(":dec") {
                dec = Some(e.at(i + 1).clone());
            } else {
                break;
            }
            i += 2;
        }
        // the invariant holds on entry
        for (n, v, t) in &inits {
            self.bind(n, v.clone(), t.as_ref());
        }
        if let Some(inv) = &inv {
            let g = self.formula(inv);
            self.oblige("inv-init", p, g, "the loop invariant holds on entry");
        }
        self.env.truncate(mark);
        // a variable from outside that the body changes through borrow! holds, in an arbitrary iteration,
        // whatever an earlier iteration left there
        let mut muts = vec![];
        let last = e.len() - 1;
        self.loop_muts(e.at(last), &pj(p, &[last]), &mut muts);
        for (name, ty) in muts {
            self.havoc(&name, ty.as_ref());
        }
        // and an array the body may write to is, in an arbitrary iteration, no longer the array it was
        let mut wr = vec![];
        self.arr_writes(e.at(last), &mut wr);
        for n in &wr {
            self.renew_arr(n);
        }
        // an arbitrary iteration: the variables are unknown, the invariant is assumed
        let mut vars = vec![];
        for (n, v, t) in &inits {
            let fresh = match v {
                V::B(_) => self.fresh(n, Some(&sym("bool"))),
                V::X(_) => self.fresh(n, Some(&sym("f64"))),
                V::I(_) => {
                    // a variable of the same name from before (an earlier loop, a parameter) is another value: shown apart, as i'7
                    let d = if self.atoms.disp.iter().any(|x| x.is(n)) { sym(&format!("{}'{}", n, self.atoms.apps.len())) } else { sym(n) };
                    let a = self.atoms.fresh(d);
                    self.typed(a, t.as_ref())
                }
            };
            self.bind(n, fresh, t.as_ref());
            vars.push(n.clone());
        }
        if let Some(inv) = &inv {
            let g = self.formula(inv);
            self.hyps.push(g);
        }
        let dec0 = match &dec {
            Some(d) => self.measure(d),
            None => vec![],
        };
        self.loops.push(LoopCx { vars, inv, dec, dec0 });
        let n = e.len();
        let v = self.eval(e.at(n - 1), &pj(p, &[n - 1]));
        self.loops.pop();
        self.env.truncate(mark);
        v
    }

    fn f_match(&mut self, e: &Tree, p: &[usize]) -> Option<V> {
        let sv = self.eval(e.at(1), &pj(p, &[1]))?;
        let hm = self.hyps.len();
        let mut wr = vec![];
        self.arr_writes(e, &mut wr);
        let before = self.arr_snap(&wr);
        let mut after = vec![];
        let mut not_prev: Vec<F> = vec![];
        let mut arms = vec![];
        for i in 2..e.len() {
            let em = self.env.len();
            self.hyps.extend(not_prev.iter().cloned());
            let (cond, exact) = self.pattern(e.at(i).at(0), &pj(p, &[i, 0]), &sv);
            self.hyps.push(cond.clone());
            if exact {
                not_prev.push(neg(&cond));
            }
            self.arr_restore(&before);
            let v = self.eval(e.at(i).at(1), &pj(p, &[i, 1]));
            self.env.truncate(em);
            after.push(v.as_ref().map(|_| self.arr_snap(&wr)));
            arms.push((self.hyps.split_off(hm), v));
        }
        self.arr_join(&before, after);
        self.join(arms)
    }

    /// -> (what is known when the pattern matches, whether its negation is known when it does not)
    fn pattern(&mut self, pt: &Tree, p: &[usize], v: &V) -> (F, bool) {
        if let Some(n) = pt.s() {
            return match n {
                "_" => (F::T, true),
                "true" => (self.truth(v), true),
                "false" => (neg(&self.truth(v)), true),
                _ => {
                    let ty = self.var_ty(p);
                    self.bind(n, v.clone(), ty.as_ref());
                    (F::T, true)
                }
            };
        }
        let l = self.lin(v);
        if let Tree::Int(i) = pt {
            return (eq(l.plus(-*i)), true);
        }
        let head = if pt.is_list() { pt.at(0) } else { pt };
        let r = match head.rf() {
            Some(r) => r,
            None => return (F::T, false),
        };
        let member = r.member.clone().unwrap_or_default();
        let tys: Vec<Tree> = decl_of(self.store, &r.hash).map(|d| {
            if d.kind == "enum" { d.items.iter().find(|x| x.0 == member).map(|x| x.1.clone()).unwrap_or_default() } else { d.items.iter().map(|x| x.1[0].clone()).collect() }
        }).unwrap_or_default();
        let mut conds = vec![];
        let mut ls = vec![];
        let n = if pt.is_list() { pt.len() - 1 } else { 0 };
        for i in 0..n {
            let fv = self.fresh("field", tys.get(i));
            ls.push(self.lin(&fv));
            conds.push(self.pattern(pt.at(i + 1), &pj(p, &[i + 1]), &fv).0);
        }
        let nice = format!("{}{}", self.def_name(&r.hash), if member.is_empty() { String::new() } else { format!(".{}", member) });
        let a = self.app(&format!("ctor:{}:{}", r.hash, member), &nice, ls);
        conds.push(eq(l.sub(&Lin::atom(a))));
        (and(conds), false)
    }

    fn op(&mut self, h: &str, e: &Tree, p: &[usize]) -> Option<V> {
        let c = |i: usize| pj(p, &[i]);
        let runtime = self.own && !self.spec;
        if h == "and" || h == "or" {
            // the later operands are evaluated only if the earlier ones allow it
            let hm = self.hyps.len();
            let mut fs = vec![];
            for i in 1..e.len() {
                let v = self.eval(e.at(i), &c(i)).unwrap_or(V::B(F::T));
                let f = self.truth(&v);
                self.hyps.push(if h == "and" { f.clone() } else { neg(&f) });
                fs.push(f);
            }
            self.hyps.truncate(hm);
            return Some(V::B(if h == "and" { and(fs) } else { or(fs) }));
        }
        if h == "not" {
            let v = self.eval(e.at(1), &c(1))?;
            return Some(V::B(neg(&self.truth(&v))));
        }
        if h == "mmio-load" || h == "mmio-store" {
            for i in 1..e.len() {
                self.eval(e.at(i), &c(i))?;
            }
            let ty = self.ty_at(p);
            return Some(if h == "mmio-load" { self.fresh("mmio", ty.as_ref()) } else { unit() });
        }
        let av = self.eval(e.at(1), &c(1))?;
        let bv = self.eval(e.at(2), &c(2))?;
        let float = matches!(av, V::X(_)) || matches!(bv, V::X(_));
        let cmp = matches!(h, "<" | "<=" | ">" | ">=" | "=" | "!=");
        if cmp && !float {
            if let (V::B(_), _) | (_, V::B(_)) = (&av, &bv) {
                let g = iff(&self.truth(&av), &self.truth(&bv));
                return Some(V::B(if h == "!=" { neg(&g) } else { g }));
            }
        }
        let (a, b) = (self.lin(&av), self.lin(&bv));
        if float {
            let at = self.app(&format!("float:{}", h), h, vec![a, b]);
            return Some(if cmp { self.obool(at) } else { V::X(Lin::atom(at)) });
        }
        let ty = self.ty_at(p);
        let rng = ty.as_ref().and_then(|t| t.s()).and_then(int_range);
        let f = match h {
            "<" => Some(lt(&a, &b)),
            "<=" => Some(leq(&a, &b)),
            ">" => Some(lt(&b, &a)),
            ">=" => Some(leq(&b, &a)),
            "=" => Some(eq(a.sub(&b))),
            "!=" => Some(neg(&eq(a.sub(&b)))),
            _ => None,
        };
        if let Some(f) = f {
            return Some(V::B(f));
        }
        match h {
            "+" | "-" | "*" => {
                let exact = match h {
                    "+" => a.add(&b, 1),
                    "-" => a.add(&b, -1),
                    _ => match (a.konst(), b.konst()) {
                        (Some(k), _) => b.scale(k),
                        (_, Some(k)) => a.scale(k),
                        _ => None,
                    },
                };
                let r = match exact {
                    Some(r) => r,
                    None => {
                        let mut args = vec![a.clone(), b.clone()];
                        if h == "*" {
                            args.sort_by_key(|l| format!("{:?}", l));
                        }
                        let id = self.app(h, h, args.clone());
                        if h == "*" && !self.prods.iter().any(|x| x.0 == id) && self.prods.len() < 64 {
                            self.prods.push((id, args[0].clone(), args[1].clone()));
                        }
                        Lin::atom(id)
                    }
                };
                if let (true, Some((lo, hi))) = (runtime, rng) {
                    let g = and(vec![le(Lin::c(lo).sub(&r)), le(r.plus(-hi))]);
                    self.oblige("overflow", p, g.clone(), &format!("{} does not overflow {}", h, ty.as_ref().and_then(|t| t.s()).unwrap_or("")));
                    // unproved: the check stays in the code, so the fact holds after it either way
                    self.hyps.push(g);
                }
                Some(V::I(r))
            }
            "/" | "mod" => {
                let r = Lin::atom(self.app(h, h, vec![a.clone(), b.clone()]));
                if runtime {
                    let mut g = vec![neg(&eq(b.clone()))];
                    if let Some((lo, _)) = rng.filter(|r| r.0 < 0) {
                        g.push(or(vec![le(Lin::c(lo + 1).sub(&a)), neg(&eq(b.plus(1)))]));
                    }
                    let g = and(g);
                    self.oblige("div", p, g.clone(), "the divisor is not zero and the quotient does not overflow");
                    self.hyps.push(g);
                }
                if let Some(k) = b.konst().filter(|k| *k > 0) {
                    if h == "/" {
                        if let Some(kr) = r.scale(k) {
                            // truncating division of a non-negative number
                            self.hyps.push(or(vec![le(a.plus(1)), and(vec![leq(&kr, &a), leq(&a, &kr.plus(k - 1))])]));
                        }
                    } else {
                        self.range(&r, -(k - 1), k - 1);
                        self.hyps.push(or(vec![le(a.plus(1)), le(r.neg())]));
                    }
                }
                if let Some((lo, hi)) = rng {
                    self.range(&r, lo, hi);
                }
                Some(V::I(r))
            }
            _ => {
                // wrapping arithmetic and bit operations: a function of the operands
                let r = Lin::atom(self.app(h, h, vec![a.clone(), b.clone()]));
                if let Some((lo, hi)) = rng {
                    self.range(&r, lo, hi);
                }
                if h == "bit-and" {
                    for k in [a.konst(), b.konst()].into_iter().flatten().filter(|k| *k >= 0) {
                        self.range(&r, 0, k);
                    }
                }
                Some(V::I(r))
            }
        }
    }

    // ---- definitions ----
    fn run(&mut self) {
        let tree = self.tree.clone();
        let f = fields(&tree);
        let kind = tree.head().unwrap_or("");
        let speckind = kind != "defn";
        self.spec = true;
        if let Some((ins, _)) = f.get(":in") {
            for prm in ins.items() {
                self.declare(prm.at(0).s().unwrap_or(""), prm.at(1));
            }
        }
        if let Some((pre, _)) = f.get(":pre") {
            let g = self.formula(pre);
            self.hyps.push(g);
        }
        if let Some((dec, _)) = f.get(":dec") {
            self.dec0 = Some(self.measure(dec));
        }
        let (body, bi) = match f.get(":body") {
            Some((b, i)) => (b.clone(), i),
            None => return,
        };
        self.spec = speckind;
        self.in_body = true;
        let v = self.eval(&body, &[bi]);
        self.in_body = false;
        self.spec = true;
        if let (Some(v), Some((post, pi))) = (v, f.get(":post")) {
            if let Some((out, _)) = f.get(":out") {
                self.env.push((out.at(0).s().unwrap_or("").to_string(), Slot::Val(v)));
            }
            let g = self.formula(post);
            self.oblige("post", &[pi], g, "the postcondition");
        }
    }
}

/// Generate and discharge the obligations of a definition (and, first, of what it depends on).
pub fn prove(s: &mut Session, h: &str) -> Rc<Proof> {
    if let Some(p) = s.proofs.get(h) {
        return p.clone();
    }
    let tree = s.store.objects[h].clone();
    let kind = tree.head().unwrap_or("").to_string();
    let trivial = |verified: bool, diags: Vec<Tree>| Rc::new(Proof { verified, total: 0, proved_n: 0, diags, proved: HashSet::new() });
    let proof = if kind == "extern" || kind == "deftype" {
        trivial(true, vec![])
    } else if s.check(h).status != "checked" {
        trivial(false, vec![crate::ops::diag("E-PROOF-DRAFT", "a draft cannot be verified; fix its errors and fill its holes first", None, vec![])])
    } else {
        let mut deps = HashMap::new();
        for d in s.store.deps(h) {
            if d != h && s.store.objects.contains_key(&d) {
                let v = prove(s, &d).verified;
                deps.insert(d, v);
            }
        }
        let ck = s.check(h);
        let name = tree.at(1).s().unwrap_or("").to_string();
        let mut vc = Vc {
            store: &s.store, ck, hash: h.to_string(), tree, deps, atoms: Atoms::default(), hyps: vec![], env: vec![], spec: true, own: true,
            in_body: false, cur: (name, h.to_string()), loops: vec![], dec0: None, total: 0, proved_n: 0, diags: vec![], proved: HashSet::new(),
            admits: false, shaky: false, prods: vec![],
        };
        vc.run();
        if vc.admits {
            vc.diags.push(list(vec![sym("diag"), kw(":code"), sym("W-PROOF-ADMIT"), kw(":severity"), sym("warning"), kw(":msg"), st("the proof relies on admit")]));
        }
        // what is admitted is relied on, also to leave checks out: the function says so with the effect admit
        let sound = !vc.shaky;
        Rc::new(Proof {
            verified: vc.total == vc.proved_n && !vc.admits,
            total: vc.total,
            proved_n: vc.proved_n,
            diags: vc.diags,
            proved: if sound { vc.proved } else { HashSet::new() },
        })
    };
    s.proofs.insert(h.to_string(), proof.clone());
    proof
}
